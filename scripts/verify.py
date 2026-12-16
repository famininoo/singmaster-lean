#!/usr/bin/env python3
"""Build the released project modules from source, then verify both theorem targets.

Requires Python 3.10+, Git, and Lean 4.34.1 (normally through elan).
Project object files are always built in an empty temporary directory.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
VER = "version 4.34.1,"
GITHASH = "5045d0056413266e57c625dcd7c365b10e377c52"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
PROOF = {
    "uniform": ("Singmaster.Main", "Singmaster.singmaster_explicit", 756),
    "eventual-eight": ("Singmaster.Eight", "Singmaster.eventual_eight_and_3003", 1159),
}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)


def run(cmd: list[str], cwd: Path, env: dict[str, str]) -> str:
    p = sp.run(cmd, cwd=cwd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if p.returncode:
        raise RuntimeError(f"{Path(cmd[0]).name} exited {p.returncode}: {p.stdout}")
    return p.stdout


def lock(path: Path) -> dict[str, dict]:
    return {p["name"]: p for p in json.loads(path.read_text())["packages"]}


def git_top(path: Path, *args: str) -> str:
    return sp.check_output(
        ["git", "--no-optional-locks", "-C", str(path), *args], text=True
    ).strip()


def check_deps(mathlib: Path, pkg: Path, manifest: dict[str, dict]) -> list[Path]:
    dirs = []
    for name, info in sorted(manifest.items()):
        root = mathlib if name == "mathlib" else pkg / name
        require(
            root.is_dir() and git_top(root, "rev-parse", "HEAD") == info["rev"],
            f"Dependency revision mismatch: {name}.",
        )
        require(
            not git_top(root, "status", "--short", "--untracked-files=no"),
            f"Modified tracked dependency sources: {name}.",
        )
        d = root / ".lake/build/lib/lean"
        require(name != "mathlib" or d.is_dir(), "No mathlib compiled modules.")
        # No user project modules may be supplied by a dependency path.
        require(
            not any(
                (d / m).exists()
                for m in ("Singmaster", "Singmaster.olean", "OAI", "Growing07", "Target.olean")
            ),
            f"Project objects found under dependency {name}.",
        )
        dirs.append(d)
        print(f"Dependency {name}: {info['rev']}", flush=True)
    return dirs


def prep_deps(base: Path, env: dict[str, str], offline: Path | None) -> list[Path]:
    config = ROOT / "uniform"
    pins = lock(config / "lake-manifest.json")
    other = lock(ROOT / "eventual-eight/lake-manifest.json")
    require(pins == other, "Project dependency manifests differ.")
    if offline:
        print("Dependencies: using declared pinned checkouts with prebuilt external objects.", flush=True)
        return check_deps(offline, offline / ".lake/packages", pins)
    cfg = base / "deps"
    cfg.mkdir()
    for fn in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(config / fn, cfg / fn)
    print("Dependencies: fetching pinned checkouts and obtaining the mathlib cache.", flush=True)
    # Lake resolves exactly the checked-in manifest. It must not use a moving branch.
    cache = sp.run(["lake", "exe", "cache", "get"], env=env, cwd=cfg)
    require(cache.returncode == 0, "Failed to populate mathlib cache.")
    actual = lock(cfg / "lake-manifest.json")
    require(
        {k: (v["url"], v["rev"]) for k, v in pins.items()}
        == {k: (v["url"], v["rev"]) for k, v in actual.items()},
        "Lake changed the dependency pins.",
    )
    return check_deps(cfg / ".lake/packages/mathlib", cfg / ".lake/packages", pins)


def build(variant: str, out: Path, deps: list[Path], env: dict[str, str],
          workers: int, second: Path | None) -> None:
    start = time.monotonic()
    mod, thm, n = PROOF[variant]
    root = ROOT / variant
    out.mkdir()
    modules = {Path("Singmaster.lean")}
    for pre in ("Singmaster", "OAI", "PrimeNumberTheoremAnd", "Growing07"):
        modules.update(p.relative_to(root) for p in (root / pre).rglob("*.lean"))
    require(len(modules) == n, f"Expected {n} project modules for {variant}.")
    deps_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, [root, *deps])))
    compile_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, [out, *deps])))

    def get_deps(p: Path) -> tuple[Path, set[Path]]:
        txt = run(["lean", "--deps", str(p)], root, deps_env)
        own = set()
        for line in txt.splitlines():
            f = Path(line.strip()).absolute()
            require(f.suffix == ".olean", f"Unexpected output from --deps for {p}.")
            if f.is_relative_to(root):
                local = f.relative_to(root).with_suffix(".lean")
                require(local in modules, f"Project import not in release: {local}.")
                own.add(local)
            else:
                require(f.is_file(), f"Missing dependency object {f.name} needed by {p}.")
        return p, own

    def compile_one(p: Path) -> str:
        dst = out / p.with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-DautoImplicit=false"] if p.parts[0] == "OAI" else []
        return run(["lean", *flags, "-j", "1", "-o", str(dst), str(p)], root, compile_env)

    print(f"{variant}: finding the imports of {n} sources.", flush=True)
    with cf.ThreadPoolExecutor(max_workers=workers) as pool:
        graph = TopologicalSorter(dict(pool.map(get_deps, sorted(modules))))
        graph.prepare()
        jobs: dict[cf.Future, Path] = {}
        pending = []
        done_count = 0
        while graph.is_active():
            pending.extend(sorted(graph.get_ready()))
            while len(jobs) < workers and pending:
                p = pending.pop(0)
                jobs[pool.submit(compile_one, p)] = p
            finished, _ = cf.wait(jobs, return_when=cf.FIRST_COMPLETED)
            require(bool(finished), "Work scheduler made no progress.")
            for f in finished:
                p = jobs.pop(f)
                result = f.result()
                if result.strip():
                    print(result.rstrip(), flush=True)
                graph.done(p)
                done_count += 1
            if done_count // 100 > (done_count - len(finished)) // 100:
                print(f"{variant}: {done_count}/{n} compiled.", flush=True)
    require(done_count == n, "Incomplete project build.")
    print(f"{variant}: {n}/{n} compiled from source in {time.monotonic()-start:.1f}s.", flush=True)
    print(run(["lean", "-o", str(out / "Target.olean"), "Target.lean"], root, compile_env).strip(), end="", flush=True)
    comparison = run(["lean", "--run", "Compare.lean"], root, compile_env)
    require("theorem type matches" in comparison and "constants reachable" in comparison,
            f"{variant}: proof type comparison did not finish.")
    print(comparison.rstrip(), flush=True)
    check = out / "CheckRelease.lean"
    names = [thm]
    if variant == "uniform":
        names.insert(0, "Singmaster.singmaster")
    check.write_text(
        "import Singmaster\nimport Target\n\n"
        + "".join(
            f"example : IndependentTarget := {name}\n#print axioms {name}\n"
            for name in names
        )
    )
    audit = run(["lean", str(check)], out, compile_env)
    a = dict(re.findall(r"'([^']+)' depends on axioms: \[([^]]+)\]", audit))
    require(
        set(a) == set(names)
        and all(set(x.split(", ")) == AXIOMS for x in a.values()),
        f"{variant}: wrong theorem list or axioms.",
    )
    print(audit.rstrip(), flush=True)
    replay = run(["lean", "--run", "Verify.lean", mod, thm], root, compile_env)
    require(f"OK: fresh kernel replay of {thm}" in replay, "Kernel replay failed.")
    print(replay.rstrip(), flush=True)
    if second:
        # Trusted, pinned Lean4Lean verifier, built separately as documented.
        replay2 = run([str(second), mod, thm], root, compile_env)
        require(f"OK: fresh Lean4Lean replay of {thm}" in replay2, "Second replay failed.")
        print(replay2.rstrip(), flush=True)
    print(f"PASS {variant} ({time.monotonic()-start:.1f}s total).", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--only", choices=PROOF)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--offline-mathlib", type=Path,
                    help="Use a pinned, pre-built mathlib checkout with dependencies in .lake/packages.")
    ap.add_argument("--second-checker", type=Path,
                    help="Optional prebuilt pinned VerifyIndependent executable.")
    args = ap.parse_args()
    require(args.jobs > 0, "Number of jobs must be positive.")
    env = {k: v for k, v in os.environ.items()
           if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH"}}
    env.update(LEAN_NUM_THREADS="1", TZ="UTC")
    version = run(["lean", "--version"], ROOT / "uniform", env).strip()
    require(VER in version and GITHASH in version, f"Unexpected Lean compiler: {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="singmaster-verify-") as directory:
        w = Path(directory)
        dirs = prep_deps(w, env, args.offline_mathlib.resolve() if args.offline_mathlib else None)
        for variant in [args.only] if args.only else PROOF:
            build(
                variant, w / variant, dirs, env, args.jobs,
                args.second_checker.resolve() if args.second_checker else None,
            )


if __name__ == "__main__":
    main()
