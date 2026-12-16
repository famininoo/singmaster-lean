"""Optional second replay: invoke under lake env; see README.md.
No network calls. Reads the specified local Lean4Lean Git repository.
Uses a temporary build directory and the existing project search path.
"""
from __future__ import annotations
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import hashlib
import os
import re
import subprocess as sp
import tempfile

PIN = "0985461090fdbfc0d69aaf3454bbf9fc25679431"
BATTERIES = "f2effa3d803fda822b1f97b806c47cf2adfbcbc2"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def run(cmd, **kwargs):
    return sp.run(cmd, check=True, **kwargs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path, help="Local digama0/lean4lean Git clone")
    ap.add_argument("--smoke-test", action="store_true",
                    help="Recheck a small theorem rather than the full target")
    args = ap.parse_args()
    repo = args.repo.resolve()
    require((repo / ".git").is_dir(), "Use a local Lean4Lean Git clone")
    require("version 4.34.1," in sp.check_output(["lean", "--version"], text=True),
            "Expected Lean 4.34.1")
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
    batt = next((p.parents[3] for p in paths if
        (p / "Batteries/Tactic/OpenPrivate.olean").is_file()), None)
    require(batt is not None, "Run in the project root via lake env python3")
    require(sp.check_output(["git","-C",str(batt),"rev-parse","HEAD"], text=True).strip()
            == BATTERIES, "Unexpected Batteries checkout")
    hashes = {}
    for line in (HERE / "checker-blobs.txt").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ",1)
        hashes[name] = digest
    modules, texts = {}, {}
    def visit(m):
        if m in modules:
            return
        require(re.fullmatch(r"(Lean4Lean|Batteries)([.]\w+)+",m), "bad name: "+m)
        p = m.replace(".","/") + ".lean"
        if m.startswith("Lean4Lean."):
            data = sp.check_output(["git","-C",str(repo),"show",PIN+":"+p])
            texts[p] = data
        else:
            data = (batt / p).read_bytes()
        digest = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        require(hashes.get(p) == digest, "source differs: "+p)
        imports = re.findall(r"^(?:(?:meta|public|private) )*import (?:all )?([\w.]+)",
                             data.decode("utf-8"), re.M)
        modules[m] = [k for k in imports if k.split(".")[0] not in ("Std","Lean","Init")]
        for k in modules[m]:
            visit(k)
    visit("Lean4Lean.Replay")
    require(len(modules)==27 and len(texts)==18, "unexpected dependency count")
    order = list(TopologicalSorter(modules).static_order())
    with tempfile.TemporaryDirectory(prefix="singmaster-replay-") as tmp:
        wd = Path(tmp)
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str,[wd]+paths)))
        for p,data in texts.items():
            (wd/p).parent.mkdir(exist_ok=True,parents=True)
            (wd/p).write_bytes(data)
        (wd/"VerifyIndependent.lean").write_bytes((HERE/"VerifyIndependent.lean").read_bytes())
        objs = []
        for m in order+["VerifyIndependent"]:
            p = m.replace(".","/")
            obj = Path("build") / (p+".o")
            (wd/obj).parent.mkdir(exist_ok=True,parents=True)
            if m.startswith("Batteries."):
                c = batt / ".lake/build/ir" / (p+".c")
                require(c.is_file(), "missing "+p+".c; run lake build Batteries")
            else:
                c = Path("build") / (p+".c")
                run(["lean","-o",p+".olean","-c",str(c),p+".lean"],cwd=wd,env=env)
            run(["leanc","-O2","-c",str(c),"-o",str(obj)],cwd=wd,env=env)
            objs.append(str(obj))
        exe = wd/"VerifyIndependent"
        run(["leanc","-o",str(exe),*objs],cwd=wd,env=env)
        print("Built second checker from pinned sources.",flush=True)
        mod, thm = ("Singmaster.Core","Singmaster.row_le_choose") if args.smoke_test else \
                   ("Singmaster.Eight","Singmaster.eventual_eight_and_3003")
        run([str(exe),mod,thm],cwd=ROOT,env=env)


if __name__ == "__main__":
    main()
