# Singmaster’s Conjecture and an Eventual Bound of Eight

This release contains two Lean 4 proofs about the number of times an integer occurs in Pascal’s triangle. We count ordered pairs `(n, k)` with `1 ≤ k < n` and `Nat.choose n k = t`, including both reflected positions when distinct.

| Result | Lean entry point |
| --- | --- |
| **Uniform boundedness (Singmaster’s conjecture):** there is one bound valid for every integer `t > 1`. | [`Singmaster.singmaster`](uniform/Singmaster/Main.lean), also written without abbreviating its solution set as `Singmaster.singmaster_explicit` |
| **Eventually at most eight:** there is a threshold `T ≥ 2` such that every `t ≥ T` occurs at most eight times. The same development checks that 3003 occurs exactly eight times. | [`Singmaster.eventual_eight_and_3003`](eventual-eight/Singmaster/Eight.lean) |

**This release does not supply a numerical threshold or prove that the global maximum is eight.** The finite example at 3003 is known and need not lie above the threshold. The technical note has not been independently peer reviewed.

- [Research note and supplement](docs/Research-Note.md) · [PDF](docs/Singmaster-Lean-Technical-Note.pdf) · [中文导读](docs/README.zh-CN.md)
- [Reproduction instructions and validation record](verification/README.md)
- Sources and licenses: [uniform](uniform/PORTS.md) · [eventual eight](eventual-eight/PORTS.md) · [license map](LICENSING.md)

## Reproduce the proof checks

On Linux with Git, Python 3.10 or newer, and [elan](https://github.com/leanprover/elan), verify the source manifest and run the verifier from the repository root:

~~~sh
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.34.1
python3 scripts/verify.py --jobs 2
~~~

Allow substantial disk space for the external dependency cache, and expect a long-running clean compilation. Use `--only uniform` or `--only eventual-eight` to check one result. If you already have a verified checkout of the pinned mathlib revision and its compiled dependencies, pass `--offline-mathlib /path/to/mathlib`. The script recompiles the project modules into fresh temporary directories, compares the targets with separately elaborated statements, and replays their dependency closures in the official Lean kernel. Existing project objects are not reused.

The Lake projects under `uniform/` and `eventual-eight/` are independent. Do not put both on the same `LEAN_PATH`. Both pin Lean **4.34.1**, mathlib **d13f23b7**, and mathlib’s dependencies in their manifests.

## Attribution

Release maintainer and contact: [famininoo](https://github.com/famininoo). The human project initiator selected the problem and directed the work and release. GPT-6.3 Astra performed substantive work on the mathematical arguments, the Lean formalization and the technical exposition. The [port records](uniform/PORTS.md) distinguish release contributions and adaptations from earlier published proofs and formal developments. Their authors are not implied to endorse this release.
