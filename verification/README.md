# Verifying the release

Start with [the README](../README.md). Both archives count positions as ordered pairs, and the project's two theorem words “uniform” and “eventual” are intentionally distinct.

## Verification commands

Install the official Lean 4.34.1 toolchain using elan and run the following from the root of this release:

~~~sh
sha256sum -c SHA256SUMS
python3 scripts/verify.py --jobs 2
~~~

The command obtains the dependency revisions specified in both Lake manifests and populates the mathlib cache. It reads dependency objects only from those checkouts. It finds each project's module graph, creates fresh output directories, compiles every project module from source, and checks the exact theorem type. It also lists the axioms and replays the actual theorem dependency closure in the official Lean kernel in an empty environment. The temporary directory should have several GB free for both builds, in addition to the pinned upstream cache. A source build may take substantially longer than a cache download. On a machine with the pinned, prebuilt external dependencies already available:

~~~sh
python3 scripts/verify.py --jobs 2 --offline-mathlib /absolute/path/to/mathlib
~~~

The verification code checks the actual Git revisions of all local dependencies, not just their directory names. The optional `--second-checker /path/to/VerifyIndependent` runs the separately built Lean4Lean replay on the same project objects. For manually building and using that checker, see below.

## Recorded results

[Release rebuild and replay](release-replay.txt) · [Pinned manifest and target checks](pin-validation.txt)

Every project module was compiled from the release source in a fresh output directory (756 for the uniform theorem, 1,159 for the eventual bound). External Lean, mathlib and mathlib dependency objects were already built; these were not compiled from source as part of the release check. We checked the revision of each dependency, and loaded the published Lake manifest in a separate workspace against fresh checkouts at those revisions. That exercise did not depend on a cold remote cache download.

## Original problem formulation

The [Left to Solve task](https://lefttosolve.com/p/Singmaster.singmaster) names `Singmaster.singmaster` in [the pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Singmaster.lean#L49). [`BoardTarget.lean`](BoardTarget.lean) copies the problem's definition and proposition and proves by reflexivity that this is definitionally equal to the separate, mathlib-only [`uniform/Target.lean`](../uniform/Target.lean). This is a type comparison, not a run inside the Left to Solve checker. The board's theorem placeholder is not imported. In the uniform proof, `Compare.lean` independently checks the unfolded final theorem against `Target.lean`.

## Optional Lean4Lean checker

The Lean4Lean sources are not part of the mathematical proof or distributed with these sources. The [uniform wrapper](../uniform/verification/replay.py) and [eventual bound wrapper](../eventual-eight/verification/replay.py) compile the checker from Git objects at commit `0985461090fdbfc0d69aaf3454bbf9fc25679431` of [digama0/lean4lean](https://github.com/digama0/lean4lean), using Batteries at the already pinned rev. The wrappers verify the source blob identifiers before building. To run manually for one project with Lake, after its dependencies are installed:

~~~sh
# From either uniform/ or eventual-eight/, not both at once:
lake build
lake build Batteries
lake env python3 verification/replay.py /absolute/path/to/local/lean4lean-clone
~~~

The second implementation shares Lean's object loading and the same declaration closure selection, so it is not fully independent end-to-end. Neither formal check constitutes independent human peer review.
