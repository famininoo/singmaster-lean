# Sources, licenses and changes

The proof uses earlier work substantially. The following attribution
also distinguishes the uniform result from earlier bounds which still
grow with the target integer. The numerical optimum is not determined.

## Statement and published interior theorem

- The problem is the uniform boundedness formulation, not the possible
  sharp bound 8. Compare [Formal Conjectures,
  Wikipedia/Singmaster.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Singmaster.lean).
  No dependency on the Formal Conjectures library is needed.
- K. Matomäki, M. Radziwiłł, X. Shao, T. Tao and J. Teräväinen,
  [Singmaster's conjecture in the interior of Pascal's triangle](https://arxiv.org/abs/2106.03335),
  *Q. J. Math.* **73** (2022), 1137–1177,
  [doi:10.1093/qmath/haac006](https://doi.org/10.1093/qmath/haac006),
  Theorem 1.3 (main assertion). The formal statement is
  `Singmaster.MRSTT`. This bound is a theorem of the enclosed development,
  not a new axiom. The final reduction only needs the case ε = 1/30.

## Port of the interior proof

**Mohammad Razeghi, SingmasterBounds: Lean 4 formalization of bounds
for Singmaster's conjecture**, version 1.0.0 (2026-12-02).
[Source at 6bbbb9385706b1188192799e5a863deb31f4d0e1](https://github.com/razeghi71/SingmasterBounds/tree/6bbbb9385706b1188192799e5a863deb31f4d0e1).
See [LICENSE-SingmasterBounds](LICENSE-SingmasterBounds), Apache-2.0,
and the attribution in the files.

- Ported `Singmaster/{Defs,LeftHalf}.lean` and the 44 modules under
  `Singmaster/MRSTT/`. Reduced imports, supplied compatibility imports
  and added port notices. The original `Singmaster/Main.lean` is the
  source for the *interior-only* composition in the new
  `Singmaster/Inner.lean`. The present `Singmaster/Main.lean` is not the
  original upstream main file.
- Outside `MRSTT/PNT.lean`, changes to proof elaboration are limited
  to local heartbeat budgets in `Interior.lean` and `VanDerCorput.lean`,
  direct nonnegativity and multiplication reasoning in `VanDerCorput.lean`,
  and arithmetic-function subtraction via addition of a negative in
  `Vaughan.lean` and `PrimeSums/TypeII.lean`. The input statements have
  not been relaxed.
- The separate square-root upper bound in SingmasterBounds is prior
  work. It is not the bounded-multiplicity proof here and that branch
  of the repository is not needed.

## Prime number theorem

**Alex Kontorovich, Terence Tao and contributors, Prime Number Theorem
and More.** [Source at 471f10c8164d59ed782680c5cd5d884e632e43c9](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9).
The 13-module closure of `MediumPNT` is ported from Lean 4.36.0.
The [license](PrimeNumberTheoremAnd/LICENSE) and
[citation](PrimeNumberTheoremAnd/CITATION.cff) are unchanged from the
pin. [PORT.txt](PrimeNumberTheoremAnd/PORT.txt) records the API and blueprint changes.
The reproducible build instructions
are in the [release README](../README.md).

The application in [MRSTT/PNT.lean](Singmaster/MRSTT/PNT.lean) now
uses the error factor exp(−c (log x)^(1/10)) rather than the stronger
exp(−c (log x)^(1/2)). Both yield every fixed negative power of log x.
The general comparison is proved there and the original application
statements, including the square-root case, are retained.

## Tensor prices, polarization and related tools

**OpenAI, mathematics release**, [Lean sources at
d8a83e95f2784780115951f4e26343f0de305676](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean).
See [OAI-LICENSE.txt](OAI-LICENSE.txt), Apache-2.0.

The 369 files under `OAI/` are **unchanged git blobs** at that pin,
with the repository prefix `lean/` removed. [OAI-commit.txt](OAI-commit.txt)
lists the pin and their IDs. They are built with the upstream
`autoImplicit = false` setting. Important results used include
`OAI.NumberTheory.ABC.HeightPrice.exists_price` and
`OAI.NumberTheory.ABC.Polar.polar`. The code also imports definitions,
lemmas and constructions from that source; the imported library is not
just two theorem statements. The abc or Vojta conjecture is not assumed
as a black box.

Some *local* files in `Singmaster/` adapt arguments of the same source,
including the slot-counting and Witt encodings, graph lifts, jet decoding
and transfer, Hermite leakage, splitting and reduction, comparison
sampling and copying. See the notices in `SlotRectangle`,
`WittEncoded`, `WittEncodeResidual`, `GraphLift`, `GraphRead`,
`GraphCartier`, `GraphTransfer`, `GraphLeak` and
`Price/{Arch,Lift,Primes,Shared,WittLift}`. The proof strategy owes a
substantial debt to the tensor comparison, concentration and transport
methods of the [OpenAI mathematics release](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676).

## Checking software and identifiers

The standard build uses Lean 4.34.1 and the
[pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
The official replay calls `Lean.Replay` from that toolchain. The optional
second replay uses **Mario Carneiro and contributors, Lean4Lean**,
[0985461090fdbfc0d69aaf3454bbf9fc25679431](https://github.com/digama0/lean4lean/tree/0985461090fdbfc0d69aaf3454bbf9fc25679431)
and Batteries `f2effa3d803fda822b1f97b806c47cf2adfbcbc2`. The checker
sources from these projects are not redistributed or imported into the
mathematical argument. They are compiled locally for the optional check.

[upstream-blobs.txt](upstream-blobs.txt) lists original git objects for
the two ports and selected OpenAI sources used in local adaptations.
These git IDs refer to **original** files, not the changed port files.
Use [SHA256SUMS](../SHA256SUMS) for the exact bytes in this release.
Licenses of the upstream works apply to their respective material.
