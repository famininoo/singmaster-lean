---
title: "Singmaster’s Conjecture and an Eventual Bound of Eight"
subtitle: "A Lean 4 formalization · Technical note and supplement"
date: "16 December 2026"
author: "Singmaster Lean project"
geometry: margin=27mm
fontsize: 11pt
colorlinks: true
linkcolor: blue
urlcolor: blue
numbersections: true
abstract: |
  We present two Lean 4 developments on multiplicities in Pascal’s triangle. The first proves that the number of occurrences of an integer greater than one is bounded independently of that integer, the existence form of Singmaster’s conjecture. The second proves that every sufficiently large integer occurs at most eight times and checks the classical example of eight occurrences at 3003. It does not give a numerical threshold or a global upper bound of eight. This note describes the counting and arithmetic steps and how to check the formal conclusions. It has not been independently peer reviewed.
---

# Statements and counting convention

Let
$$
S(t)=\{(n,k)\in\mathbb{N}^2: 1\le k<n,\ \tbinom{n}{k}=t\},
\qquad N(t)=|S(t)|.
$$
The entries are ordered row and column positions. Distinct positions related by $k\mapsto n-k$ count separately. We exclude the two boundary ones; here $t>1$. The set $S(t)$ is finite: by symmetry we may take $2k\le n$; for a positive left-half column, $n=\binom{n}{1}\le\binom{n}{k}=t$.

The exact statements follow. Finiteness is explicit alongside the upper bounds, so they do not rely on any convention for the natural-valued cardinality of an infinite set.

1. **Uniform boundedness.** There exists $C\in\mathbb{N}$ such that $N(t)\le C$ for every $t>1$. The entry is [`Singmaster.singmaster`](../uniform/Singmaster/Main.lean); `Singmaster.singmaster_explicit` unfolds the solution set without changing the claim.
2. **Eventual bound and finite example.** There exists $T\ge2$ such that $N(t)\le8$ for every $t\ge T$. In addition, $N(3003)=8$. The paired statement is [`Singmaster.eventual_eight_and_3003`](../eventual-eight/Singmaster/Eight.lean).

The release does not calculate $C$ or $T$ and does not claim $N(t)\le8$ for all $t>1$. The eventual bound and the finite example also do not show that 8 is attained for arbitrarily large $t$.

# The uniform bound

## Reduction to the left half

Write $L(t)=\{(n,k)\in S(t):2k\le n\}$. In a fixed positive column there is at most one entry equal to $t$, since $\binom{n}{k}$ increases strictly with $n$ once $n\ge k$. Also $N(t)\le 2|L(t)|$ by reflection.

The key input is [`Singmaster.outer`](../uniform/Singmaster/Outer.lean), a two-column exclusion. There is an integer $m$ for which there cannot be two positions $(a,k),(b,K)\in L(t)$ with
$$
m+2\le k<K\qquad\text{and}\qquad K^{mK}\le t.
$$
The implementation proves the equivalent negation of a family of collisions, one for each $m$, and converts that to the single cutoff using classical choice. In asymptotic form it excludes a sequence of collisions with both column indices growing and $K\log K=o(\log t)$.

Fix $m$ before partitioning the left half. The columns $k<m+2$ together contribute at most $m+1$ positions. Among the remaining columns the positions with $n>k^{m+2}$ contribute at most one. If two occurred, the larger column would satisfy the power condition by [`power_le_choose`](../uniform/Singmaster/Reduction.lean). For $n\le k^{m+2}$, the column must grow as $t$ grows. Hence for sufficiently large $t$ these points lie in the interior region
$$
(\log n)^7\le(\log k)^{10}.
$$
Theorem 1.3 of Matomäki, Radziwiłł, Shao, Tao and Teräväinen [1], with $\varepsilon=1/30$, bounds the number of these left-half points by two. See [`interior_of_published`](../uniform/Singmaster/Asymptotic.lean) for the power-to-log step.

These contributions bound $|L(t)|$ for large $t$. The finitely many remaining $t$ each have finite multiplicity, and reflection then gives a uniform bound. In [`of_regions`](../uniform/Singmaster/Reduction.lean) the witness is $2(m+5+t_0)$ in terms of the outer and interior cutoff witnesses. This is a symbolic expression, not an evaluated bound.

## How the outer exclusion is formalized

Read [`Outer.lean`](../uniform/Singmaster/Outer.lean) first. The following describes how the arithmetic proof is organized; it does not replace the local inequalities and constructions checked by Lean.

- **Integer data and short directions.** Assume a family of left-half collisions. [`Separation.lean`](../uniform/Singmaster/Separation.lean) obtains simultaneous separation for short directions of the two rows. The integer argument groups complete prime powers rather than incurring a loss for each prime divisor. The rectangular degree bounds in [`Grid.lean`](../uniform/Singmaster/Grid.lean) control translates; the actual application uses [the finite-field variant](../uniform/Singmaster/GridFinite.lean).
- **Local certificates and a common number field.** The Witt quotient and polynomial representatives in [`WittCertificate.lean`](../uniform/Singmaster/WittCertificate.lean), [`ProbeCertificate.lean`](../uniform/Singmaster/ProbeCertificate.lean) and [`ProbeScaled.lean`](../uniform/Singmaster/ProbeScaled.lean) encode the two equations together. [`Roots/Plan.lean`](../uniform/Singmaster/Roots/Plan.lean) organizes the digit data and auxiliary primes and matches the prescribed branches. [`GraphCalibrate.lean`](../uniform/Singmaster/GraphCalibrate.lean) chooses one sign array before taking large test characteristics.
- **Integral comparison.** [`Transport/Supply.lean`](../uniform/Singmaster/Transport/Supply.lean) constructs integral matrices with simultaneous approximation and leakage bounds. [`Price/WittLift.lean`](../uniform/Singmaster/Price/WittLift.lean) provides arbitrarily large compatible tests. This does not require all sufficiently large primes to split.
- **The four cuts.** [`Price/Caps.lean`](../uniform/Singmaster/Price/Caps.lean) and [`Price/Cuts.lean`](../uniform/Singmaster/Price/Cuts.lean) compare four rank bounds on the same error tensor. The coefficients of the potentially large shared label/order term agree in the weighted comparison, so the separation gain survives. [`CutOffer.lean`](../uniform/Singmaster/CutOffer.lean) and [`Price/Main.lean`](../uniform/Singmaster/Price/Main.lean) assemble the actual data and close the argument.

The comparison uses OpenAI’s formal source theorems `HeightPrice.exists_price` and `Polar.polar` in the `OAI.NumberTheory.ABC` namespace, and related constructions [2]. The uniform proof does not take the conclusion of rational $abc$ as an input. The [uniform port record](../uniform/PORTS.md) lists imports and adaptations. Independently of the outer argument, [`Inner.lean`](../uniform/Singmaster/Inner.lean) uses the ported formal proof of the published interior theorem, based on SingmasterBounds and Prime Number Theorem and More [3, 4].

# Supplement: the eventual bound of eight

The uniform argument let all the small columns below $m+2$ contribute. The sharper development bounds the number of nontrivial exterior positions, including those small columns, by **one**. Such a position is a point in $L(t)$ with $k\ge2$ outside the interior inequality. For any *fixed* $M$, each such point with sufficiently large $t$ satisfies $k^{Mk}\le t$. This follows by contraposition from the same power-to-log estimate and holds even for bounded columns. See [`outerRange_power`](../eventual-eight/Singmaster/SharpConditional.lean).

## Three ways to exclude an exterior collision

For two candidate columns $d<K$, distinguish three cases.

1. **Two columns beyond the uniform cutoff.** If $d\ge m+2$, the uniform exclusion handles the pair as soon as $K^{mK}\le t$. The corresponding proof is reused in [`Growing07/Outer.lean`](../eventual-eight/Growing07/Outer.lean) with its own namespace.
2. **One fixed and one large column.** For each $2\le d<m+2$, the development gives $M(d)$ excluding collisions with $K\ge M(d)+2$ and $K^{M(d)K}\le t$. Otherwise there would be a sequence of forbidden collisions with unbounded $K$. See [`Roots/Fixed.lean`](../eventual-eight/Singmaster/Roots/Fixed.lean) and [`ShortTail.lean`](../eventual-eight/Singmaster/ShortTail.lean). Compared with the two-growing-columns proof, the short side is digitized. The construction narrows the Witt window, uses a one-sided grid degree argument, and introduces two copies of the growing-label table for the rectangular transfer. The multiplier separates a quotient from a remainder before transporting the truncated identities. The copied table does not turn the fixed column into a growing column.
3. **Two fixed columns.** For $2\le d<K$ fixed, sufficiently large common values of the binomial polynomials are excluded by [`fixed_pair`](../eventual-eight/Singmaster/PairFinal.lean). A critical value of the lower-degree choose polynomial is missing from the upper-degree one. A Belyi polynomial of degree $D$ marks the values and gives radical-support bounds with a strict degree saving. After clearing fixed denominators, a rational $abc$ estimate with exponent close enough to one contradicts growth of order $t^D$. This step uses the upstream **proved** Lean term `Rational.reduction finite_obstruction` and the Belyi construction [2], not a new $abc$ axiom. It proves the fixed-pair finiteness needed here without taking an external statement of Siegel’s theorem as a premise. See [`PairCritical.lean`](../eventual-eight/Singmaster/PairCritical.lean), [`PairBelyi.lean`](../eventual-eight/Singmaster/PairBelyi.lean) and [`PairEstimate.lean`](../eventual-eight/Singmaster/PairEstimate.lean).

## The order of cutoffs

First choose $m$, and then the finitely many $M(d)$ for $2\le d<m+2$. Choose one integer $R$ at least $m+2$ and all the $M(d)+2$. Take the exterior power threshold for $M=R$. Cases 1 and 2 now apply when $d\ge m+2$ or when $d<m+2$ and $K\ge R$, respectively. The finitely many remaining pairs $2\le d<K<R$ are handled by the maximum of their fixed-pair thresholds. This choice order avoids assuming uniformity in an estimate initially known only for each fixed $d$ or each fixed pair.

Eventually there is thus at most one nontrivial exterior position. Column 1 contributes at most one position and the interior contributes at most two. Reflection gives $2(1+2+1)=8$. The cutoff and counting arguments appear in [`SharpConditional.lean`](../eventual-eight/Singmaster/SharpConditional.lean). [`Joined.lean`](../eventual-eight/Singmaster/Joined.lean) assembles the proved inputs.

## The finite example at 3003

The classical example [1, equation (1.2)] has the left-half positions $(3003,1)$, $(78,2)$, $(15,5)$ and $(14,6)$, each distinct from its reflection. They exhaust the possibilities: columns at least 7 start at $\binom{14}{7}=3432$ or above in the left half, and columns 3 and 4 bracket 3003 strictly between consecutive rows. The check is [`exactly_eight`](../eventual-eight/Singmaster/Exact3003.lean). It is independent of where the eventual threshold lies.

# Formal checking and scope

Each project’s `Target.lean` states its conclusion using only mathlib. The checks elaborate that statement separately from the proof, compare its type and relevant constants, and replay the proof closure in a fresh Lean kernel environment. The only axioms in the checked closures are `propext`, `Classical.choice` and `Quot.sound`. The [verification record](../verification/README.md) specifies which sources were rebuilt and which prebuilt upstream dependencies were used.

The two projects use the same pinned Lean toolchain and mathlib. They are verified separately so that module names cannot resolve across their search paths. The second kernel implementation Lean4Lean [5] reads the same compiled declaration closure. This gives a further implementation check; it is not an independent mathematical review. This note explains the architecture of the formal proofs, but its prose is not itself machine-checked. GPT-6.3 Astra made substantive contributions to the mathematical research, the Lean proofs and the exposition.

# Sources

1. K. Matomäki, M. Radziwiłł, X. Shao, T. Tao and J. Teräväinen. *Singmaster’s conjecture in the interior of Pascal’s triangle*. Q. J. Math. **73** (2022), 1137–1177. [DOI 10.1093/qmath/haac006](https://doi.org/10.1093/qmath/haac006).
2. OpenAI. *Mathematics release*. [Repository and Lean source, commit d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). See the port records for imported sources and local adaptations.
3. M. Razeghi. *SingmasterBounds: Lean 4 formalization of bounds for Singmaster’s conjecture*. [Repository, commit 6bbbb938](https://github.com/razeghi71/SingmasterBounds/tree/6bbbb9385706b1188192799e5a863deb31f4d0e1).
4. A. Kontorovich, T. Tao and contributors. *Prime Number Theorem and More*. [Repository, commit 471f10c8](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9).
5. M. Carneiro and contributors. *Lean4Lean*. [Repository, commit 09854610](https://github.com/digama0/lean4lean/tree/0985461090fdbfc0d69aaf3454bbf9fc25679431).
