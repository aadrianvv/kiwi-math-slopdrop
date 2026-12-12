> **ID:** `Wave 36.8` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2019
> **Target / Source:** [MathOverflow 346172](https://mathoverflow.net/q/346172)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/disjoint_positional_factors.py`](checks/disjoint_positional_factors.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Signed and negative-radix digit decompositions of Z and periodicity of tilings by a finite tile (Newman 1977) are classical; non-positional examples and non-separated pairs are in Meyerowitz's MO answer. Retained scope: exact Conj. 1 classification with the set of valid translations, infinitude of both factors, and Conj. 2(2) (upper Banach density zero).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-36-8.md)

---

# Disjoint positional additive factors of the integers

**Published target.** [Fujinomiya, MO346172 (2019), Conjecture 1](https://mathoverflow.net/questions/346172/partitioning-integers-into-two-parts-and-exploring-relationships-with-positional)
conjectures that two complementary negative-base digit families can
be made disjoint by opposite translations iff, past finitely many
positions, one family has all even positions and the other all odd
positions. We prove this, give the exact set of allowed translations,
and classify the same disjoint factorization property for both signs
and either base sign in the author's definition. We also prove the
author's asserted infinitude (asked in the paragraph before Conjecture
2) and the separate Conjecture 2(2), in the stronger form that the
union has zero upper Banach density. These are one paper/question slot.
Conjecture 2(1) and non-positional examples are already addressed in
the original thread by Meyerowitz; no new-solve credit for those.

## Statement

Fix an integer $`q`$ with $`|q|\ge2`$, put $`b=|q|`$, and for $`\Lambda\subseteq\mathbb Z_{\ge0}`$ let
$`S_q(\Lambda)`$ be the set of finite sums $`\sum_{i\in\Lambda}d_iq^i`$ with digits
$`d_i\in\{0,\dots,b-1\}`$, almost all zero. Following the source, a pair $`(A,B)`$ of sets of
integers is a *disjoint factorization* of $`\mathbb Z`$ if $`A\cap B=\emptyset`$ and
$`(a,b)\mapsto a+b`$ is a bijection $`A\times B\to\mathbb Z`$. It is *positional* (the source's
Definition) if $`A=u+\varepsilon_AS_q(\Lambda_1)`$, $`B=-u+\varepsilon_BS_q(\Lambda_2)`$ with
$`\mathbb Z_{\ge0}=\Lambda_1\sqcup\Lambda_2`$, $`u\in\mathbb Z`$, $`\varepsilon_A,\varepsilon_B\in\{\pm1\}`$.

**Theorem 1 (Fujinomiya's Conjecture 1).** Let $`q\le-2`$ and $`\varepsilon_A=\varepsilon_B=1`$.
Some $`u\in\mathbb Z`$ makes $`A\cap B=\emptyset`$ if and only if, for some $`N`$, one of
$`\Lambda_1,\Lambda_2`$ contains every even $`i\ge N`$ and the other every odd $`i\ge N`$.
If $`\Lambda_2`$ eventually contains the evens and $`\Lambda_1`$ the odds, the valid $`u`$ are exactly
those with $`2u<-N_\infty`$, where
```math
N_\infty=(b-1)\Big(\sum_{i\in\Lambda_1\ \mathrm{even}}b^i+\sum_{i\in\Lambda_2\ \mathrm{odd}}b^i\Big);
```
in the other case they are exactly those with $`2u>P_\infty`$, where
$`P_\infty=(b-1)\big(\sum_{i\in\Lambda_1\ \mathrm{odd}}b^i+\sum_{i\in\Lambda_2\ \mathrm{even}}b^i\big)`$.
For these $`u`$ one has $`A<B`$, respectively $`A>B`$. (For the source's examples (i)–(iv) this
gives the least admissible $`|u|`$ as $`16,121,8,40`$, the values reported there.)

**Theorem 2 (all positional pairs).** For $`q<0`$ and $`\varepsilon_A\ne\varepsilon_B`$ no $`u`$ gives
disjoint sets; for $`\varepsilon_A=\varepsilon_B=-1`$ the criterion of Theorem 1 is unchanged and the
valid $`u`$ are the negatives of those listed there. For $`q>0`$, a positional pair is a disjoint
factorization exactly when $`\varepsilon_A\ne\varepsilon_B`$, both $`\Lambda_1,\Lambda_2`$ are infinite,
and $`u\ne0`$ has sign $`\varepsilon_A`$.

**Theorem 3.** If $`(A,B)`$ is any disjoint factorization of $`\mathbb Z`$, then $`A`$ and $`B`$ are
infinite, and both have upper Banach density $`0`$; in particular $`A\cup B\ne\mathbb Z`$
(Conjecture 2(2) of the source).

## Signed digit intervals

Let b=|q|≥2, and let d_i range over 0,…,b−1. For a sequence E_i
of signs let D_k consist of the sums Σ_(i<k) E_i d_i b^i, and put

```math
N_k=(b-1) \sum_{i<k, E_i=-1} b^i, \\
P_k=(b-1) \sum_{i<k, E_i=+1} b^i.
```

Then D_k is precisely the integer interval [−N_k,P_k], with one
representation per integer. Indeed the assertion starts at k=0;
since N_k+P_k=b^k−1, the b translates of D_k by E_k d_k b^k
abut without gaps or overlaps. This is the induction step. Equivalently,
one can complement the digits at negative positions and subtract N_k.
The sets are nested (take the next digit to be zero), so the finite
support sums are exactly [−N_∞,P_∞]∩Z, permitting infinite endpoints.
The interval is Z iff each sign occurs infinitely often; otherwise
it is a closed integer half-line. The argument and conclusion also
hold for an arbitrary sequence of radices b_i≥2 with place values
b_0⋯b_(i−1) and per-position maximal digit b_i−1.

## Disjointness and classification

Let A=A0+u and B=B0−u, with disjoint complementary position sets
I,J. In the general definition use signs ε_A,ε_B on the two digit
families and set t=sgn(q). In A+B (the translations cancel), the
sign E_i is ε_A t^i on I, ε_B t^i on J. In B0−A0, it is
−ε_A t^i on I, ε_B t^i on J. The lemma gives two exact tests:

- The sum map is bijective onto Z iff the sum sign sequence contains
  infinitely many of each sign.
- The sets are disjoint iff 2u lies strictly outside the difference
  interval [−N_∞,P_∞] from the difference signs. In particular some
  integer u works iff those signs are eventually constant.

For q<0 and ε_A=ε_B=+1, the sum sign is always (−1)^i regardless of
the digit split. The difference sign is −(−1)^i on I and (−1)^i on J.
It is eventually constant iff the split eventually agrees with
the even/odd partition, up to swapping the two families. If the
difference signs are eventually positive, precisely the u satisfying
2u<−N_∞ work; if eventually negative, precisely the u satisfying
2u>P_∞ work. This proves both directions and the translation formula
for Conjecture 1. In these two cases the two bounded extrema of the
individual families have the same endpoints used in the test, so
the disjoint positional families are actually separated in order.

The general positional classification follows directly. For q<0, if
ε_A≠ε_B, the difference signs alternate independently of I,J, so
disjointness is impossible. For ε_A=ε_B=−1 the result for +1,+1
simply has both signs reversed. For q>0 the sum can cover Z only
if the sign choices oppose and each index set is infinite; this
is sufficient and the difference signs are then constant everywhere,
so the opposite translations making the factors disjoint are
exactly the strict nonzero half-line specified above.

## General disjoint factors are infinite and uniformly sparse

Suppose arbitrary A,B⊂Z are disjoint and the sum map is bijective.
If A is a singleton, B=Z, contradicting disjointness. If A is finite
of size at least two, put a₀=min A and L=max A−a₀>0. Write
b(x)=1_B(x). The sum equation says
Σ_(a∈A) b(x−(a−a₀))=1 for every x, by reindexing the argument
of the original sum equation (not by shifting either set).
The offsets 0 and L both occur. Thus the equation determines b(x)
from the previous L bits, and also determines b(x−L) from the
following L bits. The two-sided sequence of finitely many L-bit
states is periodic because the shift is deterministic in both
directions. (This is the usual elementary proof of periodicity
for integer tilings by a finite tile.)

Take a positive period m, and let R be the residues of B. The
residue map from A×R to Z/m via addition is bijective: two
congruent sums with distinct pairs lift to two representations of
the same actual integer using the period of B. Surjectivity follows
from the actual sum equation. Changing + to − also gives an
injective map, as a−r=a'−r' modulo m gives a+r'=a'+r, and therefore
it is bijective by size. Choose a−r=0 modulo m. Then a∈A∩B, a
contradiction. Thus both factors are infinite, by symmetry.

For any k choose k distinct elements a_i of A. The translates
B+a_i are pairwise disjoint by the sum uniqueness. For every integer
interval I of length n, the translates of B∩I are all contained
in an interval of length n+max a_i−min a_i. Thus
k|B∩I|≤n+max a_i−min a_i. Take the supremum over I,
then limsup as n→∞, then arbitrarily large k. The upper Banach
density of B is zero, and similarly for A. Their union has upper
Banach density zero and therefore cannot be all of Z, proving
Conjecture 2(2). This uses only classical periodicity and packing
observations, not a claim of a new density method for integer tilings.

## Prior work and what is new

- **Source thread.** [MO 346172](https://mathoverflow.net/q/346172) (C. Fujinomiya, 2019) states
  Conjectures 1 and 2 and reports computer searches; examples (i)–(iv) there agree with the
  translation formula of Theorem 1. Its only answer (A. Meyerowitz,
  [answer 346222](https://mathoverflow.net/a/346222)) builds non-positional disjoint factorizations
  by a greedy column construction, with $`A`$ containing $`1,-5`$ and $`B`$ containing $`-1,6`$; the
  asker's replies under it read "it seems that my intuition is wrong" and "I got it before proving
  Conjecture 1". So the non-positional examples, and pairs that are not separated in order (which
  bear on Conjecture 2(1) for general pairs; that construction is not re-checked here), are
  Meyerowitz's; Conjecture 1 was left open. The companion
  [Math.SE 3403704](https://math.stackexchange.com/questions/3403704) has no answer.
- **Classical ingredients.** Unique signed-digit representation over an interval, for variable
  radices, is the standard mechanism of direct-sum decompositions of $`\mathbb Z`$ by digit sets
  (de Bruijn, *Some direct decompositions of the set of integers*, Math. Comp. 18 (1964) 537–546,
  and the additive-systems literature it started). Periodicity of $`B`$ when $`A\oplus B=\mathbb Z`$
  with $`A`$ finite is D. J. Newman, *Tesselation of integers*, J. Number Theory 9 (1977) 107–111;
  see also Łaba–Zakharov, *On the minimal period of integer tilings*, Bull. LMS (2025),
  [doi:10.1112/blms.70023](https://doi.org/10.1112/blms.70023). The packing bound for upper Banach
  density is elementary.
- **New here.** The disjointness criterion ($`2u`$ outside the difference interval), hence the proof
  of Conjecture 1 with the exact set of valid translations and the classification for all signs and
  bases (Theorems 1–2); the residue-swap argument that a disjoint factorization has no finite factor,
  and the resulting proof of Conjecture 2(2) (Theorem 3). No earlier proof of these was found.

## Reproducibility

The proofs above use no computation. `python3 checks/disjoint_positional_factors.py` (standard
library only, under a second) checks the signed-digit interval lemma for all bases $`2\le b\le6`$, all
$`k\le6`$ and all sign patterns, printing `630 exact signed finite-prefix interval tests`; it is a
sanity check (SANITY-ONLY), since the lemma is proved by induction.

## Search notes (original)

The original 2019 thread gives non-positional examples by enlarging
finite unique-sum pairs, but explicitly leaves Conjecture 1 in the
author's follow-up comment. The earlier [Math.SE post](https://math.stackexchange.com/questions/3403704)
and searches by the MO ID, title, author, base sign, and exact
criterion do not yield a matching exact proof in the sources
inspected. General negative and signed radices are classical;
the specific disjointness criterion is the contribution. The
periodicity step is known in integer tilings; see e.g.
[On the minimal period of integer tilings](https://doi.org/10.1112/blms.70023).
No exact public Lean/Cinna/Hexagon match was located by source-ID
and title searches. No priority certification.
