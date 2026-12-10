> **ID:** `Wave 36.8` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2019
> **Target / Source:** [MathOverflow 346172](https://mathoverflow.net/q/346172)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/disjoint_positional_factors.py`](checks/disjoint_positional_factors.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Companion sparse-density method overlaps classical tiling periodicity/disjoint translates; retained scope is the exact Conj. 1 classification (distinguishing earlier MO 346172 examples).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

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
it is a closed integer half-line. The argument and conclusion also\rhold for an arbitrary sequence of radices b_i≥2 with place values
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

## Prior and scope audit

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
