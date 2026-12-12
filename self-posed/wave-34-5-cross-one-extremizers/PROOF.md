> **ID:** `Wave 34.5` · **Category:** Self-Posed Follow-Up
> **Field:** Posets, set systems and topology · **Source Year:** —
> **Target / Source:** [Self-posed](https://arxiv.org/abs/1712.01763)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/cross_one_extremizers.py`](checks/cross_one_extremizers.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Product bound 2^(n−1): Frankl–Rödl, as eq. (1) of Alon–Lubetzky (2006); the four maximizer types are Alon–Lubetzky's extremal family (5) at l=1, which they prove only for l ≥ l0; 3/4 gap: Melo–Winter (2019, Thm. 3.1). Retained scope: proof of that classification at l=1, the sharp 3/4 stability and the count.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-34-5.md)

---

# The extremal and near-extremal cross-exact-one pairs

**Scope.** [MO 516995](https://mathoverflow.net/questions/516995/two-sets-with-special-intersection-properties)
asks for structure of pairs of set families whose cross-intersections
are all singletons. This gives a product-extremal and sharp
near-extremal classification, **not** a classification of all
inclusion-maximal pairs. The product bound is classical (see (1) of
[Alon–Lubetzky](https://arxiv.org/abs/math/0608173)); the binary
dimension argument already answers the related size-only
[MO 518056](https://mathoverflow.net/questions/518056/size-of-1-meet-family-pairs-in-0-ldots-n).
Do not count that as a new answer.

Let A and B be two nonempty families of subsets of an n-set, n≥1,
such that every pair across A×B intersects in exactly one element.
The maximum product |A||B| is 2^{n−1}. The maximizers, up to permuting
coordinates, swapping families, and relabeling the free bits, have
the following form. Some core of c coordinates, c=1,2,3,4, has the
displayed two membership lists (x is a free bit on the first side,
y,z independently free on the second side). Every remaining
coordinate carries a fresh free bit in one family and is identically
zero in the other.

```math
\begin{array}{c|l|l}
c & A\text{ membership} & B\text{ membership}\\
1 & (1) & (1)\\
2 & (x,1-x) & (1,1)\\
3 & (1-x,x,x) & (1,y,1-y)\\
4 & (x,x,1-x,1-x) & (y,1-y,z,1-z).
\end{array}
```

Moreover, if |A||B|>(3/4)2^{n−1}, the pair is contained in one
of these maximizing pairs. The 3/4 threshold is sharp for n≥3.

## 1. The dimension argument and the strict stability threshold

View each set as a vector over R. Fix a_0∈A,b_0∈B, and let U,V be
the spans of differences from a_0,b_0, of dimensions p,q. Since
a·b=1 for all cross pairs, U is orthogonal to V and to b_0, and a_0
is orthogonal to V. But a_0·b_0=1, so a_0 is not in U. Thus
p+q≤n−1. By choosing independent coordinate projections, the affine
spaces a_0+U and b_0+V project bijectively to R^p and R^q; their
binary points project injectively to the corresponding binary cubes.
Hence |A||B|≤2^{p+q}≤2^{n−1}.

If the product exceeds (3/4)2^{n−1}, then p+q=n−1 and each family
occupies more than three quarters of its projected binary cube.
Each original coordinate is an affine function of the selected
coordinates. An affine function with two or more nonzero coefficients
can take binary values on at most three quarters of the binary cube:
fix other variables, and on the chosen two the four values are
r,r+s,r+t,r+s+t with s,t nonzero; these cannot all belong to {0,1}.
If r,r+s,r+t are binary, the latter two must both equal 1−r,
which puts the fourth outside {0,1}. A one-variable function
nonbinary at one value fails on at least half the cube, and an
invalid constant fails everywhere. It follows that every coordinate
is a constant 0 or 1, a free bit, or its complement. Thus each affine
cube can be filled to all its binary points. This preserves the
intersection property since all pairs in the affine spans have dot
product one, by the orthogonality relations already proved.
The product of the filled cubes is 2^{n−1}.

## 2. Classification of the filled cubes

For each coordinate, multiply its membership functions on the two
sides. The nonzero products must partition the full assignment cube
into their supports because their sum is identically one. Such
a product is either the constant 1, an indicator of a half cube
(one literal), or an indicator of a quarter cube (one literal
from each side). Inactive coordinates, those with identically zero
product, can carry at most one variable each.

There are only four possible decompositions of measure 1 into
1,1/2,1/4 pieces: 1; two halves; one half and two quarters; four
quarters. In the first case no active variable occurs. In the
second, the literals must be complementary on one variable.
In the third, each quarter cube must lie in the complementary
halfspace. The two remaining literals then partition that halfspace,
so they are complementary on the same variable from the other side.

In the last case write each quarter cube as a literal on an A-bit
times a literal on a B-bit. If there are two distinct A-bits used,
any two terms involving different A-bits must use opposite signs
of the very same B-bit, or they would intersect. This forces
exactly two groups of A-bits with opposite B-signs, each using its
A-bit in both signs to fill the assigned B-slice. Swap A and B to
get the stated orientation. If only one A-bit is used, each of its
two halfspaces must be covered by two complementary B-literals.
Thus the active terms use at most three distinct variables, with
equality precisely when the two B-bits are distinct.

In all four cases, if c is the number of active coordinates, their
terms involve at most c−1 distinct variables. There are exactly
p+q=n−1 variables in total and each inactive coordinate can
host at most one, so equality forces c−1 active variables and
one fresh, distinct variable at every inactive coordinate. This gives
the stated four types. Conversely their products partition the
assignment cube and give the claimed product and intersection size.

For sharpness let n=3, take A to be the three singletons, and B
the single whole set. Additional free coordinates can be assigned
independently to either family, zero in the other. The product is
exactly (3/4)2^{n−1}. Any extension of A having the cross property
with the original B must still take exactly one core element,
and any extension of B with the original A must still contain the
whole core. More precisely, the affine dimensions are p+q=n−1;
any maximizing extension has total affine dimension ≤n−1 and both
dimensions individually cannot fall. Therefore it must stay in the
original affine spans. The original A affine space in the core is
x_1+x_2+x_3=1, with only the same three binary vertices, while the
original B is fixed on the core. There is no maximizing extension.

## 3. Number of labeled ordered maximizers

For a fixed core set, the four types have respectively 1,2,6,6
realizations as ordered pairs. At size 2 choose the side carrying
the bit. At size 3 choose that side and which coordinate has the
half-cube term. At size 4 choose that side and the unordered
partition of the four coordinates into two pairs. The choices of bit
sign conventions do not change the families. Type and core can be
recovered from the pair as the coordinates present in some member of
both sides, together with the restrictions to those coordinates.
Assign each noncore coordinate independently to a side. Thus the
number is

```math
n2^{n-1}+2\binom n2 2^{n-2}+6\binom n3 2^{n-3}+6\binom n4 2^{n-4},
```

omitting terms whose core is too large.

## Prior work and what is new

The bound $`|\mathcal A||\mathcal B|\le2^{n-1}`$ is due to Frankl and
Rödl and is equation (1) of
[Alon–Lubetzky](https://arxiv.org/abs/math/0608173). The four types
in the table are exactly the extremal family (5) of Alon–Lubetzky's
Theorem 1.1 at $`\ell=1`$ (parameters $`\kappa\in\{1,2\}`$,
$`0\le\tau\le\kappa`$); they prove that every maximizer has this form
only for $`\ell\ge\ell_0`$ with $`\ell_0`$ unspecified, and ask whether it
holds for all $`\ell`$ (Section 7). The 3/4 gap for binary points of an
affine slice is Melo–Winter, J. Combin. Theory Ser. A 164 (2019),
Theorem 3.1 ([arXiv:1712.01763](https://arxiv.org/abs/1712.01763)).
What this file adds: a proof of the Alon–Lubetzky classification at
$`\ell=1`$, the sharp 3/4 containment statement, and the count of
labelled ordered maximizers. A note on the same MathOverflow question
(Z. He, Zenodo 10.5281/zenodo.25029734, created 10 December 2026,
02:24 UTC) describes all inclusion-maximal pairs by rectangle
partitions and exact-cover systems and proves the product bound; it
does not classify the product maximizers or treat stability.

**Computation.** The proof uses no computation (SANITY-ONLY). The
bundled `checks/cross_one_extremizers.py` (Python 3 standard library,
under 0.1 s, exit 0) enumerates every family on $`n\le4`$ points, checks
that the maximizers are exactly the listed pairs (1, 6, 30, 134 of
them) and that every pair above 3/4 lies in one of them.
