> **ID:** `Wave 36.1` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2024
> **Target / Source:** [MathOverflow 468145](https://mathoverflow.net/q/468145)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/manin_components.py`](checks/manin_components.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Scoped to MO 468145 Question 2 (all-n geometry) only; prior Lean proof in open-math-agents covers a dimension-3 rank-stratum support.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The Manin matrix variety is neither irreducible, normal, nor Cohen–Macaulay

**Exact source and scope.** This answers all of Question 2 in
[Chervov, MathOverflow 468145 (2024)](https://mathoverflow.net/questions/468145/number-of-f-p-matrices-ac-ca-bd-db-ad-da-cb-bc-is-polynomial-in-p).
The all-size polynomial point-count Question 1 and generating-function
Question 1b remain open here. The question cites the earlier
[Chervov–Falqui–Rubtsov paper](https://arxiv.org/abs/0901.0235)
for origins and the Manin relations.

**Theorem.** Over an algebraically closed field of any characteristic,
for every n≥2 the affine variety of n-by-n quadruples satisfying
`[a,c]=[b,d]=[a,d]+[b,c]=0` has distinct components of dimensions
`2n^2+3` and `n^2+3n`, both through the origin. Consequently it is
reducible, nonnormal and not Cohen–Macaulay, for both the reduced variety
and the scheme defined by the displayed equations. For n=1 it is affine
four-space.

### A component over the generic first pencil

Let W=M_n(K)/KI and let Z be the inverse image of the rank-at-most-one
locus for the two columns (`ā,b̄`) and (`c̄,d̄`) in W⊕W.
It is closed and irreducible and has dimension
`4 + 2(n^2-1)+1 = 2n^2+3`: nonzero first column plus a scalar
multiple parametrizes a dense open part of the rank-one cone.
It lies in the variety: dependent columns give commuting pencils
up to scalar matrices, including when one column is zero.

For fixed (a,b), the equations in (c,d) are homogeneous linear,
with the three evident solutions (I,0), (0,I), (a,b).
For a diagonal with pairwise distinct entries and b a cyclic permutation
matrix, these are a basis. Indeed c is diagonal, and d commutes with b,
so d is circulant. The support of [b,c] is on the cyclic shift,
so [a,d]+[b,c]=0 with distinct diagonal entries forces all the
off-diagonal circulant coefficients of d other than the first shift
to vanish. Write d=βI+γb; the remaining relation becomes
`[b,c−γa]=0`. A diagonal matrix commuting with b is scalar, so
c=αI+γa. This proof includes n=2 and does not divide by n.

A rank minor of the linear system therefore gives a nonempty open
neighborhood U of (a,b) in the affine space of pairs where the kernel
has dimension at most three. Shrink U so the three given solutions
are independent; there the fibers consist exactly of those solutions.
Thus the inverse image of U in the solution variety lies in Z and is
nonempty. Any irreducible component containing Z must have its
nonempty open inverse image of U contained in Z, forcing that component
to equal Z. No claim is made that Z is a component of maximum dimension.

### The simultaneously diagonalizable component

Let D be the closure of simultaneously diagonalizable quadruples.
It is irreducible as the closure of the image of
GL_n(K) times the space of four diagonal matrices. On the nonempty
open part with a having distinct eigenvalues, the only ambiguity in the
parametrization is simultaneous permutation of eigenvectors and their
n independent scalings. Thus dim D = n^2+4n−n = n^2+3n.

At P=(H,0,0,H) for H diagonal with pairwise distinct entries,
linearization yields `[H,δc]=0`, `[δb,H]=0`, and
`[H,δd−δa]=0`. It imposes three independent equations in the four
entries at every off-diagonal position, and none on diagonal entries.
The Zariski tangent dimension of the equation scheme at P is exactly
4n+n(n−1)=n^2+3n. Since the local dimension is at least dim D,
no larger irreducible component can contain D; in fact P is smooth
on this component and on the whole equation scheme. The two
components are distinct (P is not in Z for n≥2), with unequal dimensions.

Both Z and D contain 0 (they are closed cones). The local ring at 0
has at least two minimal primes, so is not a domain and thus is not
normal. The minimal-prime quotients there have unequal dimensions
(the dimension at a closed point of either affine irreducible component
equals its dimension). A Cohen–Macaulay local ring is equidimensional.
Thus the local ring is not Cohen–Macaulay. The same minimal components
obstruct the possibly nonreduced scheme. Over finite fields the
geometric statements follow by passing to the algebraic closure.

### Independent size-two point count

This confirms the author's n=2 polynomial, not a resolution of
Question 1 in general. For n=2, the commutator induces an isomorphism
`Λ²(M_2/KI) → sl_2(K)` in every characteristic: in the basis
(E_11,E_12,E_21) the three commutators are (E_12,−E_21,E_11−E_22),
linearly independent even in characteristic two. The equations
become (`ā+tb̄`)∧(`c̄+td̄`)=0. Over F_q the quotient has dimension 3.
If ā,b̄ are independent, their pencil determines c̄,d̄ up to one
scalar, giving q choices. If they span a line, then c̄,d̄ must lie
in that line, giving q² choices. If both vanish, there are q⁶ choices.
After multiplying by q⁴ for scalar lifts, the count is
`q⁴[q(q³−1)(q³−q)+q²(q³−1)(q+1)+q⁶] = q⁷(q⁴+2q³−q−1)`.

### Prior work check

The exact MathOverflow thread reports numerical counts and no answer
to Question 2. [Left to Solve's formal target](https://lefttosolve.com/p/mo-468145)
is the distinct polynomial-count Question 1. The literature on
[commuting symmetric pencils](https://www.mathnet.ru/links/b4ecd8eaf079337d81026bd338113872/im1621_eng.pdf#page=1)
studies restricted symmetric pencils; it is not the unrestricted
matrix varieties and singularity conclusions proved here.
[Benner–Van Dooren](https://www.sciencedirect.com/science/article/pii/S002437952600090X)
use a notion of commutativity of regular pencils tied to equivalence
and deflating subspaces, not this affine-variety claim.
No matching assertion was located in targeted literature and public
agent-proof searches. The n=2 polynomial itself was proposed by Chervov;
the all-characteristic derivation is ancillary, not a second credit.

### The invertible size-two count, for all prime powers

The author's separate displayed polynomial for all four blocks invertible
also holds in every characteristic. Here is a verification independent
of extrapolating the small prime data. Let t=q−1 and let ν(v) be the number
of invertible scalar lifts of a class v in the three-dimensional
quotient. For v=0 this is t. For each nonzero line ℓ, write ν_ℓ for
its common value on nonzero classes. The counts by type are
`(q(q+1)/2,q−2)`, `(q+1,q−1)`, and `(q(q−1)/2,q)` for the
(split distinct, Jordan, irreducible) types respectively. For split
lines choose the unordered pair of distinct eigenspaces in P¹;
for Jordan lines choose the unique repeated eigenline (the image
and kernel of the nilpotent part); irreducible lines comprise the
remainder out of q²+q+1. These arguments also apply in characteristic two.

The two-quotient-column rank-one locus Z counts with weight ν of each
entry. Put (M_j=t^j+t Σ_ℓ ν_ℓ^j). A line in V⊕V has t nonzero
representatives; a vector (u,v) has weight ν(u)ν(v). Distinguish two
nonzero columns on the same line, precisely one nonzero column, and
two zero columns. The total weighted count on Z is
`t(M_2²−t⁴) + 2t²(M_1²−t²)+t⁴`.

The only other solutions, by the wedge argument, are those whose four
quotient classes lie in a common line ℓ and whose two columns are
independent in ℓ⊕ℓ. Invertible 2-by-2 coefficient matrices with two,
three or four nonzero entries number (2t^2,4t^3,t^4-t^3)
respectively: with four nonzeros, three coefficients determine the
unique excluded fourth. Accounting for scalar lifts gives the correction
`Σ_ℓ [2t⁴ν_ℓ² + 4t⁴ν_ℓ³ + (t⁴−t³)ν_ℓ⁴]`.
Substituting the three counts and expanding yields exactly
`q(q+1)(q−1)^4(q^5+q^4−3q^3+4q^2−6q+4)`.
This is a proof of the displayed size-two formula, not an all-size point
count and not a separate credited slot.
