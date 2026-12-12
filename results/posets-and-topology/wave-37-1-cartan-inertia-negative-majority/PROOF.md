> **ID:** `Wave 37.1` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2021
> **Target / Source:** [MathOverflow 397124](https://mathoverflow.net/q/397124)
> **Verification Status:** 🖥️ Computer-assisted in part; computation bundled ([`checks/inertia_replay.py`](checks/inertia_replay.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits open-math-agents Lean 39-element disproof of ordinary Q1; retained scope is bounded/product families and exact inertia.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-37-1.md)

---

# A connected (even bounded) poset with more negative Cartan eigenvalues

**Target.** [Mare, MathOverflow 397124 (2021), Question 1](https://mathoverflow.net/questions/397124/eigenvalues-of-symmetric-matrices-associated-to-posets)
asks whether the symmetric matrix U=C+Cᵀ of a finite connected
poset always has at least as many positive as negative eigenvalues,
where C is its zeta matrix. No. The fourth Cartesian power of the
point-line incidence poset of PG(2,3) has inertia
(187016 positive, 269960 negative, 0 zero). A bounded counterexample
follows by adjoining a minimum and maximum. The classification
of fixed points and of positive semidefinite cases is not claimed.

### Statement

*Source* (Mare, MO 397124, 2021, Question 1): for a finite connected poset $`P`$ with Cartan (zeta) matrix $`C`$, $`c_{ij}=1`$ iff $`i\le j`$, and $`U=C+C^{\mathsf T}`$, "is it true that the number of positive eigenvalues of $`U`$ … is larger than or equal than the number of negative eigenvalues?" The question reports that this holds for all posets with at most 7 elements and all bounded posets with at most 9. Equivalently (Stanley's comment there), $`U=A+2I`$ with $`A`$ the adjacency matrix of the comparability graph, so the question asks whether at most half of the nonzero eigenvalue signs of $`A+2I`$ are negative.

**Theorem.** Let $`Q`$ be the point–line incidence poset of $`PG(2,3)`$ (13 points below the 13 lines, $`p<\ell`$ iff $`p\in\ell`$) and $`P=Q^4`$ its fourth Cartesian power with the product order ($`26^4=456976`$ elements). Then $`P`$ is connected and $`U_P`$ has inertia $`(n_+,n_-,n_0)=(187016,\,269960,\,0)`$. Adjoining a global minimum and maximum to $`P`$, or to a disjoint union of $`m\ge1`$ copies of $`P`$, gives bounded (hence connected) posets with $`n_->n_+`$; for $`m`$ copies the excess is at least $`82944m-2`$. So Question 1 has a negative answer, also for bounded posets. Questions 2 and 3 are not addressed.

### The two spectral building blocks

In the two-level incidence poset, points precede the lines containing
them. The zeta matrix is C=[[I,B],[0,I]] for the 13-by-13 incidence
matrix B. There are four points per line and four lines through every
point, and distinct points lie on one common line. Consequently
BBᵀ=3I+J: its singular values are 4 once and √3 twelve times.

Orthogonal changes of basis on the point and line spaces (the left
and right singular-vector bases), followed by interleaving, reduce C
by real congruence to a direct sum of matrices D_s=[[1,s],[0,1]].
The zeta matrix of the Cartesian product order is the Kronecker
product of the zeta matrices, so for the fourth power we may apply the
same congruence in every factor and split into 16-dimensional tensor
blocks.

For s=√3, write D_s=S+K for its symmetric and skew-symmetric parts.
S is positive definite with determinant 1/4. Congruence by its inverse
square root gives I+K', with K' skew of off-diagonal magnitude
(s/2)/√det(S)=√3. Hence the normalized nonsymmetric matrix is
real normal, with complex eigenvalues 1±i√3=2 exp(±iπ/3).
For the four-good-factor block the symmetric sum has eigenvalues of
sign cos((4−2j)π/3) with multiplicity binom(4,j) for 0≤j≤4.
Thus this block contributes (6,10,0) to inertia.

For s=4, invertible D=D_4 has D^{-1}Dᵀ with determinant 1 and trace
2−s²=−14, hence two distinct real eigenvalues neither equal to 1.
For either real eigenvector v with eigenvalue λ, Dᵀv=λDv implies
vᵀDv=λvᵀDv=0. In that eigenbasis D is therefore congruent to
a matrix of the form [[0,a],[b,0]]. Place any such bad factor first
in a tensor block, with remaining tensor product E. The symmetric
sum in this basis is
[[0,aE+bEᵀ],[(aE+bEᵀ)ᵀ,0]]; its nonzero eigenvalues are the
positive and negative singular values of aE+bEᵀ in matched pairs.
Thus every block with any bad factor has equal positive and negative
indices. No finite computation is necessary to separate those counts.

There are 12⁴ all-good blocks, giving a deficit of 4·12⁴ for the
positive index. The poset is connected: the incidence graph is
connected, and a single-coordinate move in the Cartesian product
gives a comparability edge with all other coordinates fixed.
The included rational replay also gives the individual exact
counts above. For this replay D_s is scaled by diagonal congruence
diag(s,1), giving integer matrix [[s²,s²],[0,1]]; exactly five
types of 16-by-16 symmetric blocks suffice.

> **Verification campaign note.** The replay referred to above was not bundled with the entry. A replay implementing exactly this five-block computation was added as [`checks/inertia_replay.py`](checks/inertia_replay.py) (see Reproducibility). It is needed only for the exact counts, in particular $`n_0=0`$ (nonsingularity of the blocks with a factor $`D_4`$); the negative majority $`n_--n_+=4\cdot 12^4`$ follows from the argument above without computation.

The comparability matrix of the same poset is a principal submatrix
of the matrix after adjoining a global minimum and maximum. By
interlacing the positive index can increase by at most two and the
negative index cannot decrease, so negative majority persists.
For an infinite family, take arbitrarily many disjoint copies before
adding a global minimum and maximum; before the two bordering rows
and columns the imbalance is additive. One slot for the full refutation.

### Prior work and what is new

**Credited.** A negative answer to Question 1 for connected posets was recorded first at Left to Solve (page `mo-397124`, "Refutation accepted · statement being verified", 2026-12-06, PR 91025 of `lefttosolve2/open-math-agents`), described in this repository's catalog as a 39-element formalized counterexample; the counterexample itself is not shown on the public page and could not be inspected. Stanley's comment on the question (comparability-graph reformulation; positive answer when there is no 3-element chain, by bipartiteness). The identity $`\det(C+C^{\mathsf T})=\chi_{\mathrm{comp}}(-2)`$ and related determinants are in Ballantine–Frechette–Little, *Determinants associated to zeta matrices of posets*, arXiv:math/0403401. Standard tools: Sylvester's law of inertia, Kronecker products, Cauchy interlacing; the parameters of $`PG(2,3)`$.

**What is new here.** A structured counterexample (tensor power of a height-two incidence poset) with an exact inertia computation by a two-type block congruence, bounded counterexamples, and an infinite family with unbounded excess. The sentence below about the public listing predates the Left to Solve refutation and is superseded by this paragraph.

**Original notes.**

Stanley's comment in the original thread identifies the shifted
comparability spectrum and the positive answer for height-two
posets. The counterexample tensorizes a height-two incidence poset
rather than contradicting that restriction. The public listing and
exact identifier/title and proof searches have not yielded a
matching successful refutation; a rejected attempt is not evidence
of a prior theorem. Cross-wave exact target scan found no match.
The draft does not claim that its example is least possible.

## Reproducibility

The negative majority needs no computation; the exact inertia (and $`n_0=0`$) uses the added replay (**MIXED**: theorem-critical for the exact counts only).

```
python3 checks/inertia_replay.py
```

Dependencies: Python 3, `sympy`, `numpy`. Runtime about 3 s. It builds $`PG(2,3)`$, checks $`BB^{\mathsf T}=3I+J`$, computes exactly (characteristic polynomial and Descartes' rule, exact for real-rooted polynomials) the inertia of the five integer $`16\times16`$ block types, and cross-checks the block method against a direct eigenvalue computation for the second power ($`676\times676`$). Expected output:

```
m=0 bad factors: block inertia (6, 10, 0), multiplicity 20736
m=1 bad factors: block inertia (8, 8, 0), multiplicity 6912
m=2 bad factors: block inertia (8, 8, 0), multiplicity 864
m=3 bad factors: block inertia (8, 8, 0), multiplicity 48
m=4 bad factors: block inertia (8, 8, 0), multiplicity 1
2nd power: direct (338, 338, 0), block method (338, 338, 0)
inertia (pos, neg, zero) = (187016, 269960, 0)
```
