> **ID:** `Wave 50.3` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [arXiv:2609.18429](https://arxiv.org/abs/2609.18429)
> **Verification Status:** 🟢 Lean 4 + exact external replay. The external coefficient checker verifies the exact premises; Lean proves contraction and the eight-square identity. Rank seven is not claimed. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Original preprint gives <= 9; retained contribution is the exact SOS rank at most 8 certificate (exact equality 8 is unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

---

# Xu–Yan Problem 5.8 has a negative answer

**Theorem.** The polynomial T of Xu and Yan, [arXiv:2609.18429, equations (40)–(41)](https://arxiv.org/abs/2609.18429), is a sum of eight real bilinear squares. Thus its SOS rank is not nine. This settles the yes/no question in Problem 5.8. Whether seven squares suffice is not claimed here.

The prior paper gives nine squares and shows that a Gram perturbation inside the original ten displayed forms cannot decrease the length. The certificate below uses the full space of 16 bilinear monomials. The assertion is exact over the reals; floating point was only used to discover the certificate.

## Exact certificate

For 1<=i,j<=4 let u_ij=x_i y_j. The target polynomial is
sum_(i,j) u_ij² + 2 sum_(i<k) x_i x_k product_(j outside {i,k}) y_j.
This is formula (41), since each cross term uses all four distinct index labels.

Use an unknown 16×8 coefficient array, one column per squared bilinear form. Number its rows 0,...,15, in lexicographic order (i,j). In rows p=(1,9,5,2,13,6,10,4), consecutively impose zero entries strictly above the diagonal in the indicated 8×8 row submatrix. This leaves 100 coordinates. No claim is made that every representation has this zero pattern; it is enough to construct one representation with it. Let F:R^100→R^100 give the coefficient vector of the eight squares minus T. Index coefficients by the lexicographic pairs i<=k and j<=l. Each F component is an integer quadratic with its integer target coefficient subtracted.

The file checks/rank-eight-certificate.json supplies exact rational c and M, both encoded as integers divided by D=10^14. Set r=10^-7 and K={v:||v-c||∞≤r}. The accompanying verifier expands the eight squares using ordered pairs of cells, constructs the Jacobian symbolically at c, and performs only integer arithmetic and rational comparisons to verify:

- beta=||M F(c)||∞ < 10^-10;
- eta=||I-M F'(c)||∞ < 10^-10;
- L=eta+2r C ||M||∞ < 10^-3;
- beta+L r < r.

Here C is the largest number of ordered coefficient products contributing to any coefficient, after the fixed zeros are removed. Each product a*b contributes at most 2r to the row sum of F'(v)-F'(c) for v in K (also when a=b). Thus ||F'(v)-F'(c)||∞≤2r C, where the matrix norm is the induced infinity norm. The bound is valid on the entire box, not merely its centre.

The map Phi(v)=v-MF(v) then has derivative norm at most L on K. It maps K into itself by the bound beta+Lr<r and is a strict contraction. Banach's fixed-point theorem supplies v* in K with M F(v*)=0. As eta<1, M F'(c) is invertible by the geometric series for I-(I-MF'(c)), so M is invertible and F(v*)=0. That zero supplies the asserted decomposition. This also certifies that sufficiently small perturbations of T in the space of real biquadratic coefficient vectors admit eight squares, by the same contraction with the target vector perturbed.

Replay from this entry directory: python checks/check-sos-T-rank-eight.py. Run without Python's -O flag. No SciPy, optimizer, floating-point, or external data is used. Numerical discovery uses Screens/SOS/probe-rank-eight.py and contract-rank-eight.py; it is not part of the proof. A failed numerical rank-seven fit is not a rank lower bound.

## Priority and scope

Xu–Yan Theorem 5.3 (Sep 2026) gives rank at most nine; Problem 5.8 asks whether this upper bound is sharp. Their stronger parameter z_2(5,5)=17 is already established and is not changed by this local compression. Exact problem/polynomial searches and the LeftToSolve public PR query by arXiv identifier did not return a prior eight-square solution. Cross-wave archive search found no matching target. This is a privately verified proof draft, not a claim of independent peer review or guaranteed first discovery.
