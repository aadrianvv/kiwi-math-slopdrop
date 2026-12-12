> **ID:** `Wave 50.3` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [arXiv:2609.18429](https://arxiv.org/abs/2609.18429)
> **Verification Status:** 🟢 Lean 4 + exact external replay. The external coefficient checker verifies the exact premises; Lean proves contraction and the eight-square identity. Rank seven is not claimed. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Original preprint (Xu–Yan, arXiv:2609.18429, Thm 5.3) gives <= 9; retained contribution is the exact SOS rank at most 8 certificate (exact equality 8 is unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-50-3.md)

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

Replay from this entry directory: python checks/check-sos-T-rank-eight.py. Run without Python's -O flag. No SciPy, optimizer, floating-point, or external data is used. The certificate was found numerically; the discovery scripts (named `probe-rank-eight.py` and `contract-rank-eight.py` in the original draft) are not bundled in this repository and are not part of the proof. A failed numerical rank-seven fit is not a rank lower bound.

## Prior work and what is new

Y. Xu and X. Yan, *Exact values, extremal classifications, and
sum-of-squares reductions for second-order Zarankiewicz numbers*,
[arXiv:2609.18429](https://arxiv.org/abs/2609.18429) (v1, 16 Sep 2026),
§5.3–5.6: $`T`$ is defined in (40)–(41), Theorem 5.3 gives a nine-square
representation, Proposition 5.4 shows that the ten displayed forms admit
no Gram rank reduction within their own span, and Problem 5.8 asks
whether $`\mathrm{SOS}(T)=9`$. Their value $`z_2(5,5)=17`$ is not changed by
this local compression. The verification method (an exact
Newton–Kantorovich/Krawczyk-type contraction certificate around a
numerically found point, with Banach's fixed-point theorem) is standard
interval-analysis practice.

**What is new here** (no earlier match located; not a priority
certification): an explicit exactly certified real eight-square
representation of $`T`$, answering Problem 5.8 in the negative. The later
second-order Zarankiewicz papers checked (arXiv:2609.20071, 2610.04448,
2610.22875, 2611.13858) do not revisit $`T`$ or Problem 5.8.

## Reproducibility

The proof depends on the exact certificate check (**THEOREM-CRITICAL**).
From this entry directory (Python 3, standard library only, about 0.1 s):

```
python3 checks/check-sos-T-rank-eight.py
```

prints `Certified a unique zero of the 100 coefficient equations in the
stated box.` and `beta < 1e-10; eta < 1e-10; contraction constant < 0.001;
radius = 1e-7.` The premises of the Lean theorem
`KiwiLean.Wave50_3.eight_real_squares_of_certificate` (which uses a
right-preconditioned parametrization of the same certificate) are
replayed from the repository root by

```
python3 formalization/replay/wave50_3.py results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/checks/rank-eight-certificate.json
```

(about 1 s; prints `Checked 100 polynomial rows. …`; it needs the path
argument).
