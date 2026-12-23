# Referee report on `aldazrender/PROOF.md`

*AI-generated review draft. It has not been peer reviewed.*

Object: `research/opus-research/aldazrender/PROOF.md` (md5 `a7bd85a8a1eb24037e1d96a13d7f7257`).
Claim: for d ≥ 2 and every nonhyperbolic quadratic q, every entire f is f = qg + h with g, h entire and Δh = 0.

## Verdict

| case | verdict |
|---|---|
| A, l = 0 (parabola, elliptic paraboloids) | **correct** |
| A, l ≥ 1 (paraboloid × flat directions) | **correct** |
| B (ellipsoids, ellipsoidal cylinders, slabs) | **correct** |
| C (affine subspaces), D (empty real zero set) | **correct** |

I looked for an error in every estimate and found no gap that affects the theorem. The remarks below are about exposition only. This is a hand check by one reader, supported by numerical tests. It is not a formal verification.

## 1. Statement level

- **Source.** Opened arXiv:2404.16735v2. Definition 1, Theorem 2 (order < 1−β/2), Theorem 3 (constant π²/(4(m+2d+1)²)) and the sentence "The question whether a version of Theorem 2 holds without any assumptions on the order of f, is both open and interesting" are quoted correctly.
- **Reading.** Theorem 2 asks for a harmonic entire function equal to f on {q = 0}. The source proves it through f = q·s + r, Δr = 0 (its Theorem 8). The claimed statement is therefore the natural, stronger form. In case D the trace statement is empty over ℝ, and in case C it concerns a lower-dimensional subspace. The proof still gives the full decomposition in both, so nothing is evaded.
- **Normal forms.** Only rotations in the null space of the quadratic part and translations are used. "Scaling" in §1 only divides q by a constant: A_i = β/(2a_i²). The Laplacian is not distorted, and general A_i are kept throughout. A repeated smallest axis (m_* ≥ 2) and a simple one (m_* = 1) are both treated.
- **Traces to f = qg + h.** In A the complex quadric is a polynomial graph. In B with m ≥ 2 it is {Σω² = 1} × ℂ^{d−m}, connected (including m = 2), with maximal totally real real points. In B with m = 1 it is two hyperplanes. dq ≠ 0 on {q = 0} in A and B. The division is legitimate.

## 2. The decisive bound (geometric growth in the degree)

It is proved in Proposition 9: sup over |(x,z,t)| ≤ A of |G| is at most C_A^{n+2k+κ+1}. My recount, with K = n+2k+κ+p+1, Λ = C₁K², j = k+2e:

- moment: |m_e| ≤ 8^j K^{2k+2e+κ}. (There are 2^j words; each of the k+e lowering steps costs at most 4K²; the τ-derivatives cost exactly κ! ≤ K^κ.)
- ζ-circle: K^{−(κ−2e)}, times e^{KA} from e^{ζ v·t}.
- λ-contour: |T_j λ^{−j−1}| ≤ Λ^{−j−1}e^{Λ/K} for |λ| ≥ Λ. The arc has length O(Λ) with e^{Λ/K + C_A√Λ} = e^{O(K)}. On the rays, −|λ|/(2K) + C_A|λ|^{1/2} ≤ −|λ|/(4K) + C_A²K.
- the power of K is 2k+2e+κ − (κ−2e) − 2(k+2e) = 0, and 8^j C₁^{−j} ≤ 1.

So the bound is e^{O_A(K)}, with **no factorial left**. The degree n enters only through M ≥ n in (4.1), again as e^{C_A M}. dim H_n and the number of monomials are polynomial. The polarisation constant is at most e^κ. The contours and constants C₀, C₁ do not depend on A, so one series serves all balls. A locally uniform limit is harmonic on ℝ^d, and a harmonic function on all of ℝ^d extends to ℂ^d. In case B the count is κ!Λ^{−j} ≤ K^{κ−2j} ≤ K.

## 3. Item by item

| item | status | reasons |
|---|---|---|
| §0 | rederived | see 1 |
| Lemma 1 and fold remark | rederived | metric, density r²XW, rank-one inverse, image, the 2:1 fold and Z all recomputed |
| Lemma 2, (2.1)–(2.3) | rederived; own symbolic test | all three components and c_n recomputed by hand; `t1_lemma2.py`: p=2, n=−6..6, both directions; p=3, one direction, weights 0..2; p=1 |
| (2.5) | rederived | energy e' ≤ M(2+w²)e; c_n product ≤ (1+M)²4^{n/2+M+1} |
| Lemma 3 | rederived | in (c), λ_n−p ≥ n²/2 for n,p ≥ 2 is sharp enough (equality at n=p=2); constants uniform as r→0 |
| Prop. 4 | rederived; numerical test | \|E+λ𝒱\| ≥ ½(E+\|λ\|𝒱) for \|arg λ\| ≤ 2π/3; ζ-terms absorbed with C₀ depending only on the quadric, **not on S**. The remainder R only sees degrees ≥ N−1, where Lemma 3(c) gives (\|λ\|/N²+\|ζ\|/N)E. The source stays in degrees where Q = 1. Uniqueness is Lax–Milgram. For m_*=1 the ρ-odd part has the essential condition u(0)=0 and the ρ-even part the natural one u_r(0)=0; for m_*≥2 finite energy suffices |
| (3.4), (3.5) | rederived | one unit of S absorbs powers of k |
| Lemma 5 | rederived | the k-linear term is absorbed by σ' = −C_T. The coupling is ≤ CM because \|λ\|/(k+M) ≤ M and \|ζ\|(k+1)/(k+M) ≤ M. The loss C_T(T−r₀) does not depend on σ₀, which is what permits every S |
| Prop. 6 | rederived | partial sums give only edge terms; W^{1,2} off a set of codimension ≥ 2, with logarithmic cutoffs. H is well defined on the fold by h(−r,ρy)=h(r,y). H does not depend on S (uniqueness), so all A can be used |
| Lemma 7 | rederived | its growth hypothesis is needed only at the **trace** points, where the integrand is φ_n(\|y\|²;λ,ζ)Y e^{ζv·t}, entire in λ with growth e^{C\|λ\|^{1/2}} by (2.5) for fixed ζ, y. Off the wall H is defined only on the contour and Lemma 7 is not used. No uniformity in ζ is needed: the identity is pointwise in ζ and the ζ-circle is compact |
| Lemma 8 | rederived | dual functionals, separation, word count |
| Prop. 9 | rederived; numerical test | see 2; also \|c_n\| ≥ 1 on the contour with C₁ ≥ 8 |
| §6 | rederived | |
| §7 | rederived | metric gives density WV and 𝓜 at ζ=0. The ellipse solution was checked by hand: trace cos 2θ gives (2(x₁²−x₂²)+δ)/(2+δ). \|b\| estimate uses only s ≥ n |
| §8 | rederived | D: Q(−ix) = −Q(x). C: injectivity, orthogonality h_N ⊥ g_{N−2}, polynomial loss from Theorem 3 of the source (quoted, not reproved here) |

## 4. Tests

- **Author's scripts.** `verify_exact.py` rerun: `ALL EXACT CHECKS PASSED`. It tests algebra only (Lemma 1, Lemma 2, Φ/Θ, Lemma 8, elliptic coordinates) and none of the estimates. `verify_numeric.py`: see the end of this section.
- **Exact polynomial solutions** (`t2_poly.py`, linear algebra). Example, q = x²−y in ℝ³, f = xt²: h = xt² − x³/3 + xy/3. Also q = x₁²+2x₂²−y in ℝ⁴.
- **Contour solution against polynomial solution, parabola × line** (`t3_parabola_line.py`, `t3b_compare.py`, my own quadrature). Six monomials: the trace is reproduced to about 20 digits, and the values do not change between C₁=2 and 3. **G is not the polynomial solution.** Example, data ξ² at (ξ,r)=(0.7,0.3): G = 0.0638249, polynomial 1.4. The difference vanishes on the wall. It equals the sum of residues at the Dirichlet resonances λ = −((m+½)π)², computed independently as −1.3361750916378 (`t4_growth_G.py`). So it is a nonzero entire harmonic function vanishing on the quadric. This agrees with the write-up, which claims no uniqueness, though it does not mention the point.
- **Planar parabola and slab.** For κ=0, p=1 the integrand is cosh(√λ r)cos(√λ ξ)/cosh√λ, which is exactly the strip solution under the squaring map. The polynomial solution is cos(rD)sec(D)ξ^{2k}.
- **Growth experiment.** Polynomial solutions grow **factorially**; the contour solutions stay geometric.

  | data | N | poly \|h\|^{1/N} | contour \|G\|^{1/N} |
  |---|---|---|---|
  | ξ^N | 8 / 16 / 24 / 48 | 2.77 / 4.66 / 6.55 / 12.2 | 1.19 / 1.11 / 1.05 / – |
  | t^N | 4 / 6 / 8 | 2.38 / 4.15 / 6.58 | 1.00 / 1.00 / 1.00 |
  | t^N, larger grid | 12 / 16 / 24 | 14.2 / 23.4 / 48.5 | – |

  At the origin the planar polynomial solution is, up to sign, the Euler number E_{2k}. So **the simple route (summing polynomial Fischer solutions) fails** for general entire data. This matches the order threshold 1/2 of the source, and the non-polynomial solutions carry the theorem.
- **p = 2** (`t5_p2_line.py`, collocation, floating point). A=(1,1.7), a paraboloid × line in ℝ⁴, data x₁t: trace reproduced to the 8 printed digits, finite-difference Laplacian 5·10⁻¹⁰, G different from the polynomial solution. With data t² the trace is again exact to 8 digits and the Laplacian residual is 8·10⁻⁸. G depends on the contour parameter K, as it must, since the residue sum does. The round case A=(1,1) reproduces the x₁t trace too.
- **Proposition 4 numerically** (`t6_transverse.py`). p=2, |ζ|²=|λ|/8, arg λ ∈ {0, ±2π/3}, four phases of ζ, M ≤ 24: log(weighted norm)/M stays bounded (S=2: 4.06 → 3.22 for the fold case, 1.91 → 1.99 for the round case).
- `verify_numeric.py` (author's) rerun: PDE residuals at most 3·10⁻⁸, wall traces to 10⁻¹² or better, the three double-contour traces as claimed.
- `t7_growth_flat.py` (t^N rows of the table) uses coarse quadrature: its trace errors are 10⁻⁶ (N=2) to 10⁻¹³, enough for growth rates only.

## 5. Remarks (no effect on correctness)

1. §1 says "scaling"; say that only q is divided by a constant.
2. Proposition 4 should state explicitly that C₀ does not depend on S.
3. Add that G differs from the polynomial solution and that polynomial solutions grow factorially. This explains why the construction is needed.
4. Lemma 7: state that it is applied only at wall points.
5. The literature section lists "hexagonmath.org search (four queries)". If this means the site's `/search` page, it conflicts with the brief. That is a process matter for the coordinator; I cannot tell from the text.

## 6. Priority

- Searched: arXiv API (author Render, newest item November 2026; "entire data" with Dirichlet), OpenAlex (titles and citing lists), Crossref, zbMATH Open (Render, 2023–2026), Zenodo, web, and a web search limited to hexagonmath.org (which returned no page of that site; its own search was not used). **No published solution found.** One Crossref query failed. An empty result is weak evidence.
- Gardiner–Render: the papers on cylindrical surfaces show that a harmonic function vanishing on a *circular* cylinder extends. Their 2018 survey (read) uses this to conclude that *all* solutions are entire when one is, and cites existence only for order < 1. Ellipsoidal cylinders are a conjecture there. So they do not give arbitrary entire data on cylinders. "Harmonic extension through cylindrical and conical surfaces" (Expo. Math.) was seen by abstract only; the publisher page refused access.
- Already known: ellipsoids, slabs, and the planar parabola through the slab. Case C for the trace alone is elementary, and D is a formal consequence of B.
- New if correct, relative to the published literature: ellipsoidal cylinders (circular ones included), elliptic paraboloids in dimension ≥ 3, and paraboloids with flat directions. Relative to two earlier unrefereed notes of this repository (ellipsoidal cylinders; paraboloids without flat directions), the new part is **A with l ≥ 1**, together with a self-contained uniform proof.

## 7. Not checked

- Theorem 3 of the source (used only for case C) was taken as published.
- The two earlier repository notes were not refereed; the proof does not use them.
- The numerical tests are floating point and cover only p ≤ 2 and l = 1.
- The full text of the Expo. Math. survey.

## 8. Files

Run with the swarm venv python: `t1_lemma2.py`, `t2_poly.py`, `t3_parabola_line.py` (exact, seconds), `t4_growth_G.py` (4 min), `t5_p2_line.py` (about 20 min on a loaded machine), `t6_transverse.py` (under 2 min), `t7_growth_flat.py` (under 9 min). `t3b_compare.py` compares G with the polynomial solution for six monomials (about 10 min).
