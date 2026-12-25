# Second referee report on `balldiagonal/PROOF.md`

*AI-generated review; not a substitute for peer review.* Sections 0–8 were written before the first referee's report was opened. Section 9 was added afterwards.

## 0. Verdict

| Claim | Verdict |
|---|---|
| Two-point inequality (Theorem 2) | **Correct** |
| Monotonicity of p_t(x,x)/φ(x)² (Theorem 1, nondecreasing) | **Correct** |
| Strictness, for every fixed t > 0 | **Correct**; a shorter independent argument is given in section 4 |

I found no gap. The comments in section 6 are about presentation only; none of them is a needed repair. The statement proved is Conjecture 5.7 as printed, with the value at |x₂| = 1 read as the limit
(it must be, since p and φ₁ both vanish there).

## 1. The analytic inputs, derived before reading the text

**(a) Drift.** From J_{ν+1}(z)/J_ν(z) = Σ 2z/(j_{ν,k}² − z²) one gets −∇log φ = G(|x|²)x with G(q) = 2Σ 1/(κ_k − q), κ_1 = 1. So (1−q)G(q) = 2 + 2Σ_{k≥2}(1−q)/(κ_k−q), and each
term has derivative −(κ_k−1)/(κ_k−q)² < 0. The claim is true, including ν = −1/2 (d = 1). This agrees with Lemma 1.

**(b) Mirror.** I took h = n·z − m with m = n·(X+X′)/2, found the same equations, and asked which condition on G makes h′ ≥ 0 at h = 0. With the bound z_⊥·μ ≤ (|z_⊥|²+|μ|²)/2 the condition
came out as exactly (1−q₀)G(q₀) ≥ (1−q₁)G(q₁). So Lemma 2 is not a coincidence of signs. `identities.py` verifies symbolically, with G₀, G₁ free, the exact identity

  dσ/ds = a (G₀p₀ − G₁p₁)/(p₀ − p₁) + ((G₁−G₀)/ℓ)·[ ½(1−a²−|z_⊥|²) + ½|z_⊥−μ|² + ℓ²/8 ],

in which every bracketed term is ≥ 0 when a, σ ≥ 0 and |z| < 1 (|z_⊥|² = |z|² − (a+σ)² ≤ 1 − a²). For a > 0 this is the lemma. For a = 0, q₀ = q₁ and dσ/ds = 0.

## 2. The stochastic part

* **Existence, uniqueness, non-attainment.** b is smooth in the open ball, so there is a unique strong solution up to the exit time ζ. L(1/φ) = −Δφ/(2φ²) = λ/(2φ) (recomputed), so e^{−λs/2}/φ(X_s) is a
  nonnegative local martingale on [0,ζ) and has a finite limit at ζ. On {ζ < ∞} it is infinite along the exit times from an exhaustion by compact sets. Hence ζ = ∞. Correct.
* **Definition of the coupling.** The pair solves an SDE with smooth coefficients on the open manifold {X ≠ X′} ⊂ B×B up to its lifetime T. Put W′ = ∫(R1_{s<T}+I1_{s≥T})dB, a Brownian motion. The
  global solutions driven by B and by W′ exist, and by pathwise uniqueness they coincide with X and X′ on [0,T). So both have limits in the *open* ball at T < ∞, and the lifetime can only end by
  ℓ → 0. The boundary singularity of the drift never enters: it is only met by one copy at a time, and each copy is an honest h-transform.
* **Strong Markov.** Not used, and not needed. The argument is pathwise, and after T the copies are equal by definition. (The pair is strong Markov up to T, because its SDE is well posed.)
* **The normal n.** V = X′−X: dV = −2n(n·dB) + (b′−b)ds, d⟨V⟩ = 4nnᵀds. D(V/|V|) = (I−nnᵀ)/|V| kills n; the Itô correction is 2·D²(V/|V|)[n,n] = 0, because V/|V| is constant along rays (checked
  symbolically). So dn = (I−nnᵀ)(b′−b)/ℓ ds. For the offset m = n·M: dm = M·dn + n·dM + d⟨n,M⟩; the bracket is 0 since n has finite variation, and n·(I−nnᵀ)dB = 0. So the mirror has no martingale part.
* **d = 1.** R = −1, n = ±1 is constant until T, the mirror is the point M with dM = ½(b+b′)ds. (3)–(5) hold with μ = z_⊥ = 0, and dσ/ds = ½(G₀+G₁)a + ¼(G₁−G₀)ℓ ≥ 0.
* **Sign of a.** da/ds = −a h with h continuous on [0,T); so a keeps its sign for the whole time. Checked symbolically.
* **No comparison gap.** Lemma 2 gives dσ/ds ≥ 0 only where σ ≥ 0. The text starts with σ(0) > 0, so σ is nondecreasing up to its first zero, which therefore does not exist. No Lipschitz comparison is
  required. The null set does not depend on z, since σ is affine in z with coefficients built from n and M.
* **From sides to densities.** Let A be a small ball round z on the side of x′. Events: E₁ = {t < T}, E₂ = {T ≤ t}. On E₁, all of A is strictly on the X′_t side, and X_t is strictly on the other side,
  so {X_t ∈ A} ∩ E₁ = ∅. On E₂, X_t = X′_t. Hence P(X_t∈A) = P(X_t∈A, E₂) = P(X′_t∈A, E₂) ≤ P(X′_t∈A). No reflection principle is needed. This is right.

## 3. Reference measure, symmetry, diagonal

q_t(x,y) = e^{λt/2}p_{t/2}(x,y)/(φ(x)φ(y)) is symmetric; ∫q_t(x,y)φ(y)²dy = 1; e^{λt/2}φ^{-1}e^{tΔ/2}(φ·) has generator ½Δ + ∇log φ·∇. So q_t is the transition density with respect to m = φ²dx, and both
sides of Theorem 2 are densities at the *same* point z with respect to the same m, so the reference measure cancels. q_{2t}(x,x) = e^{λt}p_t(x,x)/φ(x)². The normalisation of φ is irrelevant.

Diagonal: with x_± = (r±ε)e and z = re one has |z−x_+| = |z−x_−| = ε (equality case) and |x_−| < |x_+|. The equality case is obtained by moving z to z+δ(x′−x), for which |z−x′|²−|z−x|² = −2δ|x′−x|² < 0, and by
continuity of q. q is smooth in the open ball, so ∂₁q(re,re) = lim [q(x_+,z)−q(x_−,z)]/(2ε) ≥ 0, and symmetry gives d/dr q(re,re) = 2∂₁q(re,re). Correct.

## 4. Strictness

The argument is for one fixed t, so it does exclude a flat interval for a particular t. A nondecreasing function that is not strictly increasing is constant on an interval; both sides of
p_t(re,re) = c₁φ(r)² continue holomorphically to ℂ∖{0}; hence equality holds on (0,∞). I rechecked: the bound on N_{l,k}; |J_μ(z)| ≤ |z/2|^μ e^{|Im z|}/Γ(μ+1) for μ ≥ −½; single-valuedness (r^{−2ν}J_{μ_l}² is
r^{2l} times an even entire function); convergence (e^{−J²t} against J^{2μ}, μ ≤ 1+J); the Sonin-type bound in (c), including A(y₁) ≥ ¾ and A′ ≥ 0 for μ ≥ ½, and the exceptional orders −½ and 0; the mean in (d),
including the frequencies 0 and 2j being different from 2j_{ν+1,1}, and J_{l,k} = j_{ν+1,1} only for (1,1). All correct.

**A shorter independent argument** (it replaces (c) and (d)). Suppose F = c₁φ² on (0,∞).

*d ≥ 2.* At r_* = j_{ν,2}/j_{ν,1} > 1 the right side is 0, and F(r_*) is a sum of terms ≥ 0 with positive coefficients. So J_{μ_l}(j_{μ_l,k}r_*) = 0 for *all* l, k. Take l = 1, μ = ν+1 ≥ 1, and let r_*j_{μ,k} = j_{μ,m(k)}.
McMahon: j_{μ,k} = β_k − (4μ²−1)/(8β_k) + O(k^{−3}), β_k = (k+μ/2−¼)π. The gaps j_{μ,k+1}−j_{μ,k} → π, so m(k+1)−m(k) → r_*; these are integers, so r_* = N is an integer and m(k) = Nk+const for large k.
Then Nβ_k − β_{m(k)} is constant and tends to 0, so it is 0. The next order gives N/β_k = 1/β_{m(k)} = 1/(Nβ_k) up to O(k^{−3}), since 4μ² ≠ 1. So N = 1, contradicting r_* > 1.

*d = 1.* p_t(x,x) = ½Σ_k e^{−k²π²t/4}(1 − cos kπ(x+1)) contains the harmonic cos 2πx with coefficient −½e^{−π²t} ≠ 0, whereas cos²(πx/2) = ½(1+cos πx) does not; two entire functions equal on an interval are equal.

## 5. Numerical test without Bessel functions (`numerics.py`; output in `expected_output.txt`)

Floating point, exploration only.
* **d = 1, method of images, 60 digits**, t from 10⁻⁴ to 3, 200 equally spaced points plus points at distance 10⁻³ … 10⁻⁸ from the end: every increment is positive. 
* **d = 3, 5, 11, finite-difference radial operators, one per angular degree** (up to about 210 degrees), two meshes with Richardson extrapolation, t = 0.001, 0.01, 0.05, 0.3, range about 0.04 < r < 1: every increment is
  positive, on the extrapolated and on the fine-mesh values. The radial reduction to an interval alone would only give the spherical average of the kernel, not the diagonal, so all angular degrees are included.
* **Small t.** The half-space approximation (4πt)^{−d/2}(1−e^{−δ²/t}) divided by φ² agrees with the computed ratio to about 10⁻³ or better well inside the ball (2·10⁻³ for d = 11). Near the sphere the true ratio is
  smaller, by curvature: at δ = 0.02, t = 0.01 the factor is 0.86 (d = 3), 0.74 (d = 5), 0.45 (d = 11). So the flat model is not a proof of monotonicity near the sphere, but the actual ratio still
  increases there. In the flat model itself (1−e^{−δ²/t})/δ² is decreasing in δ, consistent with the claim.
* **Two-point inequality**, d = 1 (images) and d = 3 (finite differences with Legendre sums, about 6,800 triples, t = 0.005, 0.05, 0.3): holds; the only negative differences are of size 10⁻¹⁴ relative to the maximum, i.e. rounding.

## 6. Presentation comments (optional)

1. Section 2, coupling: say explicitly that X′ is identified, on [0,T), with the global solution driven by W′ (extended after T by B); that is why "by the previous paragraph" applies to X′.
2. Section 2, diffusion: say that 1/φ(X) is unbounded along the exit times from compact sets.
3. "Strictly nearer" in the Corollary is proved; strict inequality in Theorem 2 is not claimed, and should not be quoted.
4. The strictness argument can be shortened as in section 4.

## 7. The source

Read in arXiv:0707.4299, pp. 15–17. Conjecture 5.7 is quoted accurately. In the source the Dirichlet results are that the unnormalised diagonal is *decreasing* in |x| (section 5, for the ball, the interval and symmetric
convex planar domains); it states no partial result towards 5.7, only the motivation from Bañuelos–Méndez-Hernández. The same question is item 4 of the "Problems on gaps and related questions" in Bañuelos's AIM slides, which
note that up to the factor e^{λ₁t} it is the diagonal of the kernel of Brownian motion conditioned to stay in the ball, and present it as open.

## 8. Literature

Searched on 25 December 2026: web search (general; restricted to hexagonmath.org and zenodo.org), OpenAlex (abstract searches, and works citing the source), Crossref, Zenodo, zbMATH Open, the arXiv query interface, the AIM slides.
The three recorded citing works are Pascu–Gageonea (Neumann heat kernel in the ball), a 2013 paper on the reflected Bessel density on the diagonal, and a paper on obstacles and Dirichlet heat content. Pascu's mirror-coupling papers
and the Saint-Flour notes on Brownian motion (2014) concern the Neumann problem. **I found no earlier proof and no counterexample.** This was judged from titles, abstracts and search extracts, not from full texts.

Not reached: Semantic Scholar (rate limited), several Crossref and OpenAlex queries (rate limited; some repeated successfully), the Springer page of the 2014 chapter "Neumann Heat Kernel Monotonicity" (503), MathSciNet, Google Scholar.
zbMATH and arXiv queries returned few results, so their silence is weak evidence.

## 9. Comparison with the first referee (opened after sections 0–8 were written)

Same verdict on all three claims. We checked the same algebra; our tests are different (adversarial minimisation, coupled paths and spectral series there; exact symbolic identities, method of images to t = 10⁻⁴ and
finite differences in d = 3, 5, 11 here).

* **They saw something I passed over.** The draft calls the limit at |x| = 1 finite without a reason, and I repeated this. Their one-line reason (p_t is smooth on the closed ball squared and vanishes when either variable is on
  the sphere; ∂φ/∂n ≠ 0 there) is right and should be added, since the conjecture includes |x₂| = 1. It does not affect Theorems 1 and 2, which concern the open ball. With this in mind my
  statement in section 0 that there is no needed repair holds for the theorems, and the conjecture as printed needs that sentence.
* **Strictness.** They note that a zero-counting argument in place of (d) fails for d = 1, because there all terms vanish at the odd integers. I agree. My argument in section 4 uses zeros only for d ≥ 2 and a Fourier coefficient for d = 1.
* **"Three explicit slacks".** They say the count in Remark 2 is incomplete. The identity in section 1 shows the complete list: (1−a²−|z_⊥|²)/2, which contains both |z| < 1 and z·n = a+σ ≥ a, then |z_⊥−μ|²/2 and ℓ²/8; the main term needs Lemma 1.
* **Literature.** They reached the Semantic Scholar citation lists, which I did not. Neither of us read Burdzy's 2014 chapter or the 2013 Bessel paper in full.

## 10. Not checked

Remark 1 for a general φ (I only checked the mirror computation, not the facts about q it presupposes); the claims about the earlier repository note; the author's `check.py` was read but not run; full texts of the citing papers;
standard facts were taken as known (Bessel product and Mittag-Leffler expansion, interlacing, McMahon expansion, smoothness of the Dirichlet kernel up to the sphere, pathwise uniqueness and lifetime for SDEs with smooth coefficients).
No formal verification.

## Files

`identities.py` (exact, sympy), `numerics.py` (floating point, numpy/scipy/mpmath; a few minutes), `expected_output.txt` (output of both, in that order).
