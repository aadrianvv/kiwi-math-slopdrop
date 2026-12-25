# Referee report on `balldiagonal/PROOF.md`

*AI-generated review of an AI-generated draft. Neither has been peer reviewed by a person. The author's folder was not edited.*

## Verdict

| Claim | Verdict |
|---|---|
| Monotonicity (Theorem 1, nondecreasing part) | **Correct** |
| Strictness (Theorem 1, Section 4 (a)–(d)) | **Correct** |
| Two-point inequality (Theorem 2) | **Correct** |
| Conjecture 5.7 as posed, for all d ≥ 1, t > 0, including \|x₂\| = 1 | **Proved**, once the one-line fact in point 4 (the limit at the sphere exists) is added |

I rederived every step by hand, looking for an error, and found none that affects the theorems. The cosmetic points are listed at the end.
I found no earlier proof or counterexample, within the search limits stated below.

## 1. Lemma 2

Write X = (a−ℓ/2)n+μ, X′ = (a+ℓ/2)n+μ. Then b·n = −G₀(a−ℓ/2), b′·n = −G₁(a+ℓ/2), and the part of b′−b orthogonal to n is −(G₁−G₀)μ. This gives (4) and
(5) with the stated signs. The steps:

- z·n = M·n + σ = a+σ. With a, σ ≥ 0 this gives |z_⊥|² ≤ 1−(a+σ)² ≤ 1−a². Both sign hypotheses are really used here.
- z_⊥·μ − |μ|² ≤ ½(1−a²−|μ|²), and q₀+q₁ = 2a²+2|μ|²+ℓ²/2 turns the right side into ¼(p₀+p₁)+ℓ²/8.
- Inserted in (5), the ℓ-terms are ¼(G₁−G₀)ℓ − ⅛(G₁−G₀)ℓ = ⅛(G₁−G₀)ℓ ≥ 0, which may be dropped.
- q₁−q₀ = 2aℓ, so (G₁−G₀)(p₀+p₁)/(4ℓ) = (a/2)(G₁−G₀)(p₀+p₁)/(p₀−p₁).
- (G₀+G₁)(p₀−p₁) − (G₁−G₀)(p₀+p₁) = 2(G₀p₀ − G₁p₁). Lemma 1 gives G₀p₀−G₁p₁ ≥ c₀(p₀−p₁).

So σ′ ≥ c₀a. For a = 0 one has q₀ = q₁, so G₀ = G₁ and σ′ = 0. For d = 1, σ′ = ½(G₀+G₁)a+¼(G₁−G₀)ℓ ≥ G₀a, and G₀ ≥ G(0) > c₀.
**Correct.**

The formula for h in "Sign of a" is also right: a′ = −ah with h continuous on [0,T), so a = a(0)exp(−∫h) keeps its sign.

## 2. Coupling set-up

- *No copy reaches the sphere.* L(1/φ) = −Δφ/(2φ²) = λ/(2φ): the two |∇φ|² terms cancel. So e^{−λs/2}/φ(X_s) is a nonnegative local martingale on [0,ζ). It
  converges to a finite limit, while on {ζ<∞} the path leaves every compact set, which makes 1/φ unbounded. Hence ζ = ∞. Correct. This also disposes of the
  non-Lipschitz drift: on every compact subset of B the coefficients are smooth, and the path never leaves B.
- *Lifetime T of the pair.* R is orthogonal and progressively measurable, so X and X′ up to T are the unique strong solutions driven by global Brownian motions (B, and
  ∫(R1_{s<T}+1_{s≥T})dB). Each lives forever by the previous item, so both have limits inside B at T. Leaving every compact subset of {X≠X′} then forces ℓ→0. Correct and not circular.
- *The normal n has no martingale part.* V = X′−X has martingale part −2n(n·dB) and bracket 4nnᵀds. For F(V) = V/|V|, DF·n = 0 and D²F(n,n) = 0 because F is constant on rays, so both the
  noise term and the full Itô correction vanish. dM has martingale part ½(I+R)dB = (I−nnᵀ)dB, orthogonal to n. In d[(z−M)·n] the cross bracket is 0 since n has
  finite variation. So σ and a are C¹ on [0,T), with exactly the derivatives (3).
- *Corollary.* n and M do not depend on z, so the exceptional null set is common to all z. If σ(0) > 0, then σ′ ≥ 0 up to the first zero of σ, so there is no first zero. Correct. Starting with σ(0) = 0
  would not be covered, and the author rightly treats that case by the perturbation z+δ(x′−x) and continuity.
- *Theorem 2 from the coupling.* {X_t∈U_ε, t<T} is empty: put w = X_t in |w−X′_t|<|w−X_t|. The random choice of w is legitimate because the inequality holds for all w simultaneously. Correct.

## 3. Strictness

- Normalisation of the series: ∫(r^{−ν}J)²r^{d−1}dr = ∫J²r dr. The addition theorem gives D_l, with D_l = ½ for d = 1 since |S⁰| = 2. Correct.
- (a) For 0≤y≤1, μ ≥ −½, the Bessel series alternates with term ratios ≤ ½, and 1−y²/(4(μ+1)) ≥ ½. The smallest zero is π/2 > 1. The bound N ≤ 4(2μ+2)4^μΓ(μ+1)²J² checks.
- (b) |J_μ(z)| ≤ |z/2|^μe^{|Im z|}/Γ(μ+1) holds for μ ≥ −½, and 4^μΓ(μ+1)² cancels exactly. With μ ≤ 1+J the factor J^{2μ+2}|r|^{2l}e^{2J|Im r|} is e^{O(J log J)}, beaten by
  e^{−J²t}. The terms are r^{2l} times even entire functions, so they are single valued. F = c₁φ² on an interval therefore extends to (0,∞). Correct.
- (c) d/dy(w²+w′²/A) = −w′²A′/A² ≤ 0. At y₁ = 2μ+2, A ≥ ¾ and w²+w′²/A = O(1+μ). Correct. It is used at y = Jr ≥ π/2, so the remaining small orders cause no trouble.
- (d) rJ_μ(Jr)² = (πJ)^{−1}(1+cos(2Jr−μπ−π/2))+O(1/r). The averages of each term are bounded by its sup norm, which is summable, so the limit and the sum commute. The value ω = j_{ν+1,1}
  occurs only for (l,k) = (1,1): l=0 by strict interlacing, l≥2 by monotonicity of j_{μ,1}, l=1 by simplicity. All coefficients are positive, so nothing cancels. φ² carries the frequencies 0, ±2j only.
  For d = 1: ω = π and 2j = π ≠ 2ω, so the contradiction also holds there. Correct.

A zero-counting argument in place of (d) would fail for d = 1: all terms of F vanish at the odd integers, as φ² does. The averaging argument is not decorative.

## 4. The statement

Read in arXiv:0707.4299v1, p. 17, Conjecture 5.7. It concerns the unit ball in ℝ^d, d ≥ 1, the ratio p^D_B(t,x,x)/φ₁(x)², all t > 0 and strict inequality for
0 ≤ |x₁| < |x₂| ≤ 1. The draft quotes it faithfully. The normalisation of φ₁ and the choice Δ or ½Δ do not matter. Problem 4 of the AIM slides makes the same conjecture and says that it
is open "even for the disk in the plane". The remark on general convex domains is not a precise conjecture, and the draft does not claim it.

At |x₂| = 1 the ratio is 0/0 and has to be read as a limit. The draft calls the limit finite without proof. Reason: p_t is smooth on the closed ball squared and vanishes
when either variable is on the sphere, and ∂φ/∂n ≠ 0 there, so p_t(x,y)/(φ(x)φ(y)) extends continuously to the closed ball squared. Strictness at |x₂| = 1 then follows by inserting an intermediate radius.

## 5. From two points to the diagonal

The kernel q is the density with respect to m = φ²dx, symmetric, with q_{2t}(x,x) = e^{λt}p_t(x,x)/φ(x)². The draft does **not** compare q_t(x,z) with q_t(x′,z) and then call these diagonal
values. It uses z = x = re and the starting points (r±ε)e, which are equidistant from z, and gets q_t((r+ε)e,re) − q_t((r−ε)e,re) ≥ 0. Dividing by 2ε gives ∂₁q_t(x,y)·e ≥ 0 at y = x. By symmetry ∂₂ = ∂₁ on
the diagonal, so d/dr q_t(re,re) = 2∂₁q_t ≥ 0. This is a complete argument: q is smooth and nothing else is needed. The time factor 2 is harmless because all t are covered.

## 6. Lemma 1

log φ(x) = const + Σ_k log(1−q/κ_k), q = |x|², so ∇log φ = −x·2Σ1/(κ_k−q). The product formula holds for ν > −1. κ_k ≥ κ₁ = 1 is trivial because j is the *first* zero.
d/dq[(1−q)/(κ−q)] = −(κ−1)/(κ−q)² ≤ −(κ−1)/κ², zero for k = 1 and negative for k ≥ 2. The series may be differentiated termwise, as κ_k grows like k².

- d = 1: ν = −½, κ_k = (2k−1)², φ = cos(πr/2), G = (π/2)tan(πr/2)/r. Fine.
- d = 2: ν = 0, κ_k = (j_{0,k}/j_{0,1})². Fine; no exceptional behaviour at ν = 0.

## 7. Comparison with Pascu–Gageonea (arXiv:0807.4726)

*The same:* mirror coupling; the mirror has finite variation; a fixed point stays on its side of the mirror; equidistant starting points; passage from starting points to the kernel by small balls.

*Different:* for reflecting Brownian motion the mirror moves only when a copy is on the sphere, through local time, and the sign needed is just X·z ≤ |X||z| < 1. Here the drift moves the mirror
at all times and could push it either way; the sign comes from Lemma 2, that is from (1−q)G(q) nonincreasing. That condition, and its proof from the Bessel product, are not in their paper. Their passage to the diagonal
uses circular averages; the derivative and symmetry argument here is shorter. Their paper does not discuss the Dirichlet ratio (text search of the arXiv version; the journal version was not read).
The draft's attribution is fair.

## 8. Numerical tests (floating point; evidence, not proof)

`ref_check.py` (about 3 min) and `d1_check.py` (seconds), written independently of the author's script. Both ran without a failed assertion.

- Lemma 2, minimised adversarially (60 Nelder–Mead starts for each of d = 2, 3, 5): (σ′/a−c₀)/(G₀+G₁) stays positive, minimum 3·10⁻⁵. My first run, which allowed a, ℓ down to 10⁻¹⁷, reported large negative
  values. Recomputing the six worst in 50 digits gave positive σ′/a each time: they were cancellation errors. The script now keeps a, ℓ ≥ 10⁻⁴.
- Kernel: agrees with the method of images for d = 1 (12 digits); ∫q dm = 1 to 10⁻¹⁴ for d = 2, 3.
- Diagonal: strictly increasing on 53 radii from 0.004 to 0.999 for d = 1, 2, 3 and t from 0.003 to 0.3; also at t = 1 in 40 digits, where the variation is only about 10⁻³.
- Two-point inequality: about 12,000 random triples for each d = 1, 2, 3, before discarding those that violate the hypothesis, many of them near the sphere, close together or nearly equidistant. No violation beyond rounding (worst −6·10⁻¹¹). For d = 1, in 60 digits, 1882 strictly nearer
  triples all gave a positive gap. When the nearer point is the *more central* one the inequality fails often (over 600 sampled cases for each d), so the hypothesis |x| ≤ |x′| cannot be dropped.
- Coupled Euler paths, d = 2: at step 4·10⁻⁵, σ decreased on 361 steps (at most 6·10⁻⁵; the largest with both copies near the sphere). At step 10⁻⁵ it never decreased, consistent with a discretisation error.
- The author's `check.py` was run on a copy: all four "ok" lines appear.

## 9. Literature

*Reached:* the source paper; Pascu–Gageonea; the AIM slides; OpenAlex lists of works citing the source (3) and the journal version of Pascu–Gageonea (17); an OpenAlex title search on heat kernel monotonicity (12);
Semantic Scholar citation lists of both arXiv versions; zbMATH Open; Crossref; several web searches, including 2026, Zenodo and hexagonmath as keywords; arXiv title and author queries. Full texts of
arXiv:1807.11072, 2502.08212, 2106.12480 and 1612.01833 were searched for the relevant names and for "ground state": nothing relevant beyond a citation of the Neumann result.

*Nearest works:* Bañuelos–Méndez-Hernández, "Hot-spots for conditioned Brownian motion" (2006; φ₂/φ₁ on doubly symmetric planar domains, by its zbMATH review); a 2013 paper, "Monotonicity of the reflected Bessel transition density
on the diagonal" (Neumann, title only); Burdzy's 2014 Lecture Notes chapter "Neumann Heat Kernel Monotonicity" (title only). **No proof or counterexample of Conjecture 5.7 found.**

*Not reached or weak:* MathSciNet, Google Scholar; full texts of the 2013 paper and of Burdzy's chapter; "A note on the Neumann heat kernel in the ball" (2010). Several queries to Crossref and zbMATH returned
nothing usable, and the OpenAlex search was unavailable at first. hexagonmath.org was not browsed. The absence of a prior proof is therefore not certain.

## 10. Cosmetic points for the author

1. Add the reason why the limit at |x| = 1 is finite (point 4).
2. Remark 2 says "three explicit slacks". There are more: z·n = a+σ ≥ a is also used, and so is Lemma 1.
3. Remark 1 is only a sketch. For a general φ, which is not an eigenfunction of Δ, the facts used about q (smoothness, symmetry, ∫q dm = 1, attainment of initial data) need their own justification. No theorem depends on it.
4. The path given for the earlier note is incomplete: the file is in `research/major-open-problems-2026-12-16/analysis/`.

## 11. Not checked

The earlier repository note (the draft does not use it); Remark 1 in its stated generality; the journal versions of the source and of Pascu–Gageonea; standard cited facts (Bessel product, interlacing, spacing of
zeros, large-argument asymptotics, smoothness of the Dirichlet kernel up to the sphere) were taken as known. No formal verification was done.
