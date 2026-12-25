# The normalized diagonal of the Dirichlet heat kernel in a ball increases with the radius

*AI-generated research draft. It has not been peer reviewed.*

**Source question.** R. Bañuelos, T. Kulczycki, B. Siudeja, *Neumann Bessel heat kernel monotonicity*, Potential Anal. (2008), Conjecture 5.7
([author PDF, p. 18](https://www.math.purdue.edu/~banuelos/Papers/BanKulSiu.pdf#page=18), [arXiv:0707.4299](https://arxiv.org/abs/0707.4299)):

> Let ϕ₁(x) be the ground state eigenfunction for the Laplacian in the unit ball B ⊂ ℝ^d, d ≥ 1, with Dirichlet boundary conditions. The radial
> function p^D_B(t,x,x)/ϕ₁²(x) is increasing as |x| increases to 1. That is, for all t > 0, p^D_B(t,x₁,x₁)/ϕ₁²(x₁) < p^D_B(t,x₂,x₂)/ϕ₁²(x₂)
> whenever 0 ≤ |x₁| < |x₂| ≤ 1.

It is also Problem 4 in Bañuelos's AIM slides *The fundamental gap problem* ([PDF](https://www.math.purdue.edu/~banuelos/Lectures/aim.pdf)).

**Verdict: SOLVED (affirmatively), for every d ≥ 1 and every t > 0, with strict inequality.**

**What is not claimed.** Nothing is claimed for domains other than balls (the source says that a version for convex domains can be formulated, but does
not state one). Previously known: d = 1 for all t, and all d for small and for large t (earlier note in this repository,
`analysis/intrinsic-heat-diagonal-spherical-and-ball-ends.md`; it is not used here). The Neumann analogue (Laugesen–Morpurgo conjecture) is a theorem of
Pascu and Gageonea (J. Funct. Anal. 2011, arXiv:0807.4726). Their mirror-coupling idea is the starting point; what is new here is the
treatment of the drift ∇log ϕ₁ (Lemmas 1 and 2).

## Notation

B is the open unit ball, p_t(x,y) the kernel of e^{tΔ} with Dirichlet conditions (the normalization ½Δ only changes the unit of time),
λ > 0 the first eigenvalue, φ > 0 the first eigenfunction. Put ν = d/2 − 1 ≥ −1/2, let 0 < j_{μ,1} < j_{μ,2} < … be the positive zeros of J_μ,
and j = j_{ν,1}, so λ = j² and φ(x) = c|x|^{−ν}J_ν(j|x|).

Let L = ½Δ + b·∇ with b = ∇log φ, m(dx) = φ(x)²dx, and

  q_t(x,y) = e^{λt/2} p_{t/2}(x,y) / (φ(x)φ(y)),  x,y ∈ B.

q is smooth on (0,∞)×B×B, symmetric and positive, ∫q_t(x,y)m(dy) = 1 because e^{tΔ/2}φ = e^{−λt/2}φ, and
q_{2t}(x,x) = e^{λt}p_t(x,x)/φ(x)². So the conjecture says that r ↦ q_t(re,re) is strictly increasing for each unit vector e and each t > 0.

**Theorem 1.** For d ≥ 1, t > 0 and a unit vector e, r ↦ p_t(re,re)/φ(re)² is strictly increasing on [0,1).

The value at |x| = 1 is defined by the (finite) limit, so the inequality with |x₂| = 1 follows from Theorem 1.

**Theorem 2 (two points).** If x, x′, z ∈ B satisfy |x| ≤ |x′| and |z − x′| ≤ |z − x|, then q_t(x,z) ≤ q_t(x′,z) for all t > 0. In words: for
Brownian motion conditioned to stay in the ball forever, z is hit with larger density (relative to m) from the starting point that is nearer to z,
provided that this point is also the farther one from the centre.

## 1. The drift

By the product z^{−ν}J_ν(z) = const·∏_k(1 − z²/j_{ν,k}²) (valid for ν > −1), b(x) = −G(|x|²)x with

  G(q) = 2 Σ_{k≥1} 1/(κ_k − q),  κ_k = (j_{ν,k}/j)²,  κ_1 = 1 < κ_2 < …  (0 ≤ q < 1).

(The series converges since j_{ν,k} grows linearly.) G is smooth, positive and increasing.

**Lemma 1.** With c₀ = 2Σ_{k≥2}(κ_k − 1)/κ_k² > 0, the function (1 − q)G(q) has derivative ≤ −c₀ on [0,1).

*Proof.* (1−q)G(q) = 2Σ(1−q)/(κ_k−q), and d/dq (1−q)/(κ_k−q) = −(κ_k−1)/(κ_k−q)² ≤ −(κ_k−1)/κ_k² . ∎

## 2. The diffusion and its mirror coupling

*The diffusion.* Consider dX = dB + b(X)dt, X₀ ∈ B, up to its exit time ζ from B. Since L(1/φ) = −Δφ/(2φ²) = λ/(2φ), the process
e^{−λs/2}/φ(X_s), s < ζ, is a nonnegative local martingale, so it stays bounded as s ↑ ζ on {ζ < ∞}; since 1/φ = ∞ on ∂B this forces ζ = ∞ a.s.
For f ∈ C_c(B), u(s,x) = ∫q_s(x,y)f(y)m(dy) is bounded by sup|f|, solves ∂_s u = Lu and tends to f locally uniformly as s ↓ 0,
so u(t−s,X_s) is a bounded martingale and E f(X_t) = u(t,X₀). Thus X_t has density q_t(X₀,·) with respect to m.

*The coupling.* Let x ≠ x′ in B. On {(X,X′) ∈ B×B: X ≠ X′} the coefficients of

  dX = dB + b(X)dt, dX′ = R dB + b(X′)dt, R = I − 2nnᵀ, n = (X′−X)/ℓ, ℓ = |X′−X|,  (1)

are smooth. Solve (1) from (x,x′) up to its lifetime T. As R is orthogonal, X and X′ are, up to T, solutions of the diffusion equation driven by
Brownian motions; by the previous paragraph neither reaches ∂B in finite time, so on {T < ∞} both have limits in B as s ↑ T, and T is the first
time with ℓ = 0. After T put X′ = X. Then X and X′ are both diffusions with generator L, started from x and x′ (X′ is driven by
∫(R1_{s<T} + I1_{s≥T})dB, a Brownian motion by Lévy's theorem).

*The mirror.* For s < T let M = (X+X′)/2, a = M·n and, for fixed z ∈ B, σ = (z − M)·n. The mirror is the hyperplane {w : (w−M)·n = 0}. Note

  2ℓσ = |z−X|² − |z−X′|², 2ℓa = |X′|² − |X|².  (2)

Write b = b(X), b′ = b(X′). Then d(X′−X) = −2n(n·dB) + (b′−b)ds. The map V ↦ V/|V| has derivative (I−nnᵀ)/ℓ, which kills n, and vanishing second
derivative in the direction n. By Itô's formula n has no martingale part:

  dn/ds = (I − nnᵀ)(b′−b)/ℓ.

Also dM = (I − nnᵀ)dB + ½(b+b′)ds, whose martingale part is orthogonal to n. Hence σ and a are (pathwise) C¹ in s, for every z at once, and

  dσ/ds = −½(b+b′)·n + (z−M)·dn/ds, da/ds = ½(b+b′)·n + M·dn/ds.  (3)

Decompose M = an + μ, μ ⊥ n. So X = (a−ℓ/2)n + μ, X′ = (a+ℓ/2)n + μ. Put q₀ = |X|², q₁ = |X′|², G₀ = G(q₀), G₁ = G(q₁). Then

  −½(b+b′)·n = ½(G₀+G₁)a + ¼(G₁−G₀)ℓ, dn/ds = −(G₁−G₀)μ/ℓ.  (4)

*Sign of a.* By (3), (4) and q₁−q₀ = 2aℓ, da/ds = −a·h with h = ½(G₀+G₁) + (G₁−G₀)/(q₁−q₀)·(ℓ²/2 + 2|μ|²) (the quotient read as G′(q₀)
if q₀ = q₁), a continuous function of s ∈ [0,T). So a keeps its initial sign: if |x| ≤ |x′| then a ≥ 0, i.e. |X| ≤ |X′|, on [0,T).

**Lemma 2.** If a ≥ 0 and σ ≥ 0 at some time s < T, then dσ/ds ≥ c₀a ≥ 0 at that time.

*Proof.* If a = 0 then q₀ = q₁ and dσ/ds = 0 by (4). Let a > 0; then q₀ < q₁ and G₀ < G₁. Let z_⊥ be the component of z orthogonal to n. By (3), (4)

  dσ/ds = ½(G₀+G₁)a + ¼(G₁−G₀)ℓ − (G₁−G₀)(z_⊥·μ − |μ|²)/ℓ.  (5)

As z·n = a + σ ≥ a ≥ 0 and |z| < 1, |z_⊥|² ≤ 1 − a². Hence z_⊥·μ ≤ ½(1 − a² + |μ|²), and since q₀+q₁ = 2(a²+|μ|²) + ℓ²/2,

  z_⊥·μ − |μ|² ≤ ½(1 − a² − |μ|²) = ¼(2 − q₀ − q₁) + ℓ²/8.

Insert this in (5), drop the nonnegative remainder (G₁−G₀)ℓ/8, and use 1/ℓ = 2a/(q₁−q₀). With p_i = 1 − q_i,

  dσ/ds ≥ a/2 · [ (G₀+G₁) − (G₁−G₀)(p₀+p₁)/(p₀−p₁) ] = a (G₀p₀ − G₁p₁)/(p₀ − p₁) ≥ c₀a,

the last step by Lemma 1 and the mean value theorem. ∎

(For d = 1, μ = z_⊥ = 0 and the lemma holds trivially.)

**Corollary.** If |x| ≤ |x′| and σ(0) > 0, then σ(s) ≥ σ(0) > 0 for all s < T. Indeed, up to the first zero of σ, Lemma 2 makes σ
nondecreasing, so there is no first zero. By (2), z stays strictly nearer to X′ than to X until the two processes meet.

## 3. Proof of Theorem 2

Let x ≠ x′. Suppose first |z−x′| < |z−x|. Then there is a ball U_ε = B(z,ε) ⊂ B, for all small ε, every point w of which satisfies |w−x′| < |w−x|.
By the Corollary, a.s. for all w ∈ U_ε and s < T, |w−X′_s| < |w−X_s|. If X_t ∈ U_ε and t < T, taking w = X_t gives |X_t−X′_t| < 0, absurd. So
{X_t ∈ U_ε} ⊂ {T ≤ t, X′_t = X_t ∈ U_ε}, hence P(X_t ∈ U_ε) ≤ P(X′_t ∈ U_ε), i.e. ∫_{U_ε}q_t(x,w)m(dw) ≤ ∫_{U_ε}q_t(x′,w)m(dw). Divide by
m(U_ε) and let ε → 0. If |z−x′| = |z−x|, apply this to z + δ(x′−x), which is strictly nearer to x′, and let δ ↓ 0. ∎

## 4. Proof of Theorem 1

*Nondecreasing.* Let 0 < r < 1, x = re, and take x_± = (r±ε)e, 0 < ε < min(r,1−r). The point z = x is equidistant from x_− and x_+, and |x_−| < |x_+|, so
q_t(x_+,x) ≥ q_t(x_−,x) by Theorem 2. Dividing by 2ε gives ∂_{e}^{(1)}q_t(x,x) ≥ 0 (derivative in the first variable), and by symmetry of q

  d/dr q_t(re,re) = 2 ∂_e^{(1)}q_t(re,re) ≥ 0.

*Strictly increasing.* Suppose that for some t the function is not strictly increasing. Being nondecreasing, it is a constant c₁ > 0 on some interval
I ⊂ (0,1): p_t(re,re) = c₁φ(r)² on I. We derive a contradiction by looking at large r.

Expand in eigenfunctions. For l ≥ 0 let D_l > 0 be the dimension of the spherical harmonics of degree l divided by |S^{d−1}| (for d = 1: l ∈ {0,1} only and
D_l = ½). Put μ_l = ν + l, and write J_{l,k} = j_{μ_l,k}. Then for 0 < r < 1

  p_t(re,re) = F(r) := Σ_{l,k} e^{−J_{l,k}²t} D_l N_{l,k} r^{−2ν} J_{μ_l}(J_{l,k}r)², 1/N_{l,k} = ∫₀¹J_{μ_l}(J_{l,k}r)²r dr.  (6)

(a) *Bound on N.* For 0 ≤ y ≤ 1 and μ ≥ −½, J_μ(y) ≥ (y/2)^μ/Γ(μ+1)·(1 − y²/(4(μ+1))) ≥ ½(y/2)^μ/Γ(μ+1). All J_{l,k} ≥ π/2 > 1, so integrating over
0 < r < 1/J_{l,k} gives, with μ = μ_l and J = J_{l,k}, N_{l,k} ≤ 4(2μ+2)4^μΓ(μ+1)²J².

(b) *F is real-analytic on (0,∞).* For complex r, |J_μ(Jr)| ≤ |Jr/2|^μ e^{J|Im r|}/Γ(μ+1) (μ ≥ −½). With (a), the term of (6) is at most
e^{−J²t}D_l·4(2μ+2)J²·J^{2μ}|r|^{2l}e^{2J|Im r|}. Since |μ| ≤ 1 + J (as μ < j_{μ,1} for μ ≥ 0), D_l is polynomial in l, and the number of pairs (l,k) with
J_{l,k} ≤ A is polynomial in A (for each l ≤ 1 + A there are O(A) zeros, the zeros of J_μ being at distance ≥ c from each other),
the series converges uniformly on compact subsets of ℂ∖{0}; the terms are r^{2l} times even entire functions, so they are single valued. Hence F is holomorphic there.
The function φ² = c²r^{−2ν}J_ν(jr)² has the same property. Therefore F = c₁φ² on all of (0,∞).

(c) *Uniform bound at infinity.* There is C with yJ_μ(y)² ≤ C(1+μ) for all y > 0, μ ≥ ½. Put w = √y J_μ(y), so w″ + A w = 0 with
A = 1 − (μ²−¼)/y² nondecreasing. Then w² + w′²/A is nonincreasing where A > 0. At y₁ = 2μ+2 we have A ≥ ¾, |J_μ| ≤ 1 and
|J_μ′(y₁)| = |μJ_μ/y₁ − J_{μ+1}| ≤ 2, so w² ≤ C(1+μ) for y ≥ y₁; for y ≤ y₁, w² ≤ y₁. For the finitely many remaining orders μ_l ∈ [−½,½)
yJ_μ(y)² is bounded on [1,∞). Consequently r^{2ν+1} times the (l,k) term of (6) is, for r ≥ 1, at most C e^{−J²t}D_lN_{l,k}(1+|μ|), which is summable by (a) as in (b).

(d) *A frequency.* For fixed (l,k), as r → ∞, r J_{μ}(Jr)² = (πJ)^{−1}(1 + cos(2Jr − μπ − π/2)) + O(1/r). Let ω = J_{1,1} = j_{ν+1,1}, and for a bounded function g let
𝔐(g) = lim_{S→∞} S^{−1}∫_1^S g(r)e^{−2iωr}dr. By (c) and dominated convergence 𝔐 may be applied termwise to r^{2ν+1}F(r); the (l,k) term contributes a
nonzero number if J_{l,k} = ω and 0 otherwise. Zeros of consecutive orders interlace, j_{ν,1} < j_{ν+1,1} < j_{ν,2}, and j_{μ,1} increases with μ, so
J_{l,k} = ω only for (l,k) = (1,1). Hence 𝔐(r^{2ν+1}F) ≠ 0. But r^{2ν+1}c₁φ² = c₁c²rJ_ν(jr)² contains only the frequencies 0 and 2j ≠ 2ω, so 𝔐 of it is 0. This contradicts (b).
So the function is strictly increasing on (0,1), and by continuity on [0,1). ∎

## 5. Remarks

1. Theorem 2 holds, with the same proof (c₀ = 0 allowed), for any smooth radial density φ² on the ball such that φ vanishes on the sphere, the diffusion does not
   reach it, b = ∇log φ = −G(|x|²)x with G ≥ 0 nondecreasing, and **(1−q)G(q) nonincreasing**. The function φ = (1−|x|²)^α, α ≥ ½, is the equality case
   G = 2α/(1−q). The condition is what keeps z on the X′ side of the mirror for all positions of X and X′.
2. The estimate in Lemma 2 is an algebraic identity up to three explicit slacks (|z| < 1, z_⊥·μ ≤ |z_⊥||μ| ≤ mean of squares, (G₁−G₀)ℓ/8 ≥ 0).
   There is no numerical step in the proof.

## 6. Checks

`check.py` (floating point, exploration only; about 90 s) tests: Lemma 1 for d ≤ 8; Lemma 2 on 180,000 random configurations in d = 2, 3, 4, many near the sphere
and with small ℓ; formula (3) against finite differences, and that noise does not move the mirror; Theorem 1 from the spectral series for d ≤ 5 and seven times;
Theorem 2 on 32,000 random triples in d = 2, 3. Run `python check.py` (numpy, scipy). Expected output: four lines "A ok", "B,E ok", "C ok", "D ok".

## 7. Literature search (25 December 2026)

Searched: web (general, and restricted to hexagonmath.org and zenodo.org), OpenAlex (title search, and all works citing the source paper, the Pascu–Gageonea paper
and two related papers), Crossref, Zenodo. The recorded works citing the source are Pascu–Gageonea (2010/11), a 2013 paper on reflected Bessel densities, and a 2021
paper on obstacles and Dirichlet heat content; none treats Conjecture 5.7 as far as titles, and for the last a text search, show. No proof or counterexample was found.
The arXiv query interface returned empty results for heat-kernel queries, which may be a malfunction. MathSciNet and Google Scholar were not reached.

## Remarks added after the first review

An independent AI referee rederived the proof by hand and found **no error that affects the theorems**
([report](../balldiagonal-review/REPORT.md)): monotonicity, strictness and the two-point inequality are correct,
and Conjecture 5.7 is proved as posed (read in arXiv:0707.4299v1: unit ball, d ≥ 1, all t > 0, strict for
0 ≤ |x₁| < |x₂| ≤ 1), with one line to add. This is not human peer review. A second referee was started on
25 December 2026. The fixes below have not been carried out in the text above.

1. **Line to add.** The text says the limit at |x| = 1 is finite but gives no reason: p_t is smooth up to the
   sphere and vanishes there, while ∂φ₁/∂n ≠ 0.
2. **Lemma 2:** the algebra is exact. Both a ≥ 0 and σ ≥ 0 are needed for the bound on z_⊥·μ, and both are
   available.
3. **Coupling:** the normal n has no martingale part and no Itô correction; neither copy reaches the sphere, so
   the blow-up of the drift there does no harm; the null set is common to all z; the case σ(0) = 0 is handled
   separately by perturbing z.
4. **Two points to the diagonal:** with z = re and starting points (r ± ε)e the inequality gives ∂₁q ≥ 0 on the
   diagonal, and symmetry gives d/dr q_t(re, re) = 2∂₁q ≥ 0. There is no gap there.
5. **Strictness:** bounds (a)–(c), the termwise averaging and the isolation of the frequency j_{ν+1,1} hold,
   including d = 1. **Lemma 1** is correct, with d = 1 and d = 2 checked separately.
6. **Credit.** The mirror-coupling framework is Pascu–Gageonea's; new here is the control of a mirror that the
   drift moves at all times, through (1 − q)G(q) being nonincreasing. The attribution in the text is fair.
7. **Numerics by the referee** (evidence only): no violation beyond rounding for d = 1, 2, 3. An early
   adversarial run of Lemma 2 gave large negative values; recomputing the six worst in 50 digits showed they were
   cancellation errors. The two-point inequality fails often if |x| ≤ |x′| is dropped, so that hypothesis is
   needed. The coordinating session reran the referee's d = 1 check at 60 digits.
8. **Cosmetic.** Remark 2 undercounts the slacks; Remark 1 is only a sketch for general φ (no theorem uses it);
   the path to the earlier note should begin `research/major-open-problems-2026-12-16/analysis/`.
9. **Literature.** No earlier proof or counterexample found (OpenAlex with the citing works of the source and of
   Pascu–Gageonea, Semantic Scholar, zbMATH, Crossref, arXiv, the web). Not reached: MathSciNet, Google Scholar,
   a 2013 paper on reflected Bessel processes, Burdzy's 2014 chapter "Neumann heat kernel monotonicity";
   hexagonmath.org was not browsed. Novelty is likely, not certain.

## Remarks added after the second review

A second independent AI referee, working without the first report, found **no gap**
([report](../balldiagonal-review2/REPORT.md)): the two-point inequality, monotonicity and strictness for every
fixed t are correct. It agrees that one sentence is missing (why the limit at |x| = 1 is finite). Not human peer
review.

1. **Inputs derived before reading the text.** (1 − q)G(q) is nonincreasing for all ν ≥ −1/2, and the mirror
   computation gives exactly this as the condition needed; an exact symbolic identity shows dσ/ds is the Lemma 1
   term plus three nonnegative terms.
2. **Stochastic part.** The sphere is never reached; the coupling is well defined up to its lifetime, which can
   only end by meeting; the mirror normal and offset have no martingale part (full Itô computation, d = 1
   separately). The strong Markov property and a reflection principle are not needed: before meeting, X_t cannot
   be in the small ball around z; after meeting, the copies coincide.
3. **Strictness, a shorter independent argument.** For d ≥ 2 evaluate the continued identity at
   r = j_{ν,2}/j_{ν,1}: every term must vanish, contradicting the McMahon asymptotics of Bessel zeros. For d = 1
   compare one Fourier coefficient (zero-counting alone fails there).
4. **Numerics without Bessel functions** (floating point, evidence only): method of images for d = 1 (t from 10⁻⁴
   to 3) and finite differences over all angular degrees for d = 3, 5, 11 (t from 10⁻³ to 0.3). The diagonal ratio
   increased at every step; the two-point inequality held for d = 1 and 3 up to rounding. Near the sphere
   curvature lowers the ratio below the half-space approximation (factor 0.45 at d = 11, t = 0.01, δ = 0.02), but
   it still increases.
5. **Source.** Conjecture 5.7 is quoted accurately; the paper gives no partial result towards it, and Bañuelos's
   AIM slides (Problem 4) call it open even for the disc.
6. **Literature.** No earlier proof or counterexample found (web incl. hexagonmath.org and zenodo.org, OpenAlex,
   Crossref, Zenodo, zbMATH, arXiv). Not reached: Semantic Scholar, MathSciNet, Google Scholar, the 2014 chapter
   "Neumann heat kernel monotonicity". Novelty is likely, not certain.
