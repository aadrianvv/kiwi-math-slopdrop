# The least area of a convex curve of constant k-width, for every k ≥ 2

*AI-generated research draft. It has not been peer reviewed.*

## 0. Question, verdict, theorem

**Source.** K. Ou and S. Pan, *Some remarks about closed convex curves*, Pacific J. Math. **248** (2010), no. 2, 393–401
([PDF](https://msp.org/pjm/2010/248-2/pjm-v248-n2-p08-p.pdf)). Definition (p. 396): "For an integer k ≥ 2, we introduce for a
convex curve α a function w_k(θ) by (3-1) w_k(θ) = p(θ) + p(θ + 2π/k) + ⋯ + p(θ + (2(k−1)π)/k)", where p is the support function.
Question (p. 399): "**Question.** Among all closed convex curves with w_k(θ) equal to a fixed constant Λ, which has the least
possible area?" (the source prints "consant").

**Verdict: SOLVED** (subject to refereeing), for all k ≥ 2; k = 2 is the classical Blaschke–Lebesgue theorem, which is quoted.

**Theorem 1.** Let k ≥ 2 and Λ > 0. Among plane convex bodies with w_k ≡ Λ the area has a minimum, attained by exactly one body up
to isometry.
* *k odd:* the lens bounded by two arcs of radius Λ and angle π/k. Its area is Λ²(π/k − sin(π/k)).
* *k even:* put b = π/k, a = arcsin(½ sin b). The minimiser is bounded by three arcs of radius Λ with outer-normal intervals
  [−a, a], [π−b, π−a], [π+a, π+b]. Its area is Λ²·A\*(b), **A\*(b) = b − sin b·√(1 − ¼ sin² b)**. (For k = 2 this is the Reuleaux
  triangle, area ½(π − √3)Λ².)

For even k ≥ 4 this follows from a more general statement. Write u(θ) = (cos θ, sin θ). For 0 < ℓ < π let 𝒞(ℓ) be the set of plane
convex bodies whose surface area measure has a density ρ (in the normal angle) with

  ρ ≥ 0, ρ(θ) + ρ(θ+π) ≤ 1 a.e., ∫ρ = ℓ, ∫ρu = 0.  (1)

**Theorem 2.** For every real 0 < ℓ < π, with b = ℓ/2, the minimal area in 𝒞(ℓ) is A\*(b). The three-arc body above (Λ = 1) is
the only minimiser up to isometry.

**Relation to earlier notes in this repository.** The notes `ou-pan-constant-k-width-minimum-odd-and-even-asymptotic.md` and
`ou-pan-constant-k-width-exact-large-even-minimum.md` (unrefereed) contain the odd case (via a cited reverse isoperimetric theorem),
the three-arc body, and its optimality for all *sufficiently large* even k with no explicit cutoff. The proof below is a
different argument, uses no asymptotics, and does not depend on those notes. The odd case is reproved in Section 10.

**Not claimed.** Nothing about stability, higher dimensions, or the case k = 2 beyond citing it. The minimisers are not smooth;
among C² curves with positive curvature the same numbers are infima (mollify the support function) and are not attained.

## 1. Reductions and notation

Scale to Λ = 1. If p is the support function, p″ + p is the surface area measure (a nonnegative measure). Summing the k rotations gives
w_k″ + w_k = 1, i.e. Lebesgue measure. Hence the measure has a density ρ with 0 ≤ ρ ≤ 1, Σ_j ρ(θ+2πj/k) = 1, and ∫ρ = 2π/k.
For even k the summands include ρ(θ) and ρ(θ+π), so the body lies in 𝒞(2π/k). Conversely, the three-arc body for b = π/k has
constant k-width. Indeed its three normal intervals, shifted by 0 or π (multiples of 2π/k), tile an interval of length 2b = 2π/k, so the
rotation sum of ρ is 1, whence w_k″ + w_k = 1; as w_k is 2π/k-periodic with k ≥ 2 it has no first harmonic, so w_k = 1.
Therefore **Theorem 2 implies Theorem 1 for even k ≥ 4** (then ℓ = 2π/k ≤ π/2).

Closure of the three-arc body: 2 sin a = the resultant of [−a,a], and the other two arcs have resultant −(2 sin b − 2 sin a), so
closure is 2 sin a = sin b. Its area is computed in Section 8, formula (14), or directly.

*Notation.* |K| is area, V(·,·) mixed area, h = h_K the support function, h″ + h = ρ. In 𝒞(ℓ), h is C^{1,1}. All bodies in
𝒞(ℓ) are nondegenerate (a segment or point has an atomic or zero measure). For K ∈ 𝒞(ℓ) let D = K − K = K + (−K). It is centrally symmetric with density
σ(θ) = ρ(θ) + ρ(θ+π) ≤ 1, and it is strictly convex, because its measure has no atoms. Write a×b for the determinant.

*Mixed area identity.* |K−K| = 2|K| + 2V(K,−K), so

  |K| = ½|D| − V(K,−K).  (2)

*Area as a double integral.* If K has density ρ and we choose any half-open interval I of length π, let ε(θ) = ±1 (θ ∈ I) label mass
at θ (+) or θ+π (−). When ρ(θ)ρ(θ+π) = 0 a.e. the area is

  |K| = ½ ∬_{s<t; s,t∈I; ε(s)=ε(t)} sin(t−s) σ(s)σ(t) ds dt.  (3)

*Proof.* The kernel ¼|sin(t−s)| on the circle solves G″+G = ½(δ₀+δ_π), so ½D has support function ¼|sin|∗ρ, and
|½D| = ½∫h_{½D}·(σ/2) over the circle = ¼∬_{s<t, I}sin(t−s)σσ. The odd part o = (h(θ)−h(θ+π))/2 has density ω = εσ/2 on I, extended antiperiodically. By closure ∫_I ωu = 0, so on I
o(t) = ∫_{s<t} sin(t−s)ω(s)ds + (first harmonic), and ½∫_{circle} oω = ∫_I oω = ¼∬_{s<t}sin(t−s)ε(s)ε(t)σσ. The mixed term
between even and odd parts vanishes. Adding gives (3). ∎

The same proof shows the bilinear version: if δρ is a signed measure with ∫δρ = 0 and ∫u δρ = 0, supported at points of I with labels, ψ″+ψ = δρ, then

  ∫ψ dδρ = Σ_{i<j, ε_i=ε_j} sin(t_j−t_i) μ_i μ_j  for δρ = Σμ_iδ_{(t_i,ε_i)}.  (4)

(If all labels are +, this is just ψ(t) = ∫_{s<t} sin(t−s)dδρ(s), which vanishes after the support.)

## 2. Existence, bang-bang property, first-order conditions

**Existence.** The densities (1) form a nonempty (constant ℓ/2π), convex, weak-* compact subset of L^∞. The area ½∫hρ is weak-*
continuous, since ρ ↦ h is a compact convolution. So a minimiser exists. Fix a minimiser K with density ρ from now on until Section 9.

**Bang-bang.** For a difference η of two admissible densities, ψ″+ψ = η can be solved with only harmonics |n| ≥ 2, so ½∫ψη = ½∫(ψ²−ψ′²) < 0
unless η = 0. Area is thus strictly concave on the convex set (1), and ρ is an extreme point. Hence for a.e. θ the pair (ρ(θ),ρ(θ+π)) is
(0,0), (1,0) or (0,1). Otherwise there are ε > 0, a set E of positive measure and a fixed direction in which the pair can be moved by ±ε on E
staying in the triangle; among bounded functions on E there is a nonzero one respecting the three linear constraints, contradicting extremality.

**Multipliers.** For admissible ρ′, the derivative of area along ρ + ε(ρ′−ρ) at ε = 0 is ∫h(ρ′−ρ) ≥ 0. So ρ minimises the linear functional ∫hρ′ on (1).
The constraint values (ℓ,0,0) are interior to the set of values attained under ρ′ ≥ 0, ρ′(θ)+ρ′(θ+π) ≤ 1 alone (perturb the constant ℓ/2π < ½ by small
combinations of 1, cos, sin). Hence the convex value function has a subgradient there: there are λ ∈ ℝ, c ∈ ℝ² such that ρ minimises
∫(h − λ − c·u)ρ′ under the pointwise constraints alone. Translate K so that c = 0. Then for a.e. θ (mod π):

  the label chosen at θ (nothing, θ, or θ+π) has least cost among 0, h(θ)−λ, h(θ+π)−λ.  (5)

**0 < λ < 1.** By (5), ρ > 0 only where h ≤ λ, so 0 < 2|K| = ∫hρ ≤ λℓ. As ∫ρ = ℓ < π, nothing is chosen on a set of θ (mod π) of positive measure; there
2λ ≤ h(θ)+h(θ+π), a width, at most half the perimeter: 2λ ≤ ℓ/2 < π/2. So 0 < λ < 1.

**{h = λ} is null.** On it h″ = 0 a.e., so ρ = λ ∉ {0,1} a.e. there; impossible on a set of positive measure.

## 3. The structure lemma

**Lemma 1.** There are θ₁ < θ₂ < θ₃ < θ₄ := θ₁+π such that, with *windows* W_i = (θ_i, θ_{i+1}), i = 1,2,3,

  ρ = σ on W₁, on W₂+π and on W₃;  ρ = 0 on W₁+π, W₂, W₃+π.  (6)

Moreover e_i := ∫_{W_i} σu ≠ 0 for each i.

*Step 1 (hexagon, smooth case).* For ε > 0 let K_ε = K + εB, D_ε = K_ε − K_ε = D + 2εB, which is smooth and strictly convex. In the norm with unit ball D_ε,
by the (strict) monotonicity lemma, each p₁ ∈ ∂D_ε has a unique p₂ ∈ ∂D_ε counterclockwise from it, before −p₁, with p₃ := p₂−p₁ ∈ ∂D_ε. The points p₁, p₂, p₃, −p₁, −p₂, −p₃ are in
counterclockwise order and depend continuously on p₁. Let u_i = u(θ_i) be the outer normal of D_ε at p_i; θ₁<θ₂<θ₃<θ₁+π. Let g(u) = h_{K_ε}(u) − h_{K_ε}(−u), and
c₁ = sin(θ₃−θ₂), c₂ = sin(θ₃−θ₁), c₃ = sin(θ₂−θ₁), so c₁u₁ − c₂u₂ + c₃u₃ = 0. Put F = c₁g(u₁) − c₂g(u₂) + c₃g(u₃). When p₁ moves continuously to p₂ the triple (p₁,p₂,p₃) becomes (p₂,p₃,−p₁) (by
uniqueness, since p₃−p₂ = −p₁), (c₁,c₂,c₃) becomes (c₂,c₃,c₁), and F becomes c₂g(u₂) − c₃g(u₃) + c₁g(−u₁) = −F. So F = 0 for some p₁. For this p₁ there is z with g(u_i) = 2z·u_i for i = 1,2,3
(two equations determine z, F = 0 gives the third). Since h_{K_ε}(u)+h_{K_ε}(−u) = h_{D_ε}(u), this says h_{K_ε−z}(±u_i) = ½h_{D_ε}(u_i), i.e.

  K_ε − z ⊂ H := {x : |x·u_i| ≤ ½h_{D_ε}(u_i), i = 1,2,3}.

*Step 2 (limit).* Let ε → 0 along a subsequence with p_i, u_i, z convergent. The limits satisfy: ±p_i ∈ ∂D, p₂ = p₁+p₃, u_i is an outer normal of D at p_i, K − z ⊂ H with H defined by D.
As D is strictly convex, no two of the six distinct points ±p_i share a normal, so the six normals ±u_i are distinct and in order; H is a hexagon (possibly with zero-length edges), and ±p_i/2 lies on H's side with normal ±u_i.

*Step 3 (V(K,−K) ≤ |H|).* Let l_i be the length of the sides of H with normals ±u_i. By monotonicity of mixed area and H = −H,

  V(K,−K) ≤ V(H,−K) = ½Σ_i l_i(h_K(−u_i)+h_K(u_i)) = ½Σ_i l_i h_D(u_i) = |H|.  (7)

*Step 4 (|H| ≤ |p₁×p₃|).* Both sides scale equally under linear maps, so let m_i = p_i/2 be m₁ = (1,0), m₂ = (½,√3/2), m₃ = (−½,√3/2) (m₂ = m₁+m₃). The points ±m_i are the vertices of a regular hexagon R of side 1, area 3√3/2, and H is R plus six triangles.
At m_i, the side line of H makes angles A_i ≥ 0 with the edge of R going to the next vertex and B_i ≥ 0 with the edge going to the previous one, A_i + B_i = 60°. Write cot A_i = (1+2r_i)/√3 with r_i ∈ [0,∞]; then cot B_i = (1+2/r_i)/√3 (this is cot(A+B) = 1/√3).
The triangle between m_i and the next vertex has base 1 and base angles A_i, B_{i+1} (cyclic index), so area ½/(cot A_i+cot B_{i+1}). The six triangles have total area

  Σ_{i=1}^3 1/(cot A_i + cot B_{i+1}) = (√3/2) Σ_i 1/(1 + r_i + 1/r_{i+1}) ≤ √3/2,

because of the identity 1 − Σ_{i} r_{i+1}/(1+r_{i+1}+r_ir_{i+1}) = (r₁r₂r₃−1)²/∏_i(1+r_{i+1}+r_ir_{i+1}) (the values r_i = 0, ∞ follow by continuity). So |H| ≤ 2√3 = 4 m₁×m₃ = p₁×p₃.

*Step 5 (a competitor).* The boundary point of D with normal u(θ) moves by σ u^⊥dθ (u^⊥ = rotation of u by +90°). Hence, with e_i as in the lemma for the angles θ_i just found, e₁^⊥ = p₂−p₁ = p₃, e₂^⊥ = p₃−p₂ = −p₁, e₃^⊥ = −p₁−p₃ = −p₂. These are nonzero and

  e₁ − e₂ + e₃ = 0, and this is, up to a factor, the only linear relation between e₁, e₂, e₃.  (8)

So the density ρ′ := σ on W₁ ∪ (W₂+π) ∪ W₃, 0 elsewhere (mod 2π), satisfies (1) and defines K′ ∈ 𝒞(ℓ) with K′−K′ = D up to translation. By (3) with I = [θ₁,θ₄), and the same formula for ½|D| (all pairs s<t),
½|D| − |K′| = ½(e₁×e₂ + e₂×e₃), as pairs in W₁×W₂ and W₂×W₃ have different labels. By (8) both products equal e₁×e₃. So

  |K′| = ½|D| − e₁×e₃,  e₁×e₃ = p₃×(−p₂) = p₁×p₃.  (9)

(The formula |K′| = ½|D| − e₁×e₃ holds for every body with property (6).)

*Step 6 (equality).* By (2), (7), Step 4, (9) and minimality, |K| ≥ ½|D| − |H| ≥ ½|D| − p₁×p₃ = |K′| ≥ |K|. So V(K,−K) = V(H,−K), i.e. ∫(h_H − h_{K−z})(θ+π) ρ(θ)dθ = 0, and
h_{K−z}(θ+π) = h_H(θ+π) for a.e. θ with ρ(θ) > 0. Consider an open arc W among the six arcs W_i, W_i+π. All normals in W+π support H at one and the same vertex v only. If ρ > 0 on a subset of W of positive measure, then K−z touches this v, so h_{K−z} = h_H on W+π and ρ = 0 a.e. on W+π.
So for each i, ρ vanishes on W_i or on W_i+π; it equals σ on the other one. Not both vanish since e_i ≠ 0. With signs ε_i accordingly, closure is Σε_ie_i = 0, and by (8) ε = ±(1,−1,1). If the sign is −, add π to all θ_i. ∎

## 4. Gaps

Let g = h on W₁, W₃ and g(θ) = h(θ+π) on W₂ (the *active* support function). By (5), (6) and Section 2, in each window for a.e. θ: σ = 1 where g < λ (the least cost is negative, so a label is chosen, and only the active one is allowed), σ = 0 where g > λ, and {g=λ} is null.
Extend all this to all angles by θ ↦ θ+π, which exchanges the labels; the windows W₁, W₂, W₃, W₄ = W₁+π, … then carry alternating labels.

An **A-gap** is a component of {g > λ} (in an open window) whose closure [s,t] lies inside the window. There g″+g = 0, g(s) = g(t) = λ, so with half-length e = (t−s)/2 < π/2,

  g(θ) = λ cos(θ−m)/cos e, g′(s) = λ tan e = −g′(t) > 0.  (10)

So g < λ just left of s and just right of t, and σ = 1 near s and t outside the gap.

*Second variation.* Let t₁,…,t₄ be four angles, each an endpoint of an interval where σ = 1 and an interval where σ = 0, with g(t_j) = λ, κ_j := |g′(t_j)|. Move the endpoints to t_j+δ_j. The constraint map (mass, two moments) has rank 3 at four distinct points of one label in an interval shorter than π
(1, cos, sin restricted to three such points are independent). So there is a curve δ(ε) = ετ+O(ε²) keeping (1) exactly, where the first order mass changes μ_j = ±τ_j solve

  Σμ_j = 0, Σμ_j u(t_j) = 0  (one-dimensional solution space).  (11)

Because mass and moments are exactly preserved, area changes by ∫(g−λ)δρ + ½∫ψδρ, and since g−λ vanishes at t_j, is negative on the σ=1 side and nonnegative on the other side, this is ½ε²W + o(ε²) with, by (4),

  W = S + Σκ_jμ_j², S = Σ_{i<j} sin(t_j−t_i)μ_iμ_j.  (12)

(The body stays in 𝒞(ℓ); the windows are not a constraint there.) Minimality requires W ≥ 0.

*Solution of (11).* Let the points be t₀<t₁<t₂<t₃ with t₃−t₀ < π, and t₁−t₀ = 2x, t₂−t₁ = 2a, t₃−t₂ = 2y; x, a, y > 0, x+a+y < π/2. Write X = sin x, Y = sin y, A = sin a, U = sin(a+x), V = sin(a+y), Z = sin(a+x+y), s = sin(x+y). Then

  μ = (AYV, −UYZ, XVZ, −XAU), S = −2·X·A·Y·U·V·Z·s,  (13)
  UV = AZ+XY, Us = ZX+AY, Vs = ZY+AX, VX−UY = A sin(x−y),
  0 < A < U, V < Z < 1; Z cos y ≥ U; Z cos x ≥ V; A cos x ≤ U.

(Product-to-sum identities; (13) is also checked symbolically in `verify.py`. The inequalities hold since all angles are below π/2.)

## 5. Two exclusions

**Lemma 2.** There is at most one A-gap (mod π).

*Proof.* Suppose there are two. They lie in one window or in two different windows. Starting the period of length π at a suitable window boundary (θ₁, θ₂ or θ₃) and exchanging labels if necessary, both lie in windows with label +, within an interval of length < π: windows then read +,−,+ and any two of the three windows can be made the first and third.
Let the gaps be [t₀,t₁], [t₂,t₃], half-lengths x, y, and 2a = t₂−t₁ > 0. By (10), κ₀ = κ₁ = λtan x, κ₂ = κ₃ = λtan y, h′(t₁) = −λtan x, h′(t₂) = λtan y, h(t₁) = h(t₂) = λ. With ζ = cos(θ − (t₁+t₂)/2) and 0 ≤ ρ ≤ 1,

  2 sin a ≥ ∫_{t₁}^{t₂}ρζ = [h′ζ − hζ′] = λ(tan x+tan y)cos a + 2λ sin a,

so λ ≤ 2A cos x cos y/(2A cos x cos y + s cos a) = 2A cos x cos y/(U cos y + V cos x). By (13),
Σκμ² = (λXY/(cos x cos y))·L, L = Y cos y(A²V²+U²Z²) + X cos x(A²U²+V²Z²). So W < 0 follows from L < R := (U cos y+V cos x)·s·UVZ. Using Us = ZX+AY, Vs = ZY+AX one finds the identity

  R − L = A·[ Z² cos a sin²(x−y) + Y cos y·V(UZ−AV) + X cos x·U(VZ−AU) ],

which is > 0 because U > A, Z > V and V > A, Z > U. So W < 0, a contradiction. ∎

Consequently in each window {g>λ} has at most three components (at most one A-gap, and at most two touching the window's ends). It is not the whole window, since e_i ≠ 0. So σ is, up to null sets, the indicator of finitely many intervals mod π.
Around each window boundary θ_i let [L,R] ∋ θ_i be the maximal closed interval on which σ = 0 a.e.; if L < R it is called a **B-gap**. It does not reach the other end of an adjacent window. In a B-gap, h ≥ λ and h(·+π) ≥ λ, by (5) and continuity. Also the active function g of the left window has g(L) = λ, and that of the right window has g(R) = λ: by continuity
g ≤ λ at the end of the interval with σ = 1, and ≥ λ at the end of the gap. So the slopes are g′(L) ≥ 0 and g′(R) ≤ 0 (for the C¹ continuations of these functions into the gap, which stay ≥ λ there).

**Lemma 3.** If there is a B-gap at a window boundary, then there is no A-gap in either of the two windows adjacent to that boundary.

*Proof.* Let the B-gap be [L,R] and start the period inside it. In the lift from R to L+π the windows carry labels +,−,+ (up to exchange), and the two windows adjacent to the B-gap are the first and the last; so an A-gap in one of them has label +. The ends R and L+π also have label +. Set
t₀ = R, [t₁,t₂] = the A-gap, t₃ = L+π; t₃−t₀ = π−(R−L) < π. All h(t_j) = λ, h′(t₀) = −κ₀ ≤ 0, h′(t₁) = κ = −h′(t₂), κ = λtan a (a is the half-length of the A-gap, 2x and 2y the lengths of [t₀,t₁], [t₂,t₃]), h′(t₃) = κ₃ ≥ 0. All four are endpoints as required in Section 4, and x, y > 0. Testing h″+h = ρ ≤ 1 on [t₀,t₁] with sin(t₁−θ) and with sin(θ−t₀) gives

  λ(1−cos 2x) + κ₀ sin 2x ≤ 1−cos 2x, λ(1−cos 2x) + κ sin 2x ≤ 1−cos 2x,

i.e. κ₀, κ ≤ (1−λ)tan x. Likewise κ₃, κ ≤ (1−λ)tan y. So 0 < λ ≤ λ\* := t/(t+tan a) with t = min(tan x, tan y), and

  W ≤ w(λ) := S + (1−λ)A²(tan x·Y²V² + tan y·X²U²) + λ tan a·Z²(U²Y²+X²V²).

w is affine in λ, so it suffices that w(0) < 0 and w(λ\*) < 0.

*w(0) < 0.* We need A(YV²/cos x + XU²/cos y) < 2UVZs. Since Us > AY and V ≤ Z cos x, AYV²/cos x < UVZs. Since Vs > AX and U ≤ Z cos y, AXU²/cos y < UVZs. Add.

*w(λ\*) < 0.* By reflection let x ≤ y. Then λ\* = X cos a/U and 1−λ\* = A cos x/U. Multiplying by U/(XA) and using Vs = ZY+AX, the claim is

  A²(Y²V² + XYU² cos x/cos y) + Z²(U²Y²+X²V²) < 2YU²Z(ZY+AX).

With Δ = sin(y−x) ≥ 0 and UY−VX = AΔ, after dividing by A this is

  T := Z²Δ(UY+VX) + 2XYU²Z − AY²V² − AXYU² cos x/cos y > 0.

As A cos x ≤ U ≤ Z cos y, the last term is ≥ −XYU²Z. Also UΔ = AY − X·G with G = sin(a+x−y), and Z ≥ V, so Z²ΔUY ≥ V²Y(AY−XG). Dropping Z²ΔVX ≥ 0,

  T ≥ XY(ZU² − V²G).

If G ≤ 0 this is > 0. If G > 0, then V²G ≤ ZVG, and VG = sin(a+y)sin(a+x−y) = ½[cos(2y−x) − cos(2a+x)] ≤ sin²(a+x/2) < sin²(a+x) = U². So T > 0. ∎

## 6. List of remaining cases

Let α ∈ {0,1} be the number of A-gaps and β ∈ {0,1,2,3} the number of B-gaps mod π. At a boundary θ_i without B-gap, the two adjacent windows have σ = 1 up to θ_i. As ∫_{mod π}σ = ℓ < π, α+β ≥ 1. By Lemma 3, if α = 1 and β ≥ 1 then the window with the A-gap is adjacent to no B-gap, so β = 1 and the A-gap is in the window opposite to the B-gap (the only window not having that boundary as an end). So the cases are:

(i) α=0, β=1; (ii) α=1, β=0; (iii) α=1, β=1, A-gap in the opposite window; (iv) α=0, β ≥ 2.

**Case (i) is the three-arc body.** Start in the B-gap: σ is the indicator of one interval, which we rotate to [−b,b], b = ℓ/2, with labels +,−,+. Closure says 2∫_{W₂}u = ∫_{−b}^{b}u = (2 sin b, 0). So W₂ is centred at 0 with half-length a, sin a = ½ sin b. This is the body of Theorem 1 up to a rotation by π.

**Case (ii) is impossible.** Here again σ is the indicator of one interval mod π, [−b,b] after rotation (the period starts in the A-gap), and labels are +,−,+,− on four consecutive intervals of positive length with switch angles −b < s₁ < s₂ < s₃ < b (first and last interval belong to the window with the A-gap). D is a lens: put C = cos b and use for the boundary point with normal angle θ ∈ [−b,b], measured from the vertical and with orientation reversed if necessary, the coordinates
P(θ) = (sin θ, cos θ − C); D has tips ±P(b) = ±(sin b, 0). Let f₁,…,f₄ be the four chords, so f₁−f₂+f₃−f₄ = 0 and f₁+f₂+f₃+f₄ = 2P(b), hence f₁+f₃ = f₂+f₄ = P(b). As P(−b) = −P(b): P(s₁) = −P(b)+f₁ = −f₃, P(s₃) = P(b)−f₄ = f₂, P(s₂) = P(s₁)+f₂ = f₂−f₃. So

  P(s₂) = P(s₁)+P(s₃), and by (9), applied to the two consecutive full windows with chords f₂, f₃, |K| = ½|D| − |f₂×f₃| = ½|D| − |P(s₁)×P(s₃)|.

Let s₁ = m−d, s₃ = m+d, d > 0. The equation is 2cos d·(sin m, cos m) = (sin s₂, cos s₂ + C). So 4cos²d = 1+2C cos s₂+C², and

  |P(s₁)×P(s₃)| = 2 sin d(cos d − C cos m) = tan d·(2cos²d − C cos s₂ − C²) = ½ sin²b·tan d.

By reflection let s₂ ≥ 0. As s₂ increases from 0, d strictly increases, and tan m = sin s₂/(cos s₂+C) increases, so s₃ = m+d strictly increases. For s₂ = a = arcsin(½ sin b) the solution is s₃ = b, s₁ = −a, because P(b) = P(a) − P(−a). Since here s₃ < b, we have s₂ < a and so d < (a+b)/2. Therefore |K| > ½|D| − ½ sin²b·tan((a+b)/2), and by the same formulas in the limit position s₃ = b the right side is the area of the three-arc body of case (i), which has the same D. So K is not a minimiser. ∎

## 7. Case (iii) is impossible

Start the period in the B-gap. Rotate so that σ = 1 exactly on [−ζ, γ−e] ∪ [γ+e, ζ], with labels + on (−ζ,s₁), − on (s₁,γ−e) and (γ+e,s₂), + on (s₂,ζ), where −ζ < s₁ < γ−e < γ+e < s₂ < ζ, 0 < e < ζ < π/2 and ζ−e = b. For fixed ζ, e we compute |K| as a function of γ.

Let u^⊥ be u rotated by +90°. D has the boundary points −p at −ζ and p at ζ , where 2p = ∫σu^⊥ = 2 sin ζ u(0)^⊥ − 2 sin e u(γ)^⊥, i.e. p = P^⊥ with P = sin ζ u(0) − sin e u(γ). Let E₁, E₂, E₃ be the chords of the three windows; E₁−E₂+E₃ = 0 and E₁+E₂+E₃ = 2p, so E₂ = p, and the boundary points of D at s₁, s₂ are X₁ = −p+E₁ and X₂ = X₁+p.
X₁ lies on the unit circle arc through −p with centre O₁ = −p−u(−ζ), X₂ on the one through p with centre O₂ = p−u(ζ). So

  u(s₂)−u(s₁) = X₂−X₁−O₂+O₁ = u(ζ)−u(−ζ)−p = Q^⊥, Q := sin ζ u(0) + sin e u(γ),

and u(s₁)+u(s₂) is a positive multiple of Q, of length 2√(1−|Q|²/4) (0 < s₂−s₁ < π). The midpoint of X₁X₂ is M = ½(O₁+O₂)+½(u(s₁)+u(s₂)) = −cos ζ u(0) + √(1−|Q|²/4) Q/|Q|. By (9) and E₁×E₃ = E₁×(p−E₁) = E₁×p = X₁×p = M×p = M·P,

  E₁×E₃ = (sin²ζ−sin²e)√(1/|Q|²−¼) − cos ζ(sin ζ − sin e cos γ), |Q|² = sin²ζ+sin²e+2 sin ζ sin e cos γ < 4.

Integrating sin(t−s) over pairs s<t in the two intervals, ½|D| = b − ½ sin 2ζ − ½ sin 2e + 2 sin e cos ζ cos γ. Hence, with c = cos γ,

  |K| = b − sin e cos e + sin e cos ζ·c − (sin²ζ−sin²e)·√(1/(sin²ζ+sin²e+2c sin ζ sin e) − ¼).

This is strictly increasing in c. For γ′ near γ, the numbers s₁, s₂ defined by the same equations (which are smooth in γ′ as 0<|Q|<2) give again a body of the same type in 𝒞(ℓ) with the same ζ, e. Increasing |γ| slightly (in either direction if γ = 0) decreases c, and thus strictly decreases the area. So K is not a minimiser. ∎

## 8. Case (iv) is impossible

Now each window contains exactly one interval with σ = 1: K has three vertices and three unit arcs. Let 2x_i be the length of the arc in W_i, φ_i its midpoint; x_i > 0, Σx_i = b, chord length c_i = 2 sin x_i. The chords satisfy (8), so they form a triangle 𝒯, nondegenerate because φ₁<φ₂<φ₃<φ₁+π. Let A_i be the angle opposite c_i. As e₂ = e₁+e₃: A₃ = φ₂−φ₁, A₁ = φ₃−φ₂, A₂ = π−(φ₃−φ₁). The arcs being in order means

  A_i ≥ b − x_i (i=1,2,3), with equality exactly if there is no B-gap at the corresponding boundary.  (*)

So at most one equality holds, as β ≥ 2. Conversely every triple x_i > 0 near the given one with Σx_i = b and (*) gives a body in 𝒞(ℓ), with area (triangle plus three circular segments)

  S(x) = |𝒯| + b − ½Σ sin 2x_i.

**No equality.** Fix x₁ and let x₂, x₃ = q ± y, q = (x₂+x₃)/2 fixed; put ξ = cos 2y, C = cos 2q, κ = sin²x₁ − 1. Then sin²x₂+sin²x₃ = 1−Cξ, 2 sin x₂ sin x₃ = ξ−C, and if ψ = π−A₁, the cosine law reads (ξ−C)cos ψ = κ+Cξ. So
|𝒯| = (ξ−C)sin ψ = √((ξ−C)²−(κ+Cξ)²), and

  S = const − sin 2q·ξ + √( [(1−C)ξ−C−κ]·[(1+C)ξ−C+κ] ).

*On the interval from the present ξ to 1 both factors are positive:* cos ψ = (κ+Cξ)/(ξ−C) is monotone in ξ, and lies in (−1,1) at both ends; at ξ = 1 because sin x₁ < sin x₂+sin x₃ ≤ 2 sin q. The factors are (ξ−C)(1∓cos ψ).
So S is concave in ξ there. At ξ = 1 its derivative is −sin 2q + (1−C cos ψ)/sin ψ = (1−cos(ψ−2q))/sin ψ ≥ 0, with equality iff ψ = 2q, i.e. (cosine law) κ = −C², x₁ = 2q = x₂+x₃. If x₁ ≠ x₂+x₃, S is concave with positive derivative at 1, so it is strictly increasing in ξ on the whole interval, and increasing |y| slightly strictly decreases S while (*) stays strict.
If x₁ = x₂+x₃, then κ = −C², cos ψ = C for all ξ, so A₁ = π−2q and A₂+A₃ = x₂+x₃; but (*) gives A₂+A₃ ≥ 2b−x₂−x₃ = 2x₁+x₂+x₃. Contradiction. So this case is impossible.

**Exactly one equality,** say A₁ = b−x₁ = x₂+x₃ =: 𝒜. First, x₁ < x₂+x₃: otherwise c₁ is the longest side, so A₁ ≥ π/3, but A₁ = x₂+x₃ ≤ b/2 < π/4. With y = (x₂−x₃)/2, |𝒯| = 2 sin x₂ sin x₃ sin 𝒜 = (cos 2y − cos 𝒜) sin 𝒜 and ½(sin 2x₂+sin 2x₃) = sin 𝒜 cos 2y, so on the set where A₁ = b−x₁

  S = b − ½[sin 2(b−𝒜)+sin 2𝒜] = b − sin b·cos(2𝒜−b), 2𝒜−b = x₂+x₃−x₁ ∈ (0, π/2).  (14)

So S is strictly increasing in 𝒜. The cosine law gives this set as
Φ(𝒜,ξ) := sin²(b−𝒜) − 1 − cos²𝒜 + 2ξ cos 𝒜 = 0, ξ = cos 2y. Here ∂Φ/∂ξ = 2cos 𝒜 > 0 (𝒜 < b < π/2) and ∂Φ/∂𝒜 = −sin 2(b−𝒜) − 2 sin 𝒜(ξ−cos 𝒜) < 0, as 0 < b−𝒜 < π/2 and ξ−cos 𝒜 = 2 sin x₂ sin x₃ > 0.
So near the present position 𝒜 is a strictly increasing smooth function of ξ along the set. Increase |y| slightly: ξ, hence 𝒜, hence S strictly decreases; A₁ = b−x₁ is kept and the other two inequalities (*) stay strict. So K is not a minimiser. ∎

*Area of the three-arc body.* It is the case of two equalities; there the arc with half-length a and the two with half-length (b−a)/2 satisfy (14) with 𝒜 = a+(b−a)/2, 2𝒜−b = a. So its area is b − sin b cos a = b − sin b√(1−¼ sin²b) = A\*(b).

## 9. Conclusion for Theorem 2

A minimiser exists, satisfies Lemma 1, and belongs to one of the cases (i)–(iv) of Section 6; (ii)–(iv) are impossible. So every minimiser is the three-arc body, unique up to isometry, with area A\*(b). This proves Theorem 2 and Theorem 1 for even k ≥ 4. For k = 2 see Blaschke (1915), Lebesgue (1914).

## 10. Odd k

For odd k ≥ 3 let ℓ = 2π/k < π and let 𝓔 be the convex bodies with a density 0 ≤ ρ ≤ 1, ∫ρ = ℓ. Bodies with w_k ≡ 1 are in 𝓔. The lens with ρ = 1 on two opposite intervals of length π/k has w_k ≡ 1, since π ≡ π/k mod 2π/k for odd k, so the two intervals tile a period. **Claim: the lens is the only minimiser of area in 𝓔 up to isometry.**

As in Section 2 a minimiser exists, ρ ∈ {0,1} a.e., and after a translation ρ = 1 where h < λ, ρ = 0 where h > λ, with λ > 0. (Interior point: ℓ < 2π.)
*λ < 1:* suppose λ ≥ 1. If h ≤ λ everywhere then ρ = 1 a.e. (on {h=λ}, ρ = λ a.e., so this set is null or λ = 1 = ρ), contradicting ℓ < 2π. So {h>λ} has a component (s,t), of length < π as h > 0 solves h″+h = 0 there with equal end values λ > 0, and h′(t) = −κ < 0. After t, as long as h < λ,
h(t+τ) = 1+(λ−1)cos τ − κ sin τ, which is < λ for all 0 < τ ≤ π. So ρ = 1 on an interval of length π > ℓ, a contradiction. So 0 < λ < 1 and {h=λ} is null.
Every component of {h>λ} has h = λcos(θ−m)/cos e and slopes ±λtan e at its ends, and the adjacent intervals with ρ = 1 have length w with λtan e = (1−λ)tan(w/2), as h = 1−(1−λ)cos(θ−m′)/cos(w/2) on them. So starting from one component, all gaps have the same half-length e and all arcs the same length w, in alternation, finite in number n: the body is a regular n-gon with unit arcs on its sides, nw = ℓ. Closure excludes n = 1. Its area is (n segments plus the n-gon of side 2 sin(w/2))

  (n/2)(w−sin w) + (n/2)(1−cos w)cot(π/n) = ℓ/2 − f(n), f(n) = n sin(α/n) sin(β/n)/sin(π/n) = [ (1/n)cot(α/n) + (1/n)cot(β/n) ]^{-1},

with α = ℓ/2, β = π−ℓ/2. For fixed α ∈ (0,π), τ ↦ τ cot(ατ) is strictly decreasing on (0,1), so f is strictly decreasing in n ≥ 2. So n = 2, the lens, with area ℓ/2 − sin(ℓ/2) = π/k − sin(π/k). ∎

(This is a case of the known reverse isoperimetric inequality for bodies with curvature ≥ 1; see Borisenko–Drach.)

## 11. Steps most likely to be wrong, and what was checked

1. *Lemma 1, Steps 1–4 and 6:* the sign change F → −F along the loop, the passage ε → 0 at corners of D, the hexagon inequality |H| ≤ p₁×p₃, and the equality discussion which shows that K itself, not only K′, has property (6).
2. *Section 4–5:* that moving the four endpoints stays in 𝒞(ℓ) (windows are not a constraint there), and the slope bounds κ₀, κ₃ ≤ (1−λ)tan(·) at the ends of a B-gap.
3. *Section 6:* completeness of the case list, in particular that with a B-gap the only window not excluded by Lemma 3 is the opposite one.

Checks (`verify.py`, all pass). *Exact symbolic:* the hexagon identity, (13), the identity for R−L, and the auxiliary sine identities. *Floating point, sanity only, not used in the proof:* the closure and area formula of Section 7 (3000 random bodies), the lens formula of Section 6, the three-arc family of Section 8 (20000 admissible triples, none below A\*), the signs of the second variations in Section 5 (10⁵ random configurations), the bound |K| ≥ min_p(½|D| − p₁×p₃) for 40 random bodies, and a heuristic global search (iterated linear programming, 60 random starts, grids of 120–300 angles) for k = 4, 6, 8, 10,
both in 𝒞(2π/k) and in the exact constant-k-width class. Its best values are 0.123901, 0.039483, 0.017095, 0.008858 against A\* = 0.123960, 0.039476, 0.017086, 0.008853; the differences are of the size of the grid error. No other shape was found.

Run: `python verify.py` (about 15 s; needs numpy, scipy, sympy), `python verify.py --search` for the search (about 1 min). Expected last line: `ALL PASS`.

## 12. Literature searched (22 December 2026)

Web search, arXiv, Crossref, OpenAlex (including the 18 papers citing Ou–Pan), zbMATH Open, Zenodo and hexagonmath.org, for: constant k-width, k-order width, Ou–Pan, Blaschke–Lebesgue generalisations. No determination of the minimum for even k was found.
* D. Zhang, *A generalization of domains of constant width*, Beitr. Algebra Geom. 2016, [doi](https://doi.org/10.1007/s13366-015-0252-8): its abstract restates the question as posed by Ou and Pan and gives characterisations of the class.
* S. Pan, D. Zhang, Z. Chao, *A generalization of the Blaschke–Lebesgue problem to a kind of convex domains*, DCDS-B 21 (2016) 1587–1601, [doi](https://doi.org/10.3934/dcdsb.2016012): about a different function, the "biwidth" Ω_n; the abstract states a reduction to Blaschke–Lebesgue for odd n and only *a lower bound* for even n. **The full text could not be retrieved; a referee should check its relation to this question.**
* B. Bogosel, *Mixed volumes and the Blaschke–Lebesgue theorem*, [arXiv:2311.14618](https://arxiv.org/abs/2311.14618), and G. D. Chakerian, *Sets of constant width*, Pacific J. Math. 19 (1966): the use of V(K,−K) and circumscribed hexagons for k = 2, which Section 3 extends.
* A. Borisenko, K. Drach, [planar reverse isoperimetric theorem](https://www.mathnet.ru/eng/mzm9678), for Section 10.

---

## Remarks added after the review

An independent AI referee rederived every step by hand and found no error ([report](../oupan-review/REPORT.md)).
Verdict: **Theorem 1 for odd k, Theorem 1 for even k ≥ 4, and Theorem 2 (every real 0 < ℓ < π, with uniqueness) are
correct**; k = 2 is quoted from the literature. This is not human peer review, and there is no formal or interval
verification. The following is part of this document and corrects Section 11.

1. **Credit for Lemma 1 (correction).** Lemma 1 is essentially classical: the least-area body with a given width
   function is a "triarc" (M. Sholander 1952; G. D. Chakerian 1966; D. Ohmann), quoted as the "Sholander–Chakerian
   theorem" in F. Malagoli's thesis (Trieste, 2007), which should also be cited for the curvature cap. The referee did
   not read the 1952 and 1966 originals. The odd case also follows from results of Borisenko and Drach. **The new part
   is Theorem 2, and hence the case of even k ≥ 4.**
2. **The k = 4 discrepancy (correction to Section 11).** The value 0.123901 reported there, below the claimed minimum
   0.123960, is **not** a grid error of the kind stated: it comes from a quadrature sum that is not the area of the
   body the search found. That body's exact area is 0.124047, above the claimed minimum. With exact areas, the best
   grid bodies for N = 120, 240, 480, 960 have areas 0.124047, 0.124000, 0.123976, 0.123963: all above A\* and
   decreasing towards it (k = 6: 0.039570, 0.039515, 0.039485, 0.039478 against 0.039476). A continuous search over
   switch points ended at the claimed minimum in all 173 feasible runs for k = 4, 149 of 151 for k = 6 and 150 of 150
   for k = 8 (the two others were higher); for k = 3, 5 the grid search returned exactly the lens area. The sentence
   "No other shape was found" should read "no smaller area was found". The coordinating session reran the referee's
   scripts.
3. **Small points.** In Section 10 write 0 < τ < π (at λ = 1, τ = π the inequality is an equality, which is harmless).
   For the remark on the smooth class, mix in a little constant density as well as mollifying. The monotonicity lemma
   needs a reference.
4. **Consistency.** The three-arc body has w_k ≡ 1 for k = 4, 6, 8, 12 to 30 digits (referee). The two earlier notes
   of this repository agree with the claimed body, the formula, and the asymptotic 7ℓ³/192.
5. **Priority.** No earlier solution for k ≥ 3 was found (web, arXiv, Crossref, zbMATH, Zenodo, hexagonmath.org; titles
   and some citation contexts of the 18 papers citing Ou–Pan). **Open item:** the full text of S. Pan, D. Zhang and
   Z. Chao (Discrete Contin. Dyn. Syst. Ser. B 21 (2016), 1587–1601) could not be obtained; its abstract concerns
   "constant biwidth", says the odd case reduces to Blaschke–Lebesgue (false for k-width, so the notions differ at
   least for odd n) and claims only a lower bound for even n. Someone should read its definition before novelty is
   claimed.
