# Orthogonally supporting lunes force constant width on the sphere

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, theorem

**Source.** M. Lassak, *Width of spherical convex bodies*, Aequationes Math. 89 (2015), 555–567, p. 563
([pdf](https://link.springer.com/content/pdf/10.1007/s00010-013-0237-3.pdf#page=9)); repeated as Problem 10 of the survey
[arXiv:2012.13652v3, p. 33](https://arxiv.org/pdf/2012.13652v3#page=33):

> Problem 10. Is the contrary true? More precisely, is a convex body C ⊂ S^d of constant width provided every supporting
> hemisphere G of C determines at least one hemisphere H supporting C such that G ∩ H is a lune with the centers of G/H and
> H/G in the boundary of C?

(Problem 9 of the survey asks the same thing.)

**Definitions (same papers).** A set C ⊂ S^d is *convex* if it contains no pair of antipodes and contains the arc joining any two of
its points; a *convex body* is a closed convex set with nonempty interior. H(p) is the hemisphere with center p. A hemisphere
*supports* C if it contains C and its boundary sphere meets C. For distinct non-opposite hemispheres G, H the set G ∩ H is a
*lune*; G/H is the (d−1)-dimensional hemisphere bounding the lune and contained in bd G; the *thickness* of the lune is the
distance between the centers of G/H and H/G. If both centers belong to C, the lune is an *orthogonally supporting lune* of C.
The *width* of C determined by a supporting hemisphere K is the minimum thickness of a lune K ∩ K* over supporting hemispheres
K* ≠ K, and the thickness Δ(C) is the minimum width. C is of *constant width* if the width is the same for every supporting K.

**Verdict: SOLVED, the answer is yes** (subject to refereeing).

> **Theorem.** Let d ≥ 2 and let C ⊂ S^d be a convex body such that for every supporting hemisphere G of C there is a
> hemisphere H supporting C such that both centers of the lune G ∩ H lie in C. Then C is of constant width.

There is no smoothness, dimension or thickness restriction. The proof is self-contained apart from standard facts on convex
functions and functions of bounded variation (Alexandrov's theorem; gradients of convex functions are BV; slicing of BV
functions). It does not rely on the earlier note
`research/major-open-problems-2026-12-16/geometry/lassak-orthogonally-supporting-lunes-converse.md`; Sections 1 and 2 rewrite and
recheck that note's dual formulation and its argument for thickness below π/2.

**Not claimed:** anything about d = 1, other geometries, or weaker hypotheses (for instance the condition for almost every G only).
The analogous Euclidean statement is false (a box). Positive curvature enters in Lemma 2.

**Conventions.** A dot is the scalar product of R^{d+1}, |·| the Euclidean norm, d(·,·) the spherical distance. The same letter
denotes a convex body in S^d and the closed convex cone it spans in R^{d+1}.

## 1. Dual formulation

A closed convex set without antipodes lies in an open hemisphere. So D := {p ∈ S^d : p·x ≥ 0 for all x ∈ C} is again a convex
body, and C is its polar in the same sense. H(p) supports C iff p ∈ ∂D. For p ∈ ∂D let N_p = {n ∈ C : n·p = 0}, the nonempty compact
set of inward unit normals of D at p; it spans a convex cone. A boundary point p is *smooth* if N_p is a single point.

For distinct p, q ∈ ∂D (never antipodal) let s = d(p,q) ∈ (0,π), a = cos s, b = sin s, and

    n = (q − a p)/b,   m = (p − a q)/b,   so that   q = a p + b n,   p = a q + b m.                (1)

The centers of the hemispheres bounding H(p) ∩ H(q) are n (in bd H(p)) and m (in bd H(q)). Since n·m = −a, the thickness of the
lune is π − s. Call (p,q) a **pair of length s**, and q a **partner** of p, if n, m ∈ C; then n ∈ N_p and m ∈ N_q. The hypothesis of the
Theorem says exactly: **every p ∈ ∂D has a partner.**

*(1a) Lengths of pairs are bounded away from 0 and π.* From π, because D is compact without antipodes. If D contains a ball B(z,r),
then x·z ≥ sin r for all x ∈ C, while n + m = (1−a)(p+q)/b has norm 2 sin(s/2). So 2 sin(s/2) ≥ (n+m)·z ≥ 2 sin r.

*(1b) Compactness.* Hence the set of all pairs is compact.

*(1c) Diametral pairs are pairs.* Let d(p,q) = σ := diam D and z ∈ D. Along the arc from p to z the function q·p(t) has a minimum at
p, which gives q·z − (p·z)(p·q) ≥ 0, i.e. n·z ≥ 0. So n ∈ C, and similarly m ∈ C.

*(1d) Width.* Let F(p) = max_{x∈D} d(p,x). The maximum is attained on ∂D, since an interior point of D at which p·x has a local minimum
would be −p. The width of C determined by H(p) is the minimum of π − d(p,q) over q ∈ ∂D, q ≠ p, that is π − F(p). So

    C is of constant width if and only if F is constant on ∂D.

## 2. The case diam D > π/2

By (1c) some pair has a < 0.

*If p has a partner q₁ with a₁ = p·q₁ < 0, then every partner q₂ of p has a₂ = p·q₂ < 0.* Suppose a₂ ≥ 0. The normal at p coming from
q₁ gives (q₁ − a₁p)·q₂ ≥ 0, i.e. q₁·q₂ ≥ a₁a₂. The normal at q₂ coming from p gives (p − a₂q₂)·q₁ ≥ 0, i.e. a₁ ≥ a₂(q₁·q₂). If a₂ = 0, the
latter says a₁ ≥ 0, false. If a₂ > 0, then a₁/a₂ ≥ q₁·q₂ ≥ a₁a₂; dividing by a₁ < 0 gives 1/a₂ ≤ a₂, so a₂ ≥ 1, false.

So the set 𝓛 ⊂ ∂D of points having a partner with a < 0 is the complement of the set of points having a partner with a ≥ 0, which is
closed. Thus 𝓛 is open, and nonempty. For p ∈ 𝓛 and any partner q, m·z ≥ 0 gives p·z ≥ a(q·z) ≥ a for z ∈ D, so d(p,q) = F(p).

F is 1-Lipschitz. Let p(t) be a Lipschitz path in 𝓛, let p and F∘p be differentiable at t₀, and fix a partner q of p(t₀), with normal n at
p(t₀). Then d(p(t),q) ≤ F(p(t)) with equality at t₀, so the derivatives agree. But q·p' = a p·p' + b n·p' = 0 at t₀, because |p| = 1 and
n·p(t) ≥ 0 has a minimum at t₀. So F∘p is constant, and F is locally constant on 𝓛 (∂D is a Lipschitz manifold). Let s₀ > π/2 be a value
of F on 𝓛. The set {p : p has a partner at distance s₀} is closed by (1b), and it equals {p ∈ 𝓛 : F(p) = s₀}, which is open. As ∂D is
connected (d ≥ 2), F ≡ s₀, which proves the Theorem in this case.

**From now on σ = diam D ≤ π/2.** So all pairs have a ∈ [0,1), all scalar products of points of D are ≥ 0, and D ⊂ C.

## 3. Two estimates for pairs

**Lemma 1.** There is K = K(D) such that for any pairs (x,z), (x',z') with a = x·z, a' = x'·z' and normals n, n' at x, x' from (1):

(i) |a' − a| ≤ |x'−x|² + |z'−z|²; (ii) |z' − z| ≤ K(|x'−x| + |n'−n|); (iii) (x'−x)·(z'−z) ≤ ½(a+a')|z'−z|².

*Proof.* Let δ = x'−x and W = z'−z, so δ·x = −|δ|²/2 and W·z = −|W|²/2.

(i) From (z − a x)·x' ≥ 0 we get z·δ ≥ a x·δ = −a|δ|²/2, and in the same way x·W ≥ −a|W|²/2. So
a' − a = z·δ + x·W + δ·W ≥ −(|δ|² + |W|²). Interchange the pairs for the other bound.

(iii) From (x − a z)·z' ≥ 0: x·W ≥ −a|W|²/2. From (x' − a'z')·z ≥ 0: a' − x'·W = x'·z ≥ a'(1 − |W|²/2), so x'·W ≤ a'|W|²/2. Subtract.

(ii) Let s ≤ s' be the lengths (otherwise interchange the pairs), and m = (x − a z)/b = b x − a n ∈ C. Then
0 ≤ m·z' = m·(cos s' x' + sin s' n') ≤ m·(cos s' x + sin s' n) + |δ| + |n'−n| = sin(s − s') + |δ| + |n'−n|. As 0 ≤ s'−s < π/2,
this gives |s'−s| ≤ (π/2)(|δ| + |n'−n|). Insert this in z = cos s x + sin s n. ∎

**Normal points.** ∂D is locally the graph of a convex function, so by Alexandrov's theorem almost every x ∈ ∂D is a *normal point*:
x is smooth with normal n, and there is a symmetric S = S_x ≥ 0 on T = {x, n}^⊥ such that for smooth points x' → x of ∂D
n(x') = n − S v + o(|v|), where v is the projection of x' − x to T (and x' − x = v + O(|v|²)). For a ball with center z and radius s,
S = cot s · I.

A smooth point x has only one partner: it is cos s x + sin s n with n the only normal, and s is unique by the inequality in the proof of
Lemma 1(ii) with δ = 0, n' = n.

**Lemma 2.** Let x be a normal point of ∂D and z its partner, of length s ≤ π/2. Then S_x ≥ cot s · I.

*Proof.* Smooth points have full measure, so for each unit u ∈ T there are smooth x' → x with v/|v| → u. Let z' be the partner of x'.
Then W = z'−z = O(|v|) by Lemma 1(ii), a'−a = O(|v|²) and b'−b = O(|v|²) by (i), and

    W = a'x' + b'n' − a x − b n = (a − bS)v + o(|v|).

Put Λ = a − bS. Lemma 1(iii) gives u·Λu ≤ a|Λu|² for all unit u ∈ T. For an eigenvalue λ of Λ this says λ ≤ aλ². Also λ ≤ a, since
S ≥ 0. If λ > 0, then 1 ≤ aλ ≤ a² < 1, a contradiction. So Λ ≤ 0, i.e. S ≥ a/b. ∎

(In the Euclidean analogue a is replaced by 1, and the value λ = 1, a flat piece, survives.)

**Corollary 3.** Let x be a normal point of ∂D with normal m, and let n₁ ∈ C with n₁·x > 0. Then S_x ≥ −(n₁·m)/(n₁·x) · I.

*Proof.* The partner cos s x + sin s m is in D, so its product with n₁ is ≥ 0, i.e. cot s ≥ −(n₁·m)/(n₁·x). ∎

This lower bound is *linear in the normal m*. That is what lets the regularization in the next section work.

## 4. Main lemma

Let p ∈ ∂D with F(p) < π/2; equivalently p·x > 0 for all x ∈ D; equivalently p ∈ int C. Let n₀, g₀ be orthonormal vectors in p^⊥,
n(φ) = cos φ n₀ + sin φ g₀, g(φ) = n'(φ) = −sin φ n₀ + cos φ g₀, and

    h(φ) = max_{x∈D} (n(φ)·x)/(p·x) = min{h : h p − n(φ) ∈ C},     M(φ) := h(φ)p − n(φ) ∈ ∂C.          (2)

(So arctan h(φ) measures how far D extends from p in the direction n(φ).) A *contact point* at φ is an x ∈ D with M(φ)·x = 0.

**Lemma 4.** Let J be a compact interval of positive length on which h > 0. Suppose that for each φ ∈ J there is c(φ) ≥ 0 with
n(φ) + c(φ)p ∈ C and c(φ)h(φ) < 1. Then h is C^{1,1} in a neighborhood of J, and at each φ ∈ J where h' is differentiable

    h'' + h ≤ (1 + h'²/h²) · (h + c)/(1 − c h).                                                          (3)

*In particular, if c ≡ 0 on J, that is if n(φ) ∈ N_p for all φ ∈ J, then (log h)'' ≤ 0 almost everywhere on J.*

The last sentence follows from (3) and (log h)'' = h''/h − h'²/h². For the proof fix φ₀ ∈ J, c = c(φ₀) and n₁ = n(φ₀) + c p ∈ C.

*Step 1: coordinates.* Fix e ∈ int D. For Y ∈ e^⊥ ≅ R^d let f(Y) = min{t : Y + t e ∈ D}, with D as a cone. Then f is finite, convex and
positively homogeneous, D = {Y + te : t ≥ f(Y)}, and f(Y) = max_{v∈Q} v·Y is the support function of the convex body
Q = {v ∈ e^⊥ : e − v ∈ C}. Every nonzero M in the cone C has M·e > 0, so C is the cone over e − Q. Put X(Y) = Y + f(Y)e, a point
of the boundary of the cone D. If f is differentiable at Y ≠ 0 and v = ∇f(Y), then the only normal of D at X(Y) is e − v, up to a
positive factor, and (e − v)·X(Y) = 0.

*Step 2: curvature in these coordinates.* Let f be twice differentiable at Y ≠ 0 (almost every Y). Put M̂ = e − v, X = X(Y),
x = X/|X|, m = M̂/|M̂|. Moving Y in a direction η ∈ e^⊥ gives X' = η + (v·η)e and M̂' = −D²f(Y)η, and
M̂·X = M̂·X' = M̂'·X = 0. Hence, with ξ the projection of X' to x^⊥,

    η·D²f(Y)η = −M̂'·X' = (|M̂|/|X|) ξ·S_x ξ.                                                            (4)

Moreover |ξ| is at least the length of the projection of X' to {e, X}^⊥ = {e, Y}^⊥, which is |η_⊥|, where η_⊥ is the component of η
orthogonal to Y. So, by Corollary 3 and S_x ≥ 0, wherever n₁·X(Y) > 0,

    D²f(Y) ≥ ℓ(Y, ∇f(Y)) Π_Y,     ℓ(Y,v) := −n₁·(e − v)/(n₁·X(Y)),                                       (5)

where Π_Y is the orthogonal projection of e^⊥ onto Y^⊥ ∩ e^⊥. (Where ℓ < 0, (5) follows from D²f ≥ 0.) The function ℓ is continuous
in Y on the open cone 𝒱 = {Y ≠ 0 : n₁·X(Y) > 0} and **affine in v**. The distributional Hessian of a convex function is the a.e. Hessian
plus a nonnegative singular part, so (5) also holds on 𝒱 as an inequality of matrix-valued measures.

*Step 3: regularization.* Let ρ_δ be smooth probability densities on SO(e^⊥) supported in the δ-neighborhood of the identity, and
f_δ(Y) = ∫ f(R^{-1}Y)ρ_δ(R)dR. Then f_δ is convex, positively homogeneous and smooth away from 0. It is the support function of a convex
body Q_δ, and Q_δ → Q. For a.e. Y, ∇f_δ(Y) = ∫ R∇f(R^{-1}Y)ρ_δ(R)dR. By (5), the Hessian measure of f∘R^{-1}, which is
R(D²f∘R^{-1})R^T, is at least ℓ(R^{-1}Y, ∇f(R^{-1}Y))Π_Y. Since |∇f| ≤ max_Q|v|, and ℓ is continuous in Y and affine in v,

    ℓ(R^{-1}Y, ∇f(R^{-1}Y)) = ℓ(Y, R∇f(R^{-1}Y)) + o(1),   uniformly for |R − I| ≤ δ → 0

and Y in the set 𝒱' = {tY : t > 0, Y ∈ 𝒱₁}, where 𝒱₁ is a compact set of unit vectors in 𝒱 (use the homogeneity ℓ(tY,v) = ℓ(Y,v)/t and
take |Y| near 1). Averaging over R, and using that ℓ is affine in v, we get for unit vectors Y ∈ 𝒱₁

    D²f_δ(Y) ≥ (ℓ(Y, ∇f_δ(Y)) − ω(δ)) Π_Y,     ω(δ) → 0.                                                 (6)

(First almost everywhere on a slightly larger open set, then everywhere, as both sides are continuous.)

Let C_δ be the cone over e − Q_δ, let D_δ = {Y + te : t ≥ f_δ(Y)} be its polar cone, h_δ(φ) = min{h : h p − n(φ) ∈ C_δ} and
M_δ = h_δ p − n. For small δ we have p ∈ int C_δ, and h_δ → h uniformly.

*Step 4: smoothness of h_δ near φ₀.* Let X ≠ 0 be a contact vector of D at φ₀, i.e. X ∈ D, X·M(φ₀) = 0. Then n(φ₀)·X = h(φ₀)p·X, so
n₁·X = (h(φ₀)+c)p·X > 0. Also n₁·M(φ₀) = c h(φ₀) − 1 < 0.

Let X_δ = Y + f_δ(Y)e, |Y| = 1, be a contact vector of D_δ at φ, i.e. X_δ·M_δ(φ) = 0. (Every contact vector is a multiple of such a vector,
since M_δ·e > 0.) As δ → 0 and φ → φ₀, its limit points are contact vectors of D at φ₀. Since f_δ is differentiable,
M_δ(φ) = μ(e − v) with v = ∇f_δ(Y) and μ = M_δ·e > 0, and

    ℓ(Y,v) = −n₁·M_δ(φ)/(μ n₁·X(Y)).

By compactness there are r, δ₀, κ > 0 and a compact 𝒱₁ as above such that for |φ−φ₀| ≤ r, δ ≤ δ₀ and all such X_δ:
Y lies in the interior of 𝒱₁ relative to the unit sphere, p·X_δ ≥ κ, ℓ(Y,v) ≥ κ, and by (6) D²f_δ(Y) ≥ (κ/2)Π_Y. So ∇f_δ, restricted to the unit sphere of e^⊥, is an
immersion near Y. Its image near v is a smooth hypersurface contained in ∂Q_δ, hence equal to ∂Q_δ near v (invariance of domain).
So ∂C_δ is a smooth hypersurface near M_δ(φ), with normal X_δ, and X_δ·p > 0. By the implicit function theorem h_δ is smooth for
|φ−φ₀| < r, and so are Y(φ), X_δ(φ), v(φ), μ(φ).

*Step 5: the second derivative.* Write h, M, X for h_δ, M_δ, X_δ for the moment. We have M' = h'p − g and M'' = h''p + n. From
X·M = 0 and X·M' = 0 (X is normal to ∂C_δ along the curve M) we get X'·M = 0 and

    0 = (X·M')' = X'·M' + h'' p·X + n·X = X'·M' + (h'' + h) p·X,

because n·X = h p·X. As M = μ(e − v), M' = (μ'/μ)M − μv', so X'·M' = −μ X'·v' = −μ Y'·v'. Therefore

    h'' + h = μ (Y'·v')/(p·X),     v' = D²f_δ(Y)Y',   Y' ⊥ Y,   v' ⊥ Y.

By (6), 0 ≤ Y'·v' ≤ |v'|²/(ℓ(Y,v) − ω(δ)). With λ = μ'/μ = (e·M')/(e·M) we have μv' = λM − M'. Using the formula for ℓ(Y,v) in Step 4,

    0 ≤ h_δ'' + h_δ ≤ (1 + o(1)) |M_δ' − λM_δ|² · (n₁·X(Y)) / ((−n₁·M_δ)(p·X_δ)),     o(1) → 0 as δ → 0.     (7)

First consequence: h_δ and h_δ' = (g·X_δ)/(p·X_δ) are uniformly bounded for |φ−φ₀| < r and small δ, hence so is the right side of (7), and
so is h_δ''. So h is C^{1,1} near φ₀ and h_δ → h in C¹ there. As J is compact, this gives the first claim of the lemma.

Second consequence: −n₁·M_δ(φ) = cos(φ−φ₀) − c h_δ(φ), and n₁·X_δ = n(φ)·X_δ + c p·X_δ + O(|φ−φ₀|) = (h_δ + c)p·X_δ + O(|φ−φ₀|), and
X(Y) − X_δ = (f − f_δ)(Y)e → 0 uniformly. Letting δ → 0 in (7), for every ε > 0 there is r' > 0 with

    h'' + h ≤ |M' − λ_e M|² (h + c)/(1 − c h) + ε   for a.e. φ with |φ−φ₀| < r',
    λ_e(φ) = (e·M'(φ))/(e·M(φ)),   c = c(φ₀).

The first term on the right is continuous in φ, since h ∈ C¹. If h' is differentiable at φ₀, integrate over (φ₀, φ₀+τ), divide by τ, let
τ → 0 and then ε → 0 (at the right endpoint of J use (φ₀−τ, φ₀)):

    h''(φ₀) + h(φ₀) ≤ |M'(φ₀) − λ_e(φ₀) M(φ₀)|² (h(φ₀) + c)/(1 − c h(φ₀)).

This holds for every e ∈ int D. Let e → p, which is possible since p ∈ D is a limit of interior points of D. Then
λ_e → (p·M')/(p·M) = h'/h, and |M' − (h'/h)M|² = |−g + (h'/h)n|² = 1 + h'²/h². This is (3). ∎

**Remark 5.** If x ∈ D is a contact point at φ and h is differentiable at φ, then ψ ↦ M(ψ)·x ≥ 0 has a minimum at φ, so
h'(φ) = (g(φ)·x)/(p·x).

## 5. If F(p) < π/2, all partners of p are at the same distance

Let q₀, q₁ be partners of p, of lengths s₀, s₁ < π/2, and let n₀, ν ∈ N_p be the corresponding normals at p. If n₀ = ν, then s₀ = s₁ by the
inequality in the proof of Lemma 1(ii). Otherwise let L ∈ (0,π) be the angle between n₀ and ν, and let n(φ), 0 ≤ φ ≤ L, be the arc from n₀
to ν. N_p spans a convex cone, so n(φ) ∈ N_p for these φ. Also h > 0, because n(φ)·x > 0 for x ∈ int D. So Lemma 4 applies with
J = [0,L] and c ≡ 0.

At φ = 0 we have q₀ = cos s₀ p + sin s₀ n₀, and m₀ = sin s₀ p − cos s₀ n₀ ∈ C with m₀·q₀ = 0. So h(0) = tan s₀, q₀ is a contact point, and
h'(0) = (g(0)·q₀)/(p·q₀) = 0 by Remark 5. In the same way h(L) = tan s₁ and h'(L) = 0. The function log h is C^{1,1} with
(log h)'' ≤ 0 a.e. on [0,L], and its derivative vanishes at both ends. So it is constant, and s₀ = s₁. ∎

Let U = {p ∈ ∂D : F(p) < π/2}, which is open in ∂D, and E = ∂D \ U = {p : F(p) = π/2}. For p ∈ U let s(p) < π/2 be the common length
of all pairs (p,q). By (1b), s is continuous on U.

## 6. s is locally constant on U

Near a point of U represent ∂D, in a gnomonic chart, as the graph of a convex Lipschitz function G over a ball B ⊂ R^{d−1}, inside U. Let
p(y) be the boundary point over y and A(y) = cos s(p(y)), a continuous function on B. The point p(y) is smooth iff G is differentiable at y, and
then its normal is a smooth function of (y, G(y), ∇G(y)). By Lemma 1(i),(ii), for y, y' ∈ B at which G is differentiable,

    |A(y) − A(y')| ≤ K'(|y−y'|² + |∇G(y) − ∇G(y')|²).                                                    (8)

∇G is in BV_loc(B). So on almost every line parallel to a coordinate axis, G is differentiable at almost every point of the line in B, and there
∇G coincides a.e. with a one-variable function w of locally bounded variation. Let [α,β] be a compact interval of such a line inside B, and
0 < η < 1. Choose α = t₀ < … < t_N = β with t_i − t_{i−1} < η and such that w has oscillation less than η on each open interval
(t_{i−1},t_i). In each of them choose points u_i < u_i' at which G is differentiable with ∇G = w. By (8),

    Σ_i |A(u_i) − A(u_i')| ≤ K'(η(β−α) + η Var(w)).

With N fixed, u_i and u_i' can be taken so close to t_{i−1} and t_i that, by continuity of A, the remaining differences |A(α) − A(u₁)|,
|A(u_i') − A(u_{i+1})| and |A(u_N') − A(β)| add up to less than η. So |A(α) − A(β)| ≤ const·η, and η → 0 gives A(α) = A(β). Thus A is constant on
almost every axis-parallel segment in B, by continuity on every such segment, and so A is locally constant in B. ∎

## 7. s tends to π/2 at E

**Claim 6.** If p_i ∈ U and p_i → p₀ ∈ E, then s(p_i) → π/2.

*Proof.* Otherwise pass to a subsequence with s_i = s(p_i) → s' < π/2. Let q_i be partners of p_i and n_i ∈ N_{p_i} the normals. By (1b) we may
assume (p_i,q_i) → (p₀,q₀), a pair with a' = cos s' > 0, and n_i → n_* = (q₀ − a'p₀)/sin s'. Pick z ∈ D with z·p₀ = 0. The normal at q₀ gives
(p₀ − a'q₀)·z ≥ 0, so q₀·z ≤ 0, so q₀·z = 0, and then n_*·z = 0.

Write z = ζ_p p_i + ζ_n n_i + ζ_g g_i with g_i a unit vector orthogonal to p_i and n_i, and ζ_g ≥ 0. Then ζ_p = z·p_i > 0 since p_i ∈ U,
ζ_n = z·n_i ≥ 0 since n_i ∈ C, and ζ_p → 0, ζ_n → 0, ζ_g → 1. Use the notation of Section 4 for p = p_i, with n_i, g_i in the roles of n₀, g₀,
and 0 ≤ φ ≤ π/4. For i large:

* n(φ) + c(φ)p_i = (cos φ − sin φ ζ_n/ζ_g) n_i + (sin φ/ζ_g) z ∈ C, where c(φ) = sin φ ζ_p/ζ_g ∈ [0, 2ζ_p]. (Here z ∈ D ⊂ C, and both
  coefficients are ≥ 0.)
* h(φ) ≥ (n(φ)·q_i)/(p_i·q_i) = tan s_i cos φ ≥ ½ tan s_i > 0.
* h(0) = tan s_i, and h'(0) = 0 once h is known to be differentiable at 0, as in Section 5.
* h(π/4) ≥ (n(π/4)·z)/(p_i·z) ≥ ζ_g/(√2 ζ_p) → ∞.

By (1a) and s' < π/2 the numbers T_i = tan s_i lie in a fixed compact subset of (0,∞). Let φ* ∈ (0, π/4] be the largest number such that
h ≤ 2T_i on [0,φ*]. On J = [0,φ*] we have c h ≤ 4ζ_pT_i < ½ for i large, so Lemma 4 applies. With l = log h, (3) gives a.e. on J

    l'' = h''/h − l'² ≤ (1 + l'²)[ (1 + c/h)/(1 − c h) − 1 ] = (1 + l'²) c(h + 1/h)/(1 − c h) ≤ K₀ζ_p (1 + l'²),

with K₀ independent of i. As l' is Lipschitz and l'(0) = 0, arctan l' ≤ K₀ζ_pφ on J. So l ≤ log T_i + o(1) on J as i → ∞, and h < 2T_i on J
for i large. By the choice of φ* this forces φ* = π/4, and h(π/4) < 2T_i. That contradicts the last item for i large. ∎

## 8. End of the proof

Let σ ≤ π/2. If U = ∅, then F ≡ π/2 and we are done by (1d). Let U ≠ ∅ and let V be a connected component of U. ∂D is connected (d ≥ 2) and locally
connected, so V is open, and s ≡ s₀ < π/2 on V by Section 6. If V ≠ ∂D, there is a point p₀ ∈ ∂D in the closure of V but not in V. It
is not in U, since components of U are open. So p₀ ∈ E, which contradicts Claim 6. Hence V = U = ∂D, and every pair has
length s₀. By (1c) a diametral pair is a pair, so s₀ = σ. Every p ∈ ∂D has a partner at distance σ, so F ≡ σ, and by (1d) C is of constant
width π − σ. ∎

## 9. Consequences in the source

Together with the known converse (Claim 21 of the survey): *a convex body C ⊂ S^d, d ≥ 2, is of constant width if and only if every supporting
hemisphere of C belongs to an orthogonally supporting lune of C.* The survey (p. 43 of the preprint) notes that a positive answer to Problem 10 makes the
notion of constant width of Chakerian and Groemer on S² equivalent to Lassak's.

## 10. What to check first, and what was checked

Steps most likely to hide an error:

1. **Section 4, Steps 2 and 3**: inequality (5) as an inequality of measures, and its stability under averaging over rotations. This uses that
   the lower curvature bound is affine in the normal vector, that Π_Y does not depend on v, and that the singular part of D²f is nonnegative.
2. **Lemma 2**: the argument λ ≤ aλ², λ ≤ a < 1 ⇒ λ ≤ 0. Only x is assumed to be a normal point; z may be a singular point of ∂D.
3. **Section 4, Step 5**: the formula for h'' + h and the limit e → p, which produces exactly the factor 1 + h'²/h² and hence log-concavity.
4. **Section 7**: use of Lemma 4 with the perturbed vector n(φ) + c p, and the continuation argument for φ*.

`check_formulas.py` tests, on 200 random smooth cones in R⁴: the formula h'' + h = μ Y'·v'/(p·X) with μv' = λM − M' (relative error about
5·10⁻⁷ against finite differences), identity (4) (about 4·10⁻⁹), and |ξ| ≥ |η_⊥|. It also tests inequality (3) itself, with the least
admissible c, on 250 random arcs for caps and spherical Reuleaux triangles in S²: it holds in every sample, with near equality in some (largest
relative value of left minus right side −6·10⁻⁶). These floating-point checks are not part of the proof. Command: `python check_formulas.py` (needs numpy and scipy).

Consistency with known examples, by hand: for spherical Reuleaux polygons h is constant on the normal arc at each vertex, with equality in
Lemma 2 on the sides; for self-polar polytopes U = ∅; the Euclidean box, for which the analogous statement fails, has flat faces, which
is the case λ = 1 that Lemma 2 excludes on the sphere.

## 11. Literature search (22 December 2026)

Searched: the web (wording of the problem, "orthogonally supporting lune", constant width on the sphere, with 2025 and 2026); arXiv listings
("constant width" with "spherical", Lassak with "lune"); hexagonmath.org (constant width, spherical convex, lune, Lassak, supporting hemisphere,
double normal); Zenodo since June 2025 (Lassak, constant width, spherical convex, double normal). No solution of Problem 10 was found. The closest
published result is Han and Wu, [arXiv:1905.09098](https://arxiv.org/abs/1905.09098), on the equivalence of constant diameter and constant width; there
every boundary point is assumed to have a point at the *global* diameter, which is what has to be proved here. MathSciNet, zbMATH and citation
indexes were not searched.

## 12. Remarks added after the review

An independent AI referee rederived every step by hand and found no gap ([report](../lassak-review/REPORT.md)). The
coordinating session also read Sections 0–8 and rederived the dual formulation, Section 2, Lemmas 1–2, the
second-derivative formula with the limit e → p, and Sections 5–8, finding no error. This is not human peer review. The
referee's remarks, which are part of this document:

- **Statement.** Problem 10 is quoted verbatim from the sources, and Lassak's definitions of width and constant width are
  used exactly; the proof ends with F constant on ∂D, which is Lassak's own definition, so no theorem on constant
  diameter is needed.
- **Exposition, Section 4.** Twice differentiability of f at Y gives a normal point X(Y)/|X(Y)| in the sense of Section 3.
  f_δ is smooth away from 0 because SO(e^⊥) acts transitively on the unit sphere of e^⊥. The hypothesis on pairs does
  **not** survive the averaging and is not used after it: only inequality (5) survives, because its bound is affine in the
  gradient. At contact vectors Y ≠ 0. Lemma 4 gives differentiability of h at the ends of J, which Sections 5 and 7 use.
- **To cite.** B. V. Dekster, *Double normals characterize bodies of constant width in Riemannian manifolds* (1993), item
  [19] of Lassak's survey, and Dekster–Wegner, J. Geom. 56 (1996), 25–33. By its title the 1993 paper is the closest
  earlier result. Neither the referee nor the author could read it. The referee expects that it assumes that *every*
  normal of the body is a double normal, which is stronger than Lassak's hypothesis (the two coincide only for strictly
  convex C, a case the earlier note in this repository already covered); the survey cites that paper and still lists
  Problem 10 as open. This is an inference, not verified: **someone should read both papers before novelty is claimed.**
- **Tests by the referee** (floating point, evidence only; `test_lemma4.py` in the review folder): log-concavity of h on
  intersections of balls satisfying the curvature bound, 1194 samples in S² and 1056 in S³, with a control in which the
  bound is violated and the test detects it; inequality (3) in 180 samples; a spherical Reuleaux tetrahedron, which has
  edge points with no partner, so the hypothesis fails there, as the theorem requires. Bodies of revolution cannot give
  a counterexample, since their section in S² inherits the hypothesis.
- **Euclidean box.** The proof breaks where it should: Lemma 2 fails, and h is not differentiable at the ends of the
  normal arc.
- Not checked numerically: Section 7 and thickness exactly π/2 (by hand only). Not searched: MathSciNet, zbMATH, Google
  Scholar.
- **Added by the coordinating session: what Lassak's survey itself says about Dekster's work** (arXiv:2012.13652v3,
  pp. 33 and 43, read from the PDF). The survey states Problems 9 and 10 as open and, on p. 43, describes Dekster's notion
  from his 1995 paper: C is of constant width w "if for any p ∈ bd(W) and any normal m to C at p ... there exists an arc
  pq of length w having the direction −m such that pq ⊂ C but C does not contain any longer arc". It then uses
  "His Theorem 2 from [19]" (the 1993 paper) to show that, for diameter at most π/2, the two notions of constant width
  coincide. So in the survey's account Dekster's hypothesis is that *every* normal chord has the *same* length w, which is
  much stronger than the hypothesis of Problem 10 (one orthogonally supporting lune per supporting hemisphere, with no
  assumption on its thickness). This supports the referee's inference, but the 1993 paper itself (in particular any
  theorem there of the form "every normal is a double normal implies constant width", which would cover strictly convex C,
  a case already in the earlier note) is still unread. The same page notes that a positive answer to Problem 10 makes
  the notion of Chakerian and Groemer (1983) on S² equivalent to Lassak's.
