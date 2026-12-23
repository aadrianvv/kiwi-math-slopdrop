# Klee's problem K13 (Valentine): the answer is NO in Eⁿ for every n ≥ 27

**Verdict.** K13 DISPROVED for every n ≥ 27, under both readings of "convex set of visibility" (arbitrary convex sets, or
closed ones). The answer is yes for n = 2 (Valentine 1953). **Dimensions 3 ≤ n ≤ 26 are not settled here.**
AI-generated research draft, not peer reviewed.

**Source.** V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), problem K13, printed p. 37 of the
[retyped edition](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=41):

> Suppose X is a compact subset of Eⁿ such that each point of X lies in a unique minimal convex set of visibility. Must X
> include a point of visibility?

Klee's definitions: "a point of X is visible (in X) from the point p of X provided X contains the entire segment [x, p]"; p is
"a point of visibility of X provided each point of X is visible from p"; "a set of visibility is a subset V of X such that each
point of X is visible from some point of V"; with U_x "the family of all convex sets of visibility which contain the point x",
the problem "asks whether X must be starshaped from some point if for each point x of X there is a unique member of U_x which
contains no other member of U_x". So *minimal* means minimal in U_x.

**Theorem 1.** There is a compact set X ⊂ R²⁷ which has no point of visibility, such that for every x ∈ X the family U_x has a
least element (a member contained in all others). The same holds if only closed convex sets are admitted in U_x.

A least element is the unique minimal one, so X answers K13 negatively. For n > 27 use X ⊂ R²⁷ ⊂ Rⁿ: visibility in X and the
convex subsets of X do not change.

**Not claimed.** Nothing is claimed for 3 ≤ n ≤ 26, and 27 is not claimed to be optimal. Valentine's article could not be opened
(ams.org refused automated access), so nothing is said about his planar proof or about where it uses n = 2.

---

## 1. The set X

Put S = R³, Z = R⁶ = R³ ⊕ R³, B = closed unit ball of S, and M = Hom(S, Z) (6×3 matrices, dimension 18).
"Unit" vectors have norm 1; ‖·‖ is the operator norm. Constants: **ε = 1/100, c = 4/5, η = 1/10, m = 1 − 3ε = 0.97.**

For a unit vector u ∈ S let Π_u a = a − (u·a)u. For s ∈ B define

* ρ_u(s) = 1 − ε|Π_u s|²,
* w_u(s) = (1 − ε|s|² − ε(s·u)²) u + 2ε(s·u) s ∈ S,
* κ_u(s) = c [ s₁² − s₂² + (u₁² − u₂²)(1 − |s|²) ] ∈ R,
* K_u(s): S → Z, K_u(s)a = (−κ_u(s) a, η a).

For unit u ∈ S, ζ ∈ Z define y_{u,ζ}(s) ∈ M by

  y_{u,ζ}(s) a = (w_u(s)·a) ζ + (I − ζζᵀ) K_u(s) Π_u a.

Note y_{−u,−ζ} = y_{u,ζ}. Let

  D = conv { (s, y_{u,ζ}(s)) : s ∈ B, u, ζ unit } ⊂ S × M,  X = { (s, β, βs) : (s, β) ∈ D } ⊂ R^{3+18+6} = R²⁷.

D is the convex hull of a compact set, so D and X are compact. Write E_s = {β : (s, β) ∈ D}.

**(1.1) Visibility in X.** For (s,β), (s',β') ∈ D the segment joining the corresponding points of X lies in X iff
(β' − β)(s' − s) = 0. Indeed D is convex, and at parameter λ the third coordinate of the segment differs from the
product of the first two by λ(1−λ)(β'−β)(s'−s). We say that such pairs *see* each other, and we identify X with D.

**(1.2) Behaviour along chords.** Fix u, ζ and q ⊥ u. For s = pu + q ∈ B:
w_u(s) = (1 − ε|q|²)u + 2εp q, ρ_u(s) = 1 − ε|q|², and with G = diag(1,−1,0),
κ_u(s) = c[2p u·Gq + q·Gq + (u·Gu)(1 − |q|²)]. So **y_{u,ζ}(s) is an affine function of p, and ρ_u(s) does not depend on p**.
On the unit sphere |κ_u(s)| = c|s₁² − s₂²| ≤ c. As κ_u is affine on each chord of B parallel to u, |κ_u| ≤ c on B. Hence
‖K_u(s)‖ = (κ_u(s)² + η²)^{1/2} ≤ √0.65 < 0.81 < m.

## 2. Two lemmas

**Lemma 1.** For s ∈ B and unit u, u' ∈ S, ζ, ζ' ∈ Z: ζ·y_{u',ζ'}(s)u ≤ ρ_u(s), with equality iff (u',ζ') = ±(u,ζ).

*Proof.* Equality at ±(u,ζ): y_{u,ζ}(s)u = (w_u(s)·u)ζ = ρ_u(s)ζ. In general, replacing (u',ζ') by its negative, assume ζ·ζ' ≥ 0.
Write ζ = cos ψ ζ' + sin ψ f with f ⊥ ζ' unit, 0 ≤ ψ ≤ π/2, and u = cos θ u' + sin θ e with e ⊥ u' unit, 0 ≤ θ ≤ π.

(a) With p = s·u', q₁ = s·e, a direct expansion (using sin² = 1 − cos²) gives

  ρ_u(s) − w_{u'}(s)·u = (1 − cos θ) μ, μ = 1 − ε|s|² + ε(−p² cos θ + q₁²(1 + cos θ) − 2p q₁ sin θ).

(To expand, write ρ_u(s) = 1 − ε|s|² + ε(p cos θ + q₁ sin θ)² and w_{u'}(s)·u = (1 − ε|s|² + εp²) cos θ + 2εp q₁ sin θ.) Since
p² + 2|p q₁| ≤ 2p² + q₁² ≤ 2, we get μ ≥ 1 − 3ε = m.

(b) ζᵀ(I − ζ'ζ'ᵀ) = sin ψ fᵀ and Π_{u'}u = sin θ e, so the second part of y_{u',ζ'} contributes at most
‖K_{u'}(s)‖ sin ψ sin θ to ζ·y_{u',ζ'}(s)u. Put k = ‖K_{u'}(s)‖ < m.

Hence, using ρ_u(s) ≥ 1 − ε ≥ m,

  ρ_u(s) − ζ·y_{u',ζ'}(s)u ≥ ρ_u(s)(1 − cos ψ) + m cos ψ(1 − cos θ) − k sin ψ sin θ
   ≥ m(1 − cos ψ cos θ) − k sin ψ sin θ = m(1 − cos(ψ − θ)) + (m − k) sin ψ sin θ ≥ 0.

Equality forces ψ = θ and sin ψ sin θ = 0; as ψ ≤ π/2 this means ψ = θ = 0. ∎

**Lemma 2.** Let (s,β) ∈ D and let u ∈ S, ζ ∈ Z be unit. Then |βu| ≤ ρ_u(s). If ζ·βu = ρ_u(s), then β = y_{u,ζ}(s).

*Proof.* Write (s,β) = Σ λ_k (s_k, y_{u_k,ζ_k}(s_k)) with λ_k > 0, Σλ_k = 1. By Lemma 1 and concavity of ρ_u,
ζ·βu ≤ Σ λ_k ρ_u(s_k) ≤ ρ_u(s). Taking all ζ gives the first claim. If equality holds, then by Lemma 1
y_{u_k,ζ_k}(s_k) = y_{u,ζ}(s_k) for all k, and by strict convexity of |·|² all Π_u s_k are equal. So the s_k lie on one chord
parallel to u, and by (1.2) β = Σλ_k y_{u,ζ}(s_k) = y_{u,ζ}(s). ∎

## 3. Sets of visibility inside one fibre

For s ∈ B let U_s be the set of unit u such that the line s + Ru meets B in a point other than s (all u if |s| < 1; all u with
u·s ≠ 0 if |s| = 1). Let V_s = conv{ y_{u,ζ}(s) : u ∈ U_s, ζ unit }, regarded as a subset of the fibre {s} × E_s.

**Lemma 3.** (i) V_s is a convex set of visibility of X and has more than one point. (ii) Every convex set of visibility of X
contained in the fibre over s contains V_s.

*Proof.* A subset of a fibre which is convex in S × M is convex in X, because βs is linear in β for fixed s; and two points of the
same fibre see each other by (1.1). (i) Let (s',β') ∈ D. If s' = s, all of V_s sees it. If s' ≠ s, let u = (s'−s)/|s'−s| ∈ U_s.
By Lemma 2 and (1.2), |β'u| ≤ ρ_u(s') = ρ_u(s). The set {βu : β ∈ V_s} is convex and contains ρ_u(s)ζ for all unit ζ, hence the
ball of radius ρ_u(s). So βu = β'u for some β ∈ V_s, and (s,β) sees (s',β'). Also V_s is not a point since y_{u,ζ}(s)u = ρ_u(s)ζ
varies with ζ. (ii) Let W be such a set, u ∈ U_s, ζ unit, and pick s' ≠ s in B on s + Ru. The point (s', y_{u,ζ}(s')) sees some
(s,β) ∈ W, i.e. βu = y_{u,ζ}(s')u = ρ_u(s')ζ = ρ_u(s)ζ. By Lemma 2, β = y_{u,ζ}(s). So W contains all generators of V_s. ∎

## 4. Every convex set of visibility lies in one fibre

**Proposition 4.** If W ⊂ X is convex and is a set of visibility, then W lies in the fibre over one s ∈ B.

Suppose not. Regard W as a convex subset of D, let Q be its projection to S (convex, more than one point), H = aff Q, P the
direction space of H, d = dim P ∈ {1,2,3}. All pairs in W see each other.

**4.1 Structure.** Let T ⊂ S × M be the direction space of aff W. Differences of points of W near a relative interior point fill a
neighbourhood of 0 in T, so βσ = 0 for all (σ,β) ∈ T. If (0,δ) ∈ T and (σ,β) ∈ T, then (β + δ)σ = 0 = βσ, so δσ = 0; thus δ|_P = 0.
Consequently, for (s,β) ∈ W the restriction β|_P depends only on s, and it is the restriction to Q of an affine map
A: H → Hom(P,Z) with

  (4.a) (A(s') − A(s))(s' − s) = 0 for s, s' ∈ H.

**4.2 Q = H ∩ B.** Let s' ∈ H ∩ B, s' ∉ Q. For every β' ∈ E_{s'} the point (s',β') sees some (s,β) ∈ W, and 0 ≠ s' − s ∈ P. By (4.a)
β(s'−s) = A(s)(s'−s) = A(s')(s'−s), so β'|_P − A(s') is not injective on P. Now E_{s'} has interior points in M: otherwise some v ≠ 0 in M
has ⟨v, y_{u,ζ}(s')⟩ constant in (u,ζ); comparing ζ with −ζ gives ζᵀ v w_u(s') = 0 for all u, ζ, so v w_u(s') = 0 for all u; but the vectors
w_u(s') span S (if n were a unit vector orthogonal to all of them, w_n(s')·n = ρ_n(s') > 0 would be violated), so v = 0. The β'
for which β'|_P − A(s') is not injective form a proper algebraic subset of M (as d ≤ 3 < 6), which has no interior. Contradiction.

**4.3 The case d = 3.** Then P = S, Q = B, and β = A(s) for (s,β) ∈ W, with A: B → M affine. Let e₁, e₂ be the first two coordinate
vectors of S, and let tr₁β be the trace of the upper 3×3 block of β. Then A(±e_i) ∈ E_{±e_i} and A(e₁) + A(−e₁) = 2A(0) = A(e₂) + A(−e₂).
We show tr₁ < 0 on E_{±e₁} and tr₁ > 0 on E_{±e₂}, a contradiction. Since ±e_i are extreme points of B, E_{±e_i} is the convex hull of the
y_{u,ζ}(±e_i), so it suffices to look at these. Write ζ = (ζ',ζ''), x = u·ζ'. At s = ±e_i put κ = κ_u(s), which is c for i = 1 and −c for
i = 2. From tr Π_u = 2 and ζ'·Π_uζ' = |ζ'|² − x²,

  tr₁ y_{u,ζ}(s) = w_u(s)·ζ' − 2κ + κ(|ζ'|² − x²) − η ζ''·Π_uζ'.

Here |w_u(s)·ζ' − x| ≤ 4ε, |ζ'| ≤ 1, and |ζ''·Π_uζ'| ≤ |ζ''||ζ'| ≤ 1/2. For κ = c this is at most
x − c − cx² + η/2 + 4ε ≤ 1/(4c) − c + η/2 + 4ε = 0.3125 − 0.8 + 0.05 + 0.04 < 0. For κ = −c it is at least
x + c + cx² − η/2 − 4ε ≥ −0.3125 + 0.8 − 0.05 − 0.04 > 0. ∎ (d = 3)

**4.4 The case d ≤ 2: a necessary condition.** Now Q = H ∩ B is a chord or a disc. Let s₀ be the point of H nearest to 0. Then s₀ ⊥ P,
|s₀| < 1 and s₀ ∈ Q. Put A = A(s₀): P → Z.

*Claim.* Let u ∈ S be a unit vector, u ∉ P, and ζ ∈ Z a unit vector with ζ·Aa = w_u(s₀)·a for all a ∈ P. Then y_{u,ζ}(s₀)a = Aa for some
a ∈ P, a ≠ 0.

*Proof.* Let h_k ↓ 0 and s'_k = s₀ + h_k u ∈ B. The point (s'_k, y_{u,ζ}(s'_k)) sees some (s_k, β_k) ∈ W. As s_k ∈ H and u ∉ P, s'_k ≠ s_k.
Let v_k be the unit vector along s'_k − s_k ∈ Ru + P. Pass to a subsequence with s_k → s_*, β_k → β_*, v_k → v. Write y = y_{u,ζ}(s₀). Then
(y − β_*)v = 0 and (s_*,β_*) lies in the closure of W, which is contained in D and in which 4.1 persists.

If s_* ≠ s₀, then v is parallel to s₀ − s_* ∈ P and β_*v = Av by (4.a). So yv = Av with 0 ≠ v ∈ P.

If s_* = s₀, then β_*|_P = A. Write v = αu + τ, τ ∈ P. If α = 0 then yτ = Aτ with τ = v ≠ 0. If α ≠ 0, then β_*u = yu + (y − A)τ/α. Now
yu = ρ_u(s₀)ζ, and ζ·yτ = w_u(s₀)·τ = ζ·Aτ, so ζ·β_*u = ρ_u(s₀). By Lemma 2 β_* = y, so y|_P = A. ∎

*Consequence.* Call a unit vector u ∉ P *admissible* if there is ξ ∈ range A, |ξ| < 1, with ξ·Aa = w_u(s₀)·a for all a ∈ P. If u is admissible,
then

  (4.b) there is a_u ∈ P, a_u ≠ 0, with A a_u = K_u(s₀) Π_u a_u.

Indeed R = range A + range K_u(s₀) has dimension ≤ 2 + 3 < 6. Take a unit η₀ ⊥ R and ζ = ξ + (1 − |ξ|²)^{1/2}η₀. This is a unit vector to which the
Claim applies, giving a ∈ P \ 0 with (w_u(s₀)·a)ζ + (I − ζζᵀ)K_u(s₀)Π_u a = Aa. Since w_u(s₀)·a = ζ·Aa, this says that K_u(s₀)Π_u a − Aa is a
multiple of ζ. It lies in R, while ζ ∉ R because ζ·η₀ ≠ 0. So it is 0.

Write A = (A₁, A₂) according to Z = R³ ⊕ R³. Then (4.b) reads

  (4.c) A₁a_u = −κ_u(s₀) Π_u a_u, A₂a_u = η Π_u a_u, and Π_u a_u ≠ 0 since u ∉ P.

As s₀ ⊥ P, w_u(s₀)·a = λ_u (u·a) for a ∈ P, where λ_u = 1 − ε|s₀|² − ε(s₀·u)² ∈ [1 − 2ε, 1].

**4.5 The case d ≤ 2: contradiction.** Let ν be a unit vector orthogonal to P. Then w_ν(s₀)|_P = 0, so ν is admissible with ξ = 0.

*A = 0.* (4.c) for u = ν gives 0 = η a_ν ≠ 0. Contradiction.

*A injective.* Then every functional on P is a ↦ ξ·Aa for a unique ξ ∈ range A, depending linearly on it. So all u in some open neighbourhood O of
ν in the unit sphere are admissible (O disjoint from P).

 – d = 1, P = Ra: by (4.c) A₂a = ηΠ_u a is orthogonal to u for all u ∈ O, so A₂a = 0, contradicting ηΠ_u a ≠ 0.

 – d = 2: normalise |a_u| = 1. By (4.c) b_u := A₂a_u is non-zero, orthogonal to u, and b_u = η(a_u − (u·a_u)u). If b_u is not parallel to a_u,
then u·a_u ≠ 0, so u lies in span(a_u, b_u) and is one of the two unit vectors there orthogonal to b_u. Hence u belongs to the image of a smooth
map defined on (two copies of) the one-dimensional manifold {a ∈ P : |a| = 1, A₂a ∦ a}, which is a null set in the 2-sphere. For almost all u ∈ O therefore
b_u ∥ a_u; then u·a_u = 0, i.e. a_u spans P ∩ u^⊥, and (4.c) gives A₁a_u = −κ_u(s₀)a_u. As u runs over a set of full measure in O, the line P ∩ u^⊥
takes infinitely many values (finitely many values would confine u to finitely many great circles). A linear map P → R³ which maps three pairwise
non-parallel vectors a of the plane P to multiples of themselves is μ·(inclusion) for a scalar μ. So κ_u(s₀) = −μ for almost all, hence all, u ∈ O. But
κ_u(s₀) = c[const + (u₁² − u₂²)(1 − |s₀|²)] with |s₀| < 1, and u₁² − u₂² is not constant on an open subset of the sphere. Contradiction.

*d = 2 and rank A = 1.* Let a₀, a₁ be an orthonormal basis of P with Aa₀ = 0, z := Aa₁ ≠ 0. For small φ let u = u(φ) = cos φ ν + sin φ a₁. Then
w_u(s₀)·a₀ = 0 and w_u(s₀)·a₁ = λ_u sin φ, so u(φ) is admissible with ξ = λ_u sin φ z/|z|² for all small |φ|. Let a_u = αa₀ + βa₁. If β = 0, (4.c)
gives 0 = A₂a_u = ηαΠ_u a₀ = ηαa₀ ≠ 0, a contradiction. So we may take β = 1, and (4.c) gives

  A₂a₁ = ηΠ_u(a₁ + αa₀) = η(αa₀ + cos²φ a₁ − sin φ cos φ ν).

The a₁-component of the fixed vector A₂a₁ would be η cos²φ for all small φ. Contradiction. ∎ (Proposition 4)

## 5. End of the proof of Theorem 1

Let x ∈ X lie over s. Let M_x = conv({x} ∪ V_s), a convex subset of the fibre over s. It contains V_s, so it is a set of visibility, and M_x ∈ U_x. If
W ∈ U_x, then W lies in one fibre by Proposition 4, necessarily the fibre over s; by Lemma 3(ii) W ⊃ V_s, so W ⊃ M_x. Thus M_x is the least
element of U_x. If only closed convex sets are admitted, the same argument gives the least element conv({x} ∪ cl V_s).

If x were a point of visibility, {x} would be a convex set of visibility, and Lemma 3(ii) would give V_s ⊂ {x}, contradicting Lemma 3(i). So X
has no point of visibility. ∎

## 6. A partial positive result (closed reading, all n)

**Theorem 2.** Let X ⊂ Eⁿ be compact, and suppose that for each x the family U_x of *closed* convex sets of visibility containing x has a unique
minimal member M(x). If X is the union of countably many closed convex sets of visibility, then X has a point of visibility.

*Proof.* Let 𝒰 be the family of closed convex sets of visibility. Intersections of chains in 𝒰 are in 𝒰, since each y ∈ X sees a compact subset of each
member. By Zorn every member of U_x contains a minimal one, hence contains M(x). So:

(a) if V, V' ∈ 𝒰 have a common point x, then V ∩ V' ⊃ M(x), so V ∩ V' ∈ 𝒰. Hence two different inclusion-minimal members of 𝒰 are disjoint.

(b) If V, V' ∈ 𝒰 are disjoint and lie in one convex set C ⊂ X, then X has a point of visibility: let a hyperplane L strictly separate V and V', and let z
be the point of L on a segment [v,v'], v ∈ V, v' ∈ V'. The sets conv(V ∪ {z}), conv(V' ∪ {z}) ⊂ C belong to 𝒰 and meet only in z. By (a) {z} ∈ 𝒰.

Suppose there is no point of visibility. By (b) every member C of 𝒰 contains exactly one minimal member V(C). For a minimal V let
F_V = {x ∈ X : conv(V ∪ {x}) ⊂ X}. This set is closed. The F_V cover X (x ∈ F_V for V = V(M(x))). They are pairwise disjoint: if x ∈ F_V ∩ F_{V'}, then
M(x) ⊂ conv(V ∪ {x}) ∩ conv(V' ∪ {x}), so V(M(x)) = V = V'. If C ∈ 𝒰 then C ⊂ F_{V(C)}. So by hypothesis X is a countable union of disjoint closed sets F_V. X is
compact and connected (any member of 𝒰 is joined to every point of X by a segment), so by Sierpiński's theorem there is only one F_V. Then every point of X
sees every point of V, and V consists of points of visibility. Contradiction. ∎

So in any counterexample (closed reading) uncountably many closed convex sets of visibility are needed to cover X. This does not settle finite
unions of convex sets: a minimal set of visibility may be spread over several of the pieces.

## 7. Checks and credits

`verify.py` checks identity (a) of Lemma 1 and the affinity of κ_u exactly (sympy), the constants exactly (fractions), and Lemma 1, Lemma 2 (inequality),
the trace signs and the affinity of y_{u,ζ} on random samples in floating point. The proof does not depend on it. Expected last line:
`ALL CHECKS PASSED`.

Problem: F. A. Valentine, *Minimal sets of visibility*, Proc. AMS 4 (1953) 917–921, and V. Klee (1960). Status in the literature: G. Hansen, I. Herburt,
H. Martini, M. Moszyńska, *Starshaped sets*, Aequationes Math. 94 (2020), say of Valentine's planar result: "The analogous problems for closed sets or higher
dimensional analogues are posed as open questions." Tools used: separation of convex sets, Zorn's lemma, Sierpiński's theorem (the last two only in Section 6).

## Remarks added after the review

An independent AI referee rederived every step by hand and found **no gap; no repair is needed**
([report](../kleek13-review/REPORT.md)). Theorem 1 and Theorem 2 are each marked correct. This is not human peer
review.

1. **Caveat on the reading (not an error).** Klee (retyped edition, printed p. 37) defines "minimal" as minimal
   within the family U_x of convex sets of visibility containing x, and the theorem answers K13 in that reading. If
   "x lies in a unique minimal set" meant minimal among *all* convex sets of visibility, this X would not be a
   counterexample: in that reading the minimal sets are exactly the V_s, and they do not cover X. Klee's last
   sentence rules that reading out, but a 2020 survey describes Valentine's paper with "minimal (with respect to
   inclusion) sets of visibility", and Valentine's own definition (1953) could not be read. So the claim is "K13 as
   stated by Klee", not "Valentine's question" without qualification.
2. **Points checked.** The visibility criterion (the third coordinate of a segment differs from the product by
   λ(1−λ)(β′−β)(s′−s)); X is compact in dimension 3 + 18 + 6 = 27; V_s sees all of X and lies in every convex set of
   visibility of its fibre (Lemma 2); the least element of U_x is conv({x} ∪ V_s), not V_s, as the text says, and
   U_x is nonempty for every x, including points over the boundary; "no point of visibility" follows from Sections
   1–3 alone.
3. **Most delicate step, Proposition 4 (Sections 4.4–4.5): sound.** All cases of the limit argument are covered, the
   dimension count 2 + 3 = 5 < 6 holds, and the null-set argument needs no measurable choice. Everything rests on the
   equality cases of Lemmas 1 and 2, which the referee rederived.
4. **The referee's checks.** Exact rational arithmetic on 400 random configurations (identities and Lemma 1): all
   pass. Adversarial minima of deficit/distance²: 0.046 (Lemma 1), 0.0019 (Lemma 2). V_s sees 20,000 random points
   with defect below 10⁻¹⁵. Floating-point searches for configurations defeating (4.b) and for cross-fibre sets of
   visibility found none; the second search was incomplete (four of six cases). The coordinating session reran the
   exact checks.
5. **Optional edits (not carried out):** state the caveat of item 1; in 4.4 say that β_*|_P = A(s_*) holds by
   continuity; in Theorem 2 say X ≠ ∅ (its proof uses Sierpiński's theorem, not Baire category).
6. **Priority.** No earlier solution was found (web, arXiv, OpenAlex including works citing Valentine, Crossref,
   Zenodo); the 2020 survey says the higher-dimensional analogues "are posed as open questions". Not checked:
   Valentine 1953 (the publisher's page refused automated access), zbMATH, any lowering of 27.
