# Slabs that do not determine an origin-symmetric convex body (Ryabogin–Yaskin–Zvavitch, Question 9)

**AI-generated research draft, 23 December 2026. Not peer reviewed.**

**Verdict.** Question 9 asks for one statement for all n and all i. **That statement is false: the answer is NO for
n = 2, i = 1** (perimeters of K ∩ strip), for every t > 0. Theorem 1 gives two different origin-symmetric convex bodies
in the plane. L can be a rotation of K, and there are also non-congruent pairs. **The volume case i = n is NOT settled here**, in any dimension. For
n = i = 2 there is a partial uniqueness theorem (Theorem 2). For n = i = 3 there is only the linear analysis at the ball
(Proposition 3).

**Source.** D. Ryabogin, V. Yaskin, A. Zvavitch, [survey, p. 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=6):

> **Question 9.** Let K and L be origin-symmetric convex bodies in Rⁿ that contain the Euclidean ball of radius t in their
> interiors. Suppose that for some i (1 ≤ i ≤ n) V_i(K ∩ S_t(ξ)) = V_i(L ∩ S_t(ξ)), ∀ξ ∈ S^{n−1}. Is it true that K = L?

Here S_t(ξ) = {x : |⟨x,ξ⟩| ≤ t} and V_i is the i-th intrinsic volume. The same question is Question 2.6 of Ryabogin and
Yaskin, [arXiv:1201.0544](https://arxiv.org/abs/1201.0544). For a planar body V₁ is half the perimeter and V₂ is the area.

**Theorem 1.** For every t > 0 there are origin-symmetric convex bodies K ≠ L in R², with C² boundaries of positive
curvature, containing the disc of radius t in their interiors, such that K ∩ S_t(ξ) and L ∩ S_t(ξ) have the same perimeter
for every ξ ∈ S¹. One can take L to be the rotation of K by π/8. There are also pairs K, L that are not congruent.

**Theorem 2.** Let K, L ⊂ R² be origin-symmetric convex bodies containing the disc of radius t in their interiors, with
area(K ∩ S_t(ξ)) = area(L ∩ S_t(ξ)) for all ξ. If the rotation number of the chord map of K (Section 5) is irrational, or
if L is a disc centred at the origin, then K = L.

**Proposition 3.** For n = i = 3 the derivative at the unit ball of ρ ↦ vol(K_ρ ∩ S_t(·)) multiplies spherical harmonics of
even degree k by 4π∫₀ᵗP_k. For t = √(3/7) and even k ≥ 0 this number is zero if and only if k = 4.

**Not claimed.** Nothing is claimed for i = n (the volume form, stated as a conjecture in arXiv:2603.00002), nor for any
i when n ≥ 3. The bodies are C², not claimed to be C^∞
or analytic. Theorem 2 leaves the case of a rational rotation number open. Proposition 3 says nothing about actual bodies.
No numerical statement is used in any proof; the numbers quoted in 3.1 can be checked by hand.

**Idea of Theorem 1.** The derivative in ξ of the perimeter of K ∩ S_t(ξ) depends only on the position and the tangent
direction of ∂K at the two end-points of a chord. So the condition is a functional equation along the orbits of the
chord map (the map sending one end-point of a chord tangent to the disc to the other). Take a K₀ for which this map has
an attracting and a repelling periodic orbit. A small change of ∂K₀ on one fundamental arc can be continued by the equation
towards both orbits. The change decays like (distance)^κ, and κ > 2 when t is small compared with the radius. So
the changed curve is still C² and convex. There is no kernel condition, no resonance and no small divisor.

---

## 1. The perimeter of K ∩ strip

By scaling let **t = 1**. Write n_φ = (cos φ, sin φ), v_φ = (−sin φ, cos φ), and let Λ_φ = {n_φ + s v_φ} be the tangent
line of the unit circle at n_φ.

Let Ψ : R → (0, π/2) be C², π-periodic, with |Ψ′| < 1 and

(1.1)  cos Ψ·(1 − Ψ′²) − sin Ψ·Ψ″ > 0.

Let M be the region bounded by the curve with polar equation r(Θ) = 1/cos Ψ(Θ). With q = 1/r = cos Ψ, (1.1) says
q + q″ > 0. This is the classical condition for a polar curve to have positive curvature. So M is a convex body with C²
boundary. It is origin symmetric, and it contains the closed unit disc in its interior.

The point of ∂M with polar angle Θ lies on Λ_φ iff cos(Θ − φ) = cos Ψ(Θ). As |Ψ′| < 1, Λ_φ meets ∂M in exactly two points:

* p₊(φ) = n_φ + ℓ₊(φ) v_φ, with polar angle Θ₊, Θ₊ − Ψ(Θ₊) = φ, ℓ₊ = tan Ψ(Θ₊);
* p₋(φ) = n_φ − ℓ₋(φ) v_φ, with polar angle Θ₋, Θ₋ + Ψ(Θ₋) = φ, ℓ₋ = tan Ψ(Θ₋).

Both polar angles increase with φ. Put P(ℓ,m) = √(ℓ² + (1+m)²) and **Φ(ℓ,m) = P(ℓ,m) − (1+m)**.

**Lemma 1.1.** Let 𝓛(φ) be the length of the arc of ∂M from p₋(φ) counterclockwise to p₊(φ), and
E(φ) = 𝓛(φ) − ℓ₊(φ) − ℓ₋(φ). Then per(M ∩ S₁(n_φ)) = per(M) − 2E(φ), and

(1.2)  E′(φ) = Φ(ℓ₊, ℓ₊′) − Φ(ℓ₋, −ℓ₋′).

*Proof.* M ∩ S₁(n_φ) arises from M by cutting off the cap {⟨x,n_φ⟩ > 1} and its reflection in the origin. The two caps
are disjoint. Each cut replaces an arc of length 𝓛 by a chord of length ℓ₊ + ℓ₋. Since n′ = v and v′ = −n, we have
p₊′ = (1 + ℓ₊′)v − ℓ₊n and p₋′ = (1 − ℓ₋′)v + ℓ₋n. Both points move counterclockwise, so 𝓛′ = |p₊′| − |p₋′| =
P(ℓ₊,ℓ₊′) − P(ℓ₋,−ℓ₋′). Subtract ℓ₊′ + ℓ₋′. ∎

## 2. The basic body and the reduction

Fix ε = 1/1000 and

 Ψ_* = 3π/8, σ = π/4, a = π/16, e₀(Θ) = ε sin 16Θ, Ψ₀ = Ψ_* + e₀.

Ψ₀ satisfies (1.1): cos(Ψ_*+ε) > 0.38, |Ψ₀′| ≤ 0.016 and |Ψ₀″| ≤ 0.256, so the left side exceeds 0.37 − 0.256 > 0. Let M₀ be
the body of Ψ₀. It is invariant under rotation by π/8. Note 2Ψ_* = 3σ.

Let e be σ-periodic and C² with |e′| < 1, and Ψ = Ψ_* + e. Define functions e₊, e₋ on R by

(2.1)  e₊(Θ − e(Θ)) = e(Θ),  e₋(Θ + e(Θ)) = e(Θ).

Write φ = Ψ_* + x. Then Θ₋ + e(Θ₋) = x. Also (Θ₊ − 3σ) − e(Θ₊ − 3σ) = x, by periodicity. Hence

(2.2)  ℓ₊(Ψ_* + x) = tan(Ψ_* + e₊(x)) =: u(x),  ℓ₋(Ψ_* + x) = tan(Ψ_* + e₋(x)) =: v(x).

Put h(ℓ) = 2(arctan ℓ − Ψ_*), so h(u(x)) = 2e₊(x). From (2.1),

(2.3)  v(S(x)) = u(x), S(x) := x + h(u(x)).

By (1.2), E′(Ψ_* + x) = **D[e](x) := Φ(u,u′)(x) − Φ(v,−v′)(x)**. Let G = D[e₀], and let u₀, v₀, S₀ belong to e₀.

**Proposition 2.1 (main step).** There are C² functions α : R → R, σ-periodic, not identically zero, vanishing on
[a, σ] + σZ, with arbitrarily small C² norm, such that D[e₀ + α] = D[e₀] on R.

**Proof of the first two sentences of Theorem 1 from Proposition 2.1.** Take α so small that Ψ₁ = Ψ₀ + α has values in (0,π/2), |Ψ₁′| < 1 and (1.1).
Let K be its body. K is origin symmetric because π = 4σ. By Lemma 1.1, E_K − E_{M₀} is constant. So
per(K ∩ S₁(n_φ)) = c − 2E_{M₀}(φ) with a constant c. The function E_{M₀} is π/8-periodic because M₀ is invariant under
rotation by π/8. Hence the strip perimeters of K are π/8-periodic in φ. Let L be K rotated by π/8. Then
per(L ∩ S₁(n_φ)) = per(K ∩ S₁(n_{φ−π/8})) = per(K ∩ S₁(n_φ)). The function Ψ of L is Ψ₀ + α(· − π/8). Choose Θ in (0,a) with
α(Θ) ≠ 0. Then Θ − π/8 ∈ (−π/8, −π/16) ⊂ [a,σ] − σ, so α(Θ − π/8) = 0 and L ≠ K. Undo the scaling. ∎

The rest of Sections 2–4 proves Proposition 2.1. On **J = [0,a]** we have e₀(0) = e₀(a) = 0, and e₀ > 0 inside. If e = e₀ + α
with α(0) = α(a) = 0, then Θ ↦ Θ ± e(Θ) map J onto J and [a,σ] onto [a,σ]. So for x ∈ [a,σ] the functions e_± agree with
those of e₀, and D[e] = G there. Only x ∈ J matters. S₀ : J → J is an increasing C^∞ diffeomorphism. It fixes 0 and a, and
S₀(x) > x on (0,a).

## 3. Constants at the fixed point a, and propagation towards a

**3.1. Constants.** At x = a put ℓ_* = tan Ψ_*, m = u₀′(a), λ = S₀′(a). As e₀′(a) = −16ε,

 e₀₊′(a) = −16ε/(1+16ε) < 0, m = (1+ℓ_*²)e₀₊′(a), λ = 1 + 2e₀₊′(a) = 1 + h_*m with h_* := h′(ℓ_*) = 2/(1+ℓ_*²), 0 < λ < 1,

and v₀′(a) = m/λ. Let β₊, β₋ ∈ (0,π) be given by

 cos β₊ = (1+m)/P_*, sin β₊ = ℓ_*/P_*, P_* = P(ℓ_*,m); cos β₋ = (1−m/λ)/P(ℓ_*,−m/λ), sin β₋ = ℓ_*/P(ℓ_*,−m/λ),

and write c_± = cos β_±. (They are the angles between the chord and ∂M₀ at its two ends.)

**Lemma 3.1.** (i) P(ℓ_*,−m/λ) = P_*/λ, so sin β₋ = λ sin β₊ and c₋ = (λ−m)/P_*. (ii) P_*h_* = λc₊ + c₋.
(iii) Put W = (1−c₋)/(1−c₊) and w = W/λ. Then **0 < w < λ²**.

*Proof.* (i) λ²P(ℓ_*,−m/λ)² = λ²ℓ_*² + (λ−m)². With λ = 1 + q, q = h_*m, q(1+ℓ_*²) = 2m, this equals
(1−m)² + ℓ_*² + 2q(1−m+ℓ_*²) + q²(1+ℓ_*²) = (1−m)² + ℓ_*² + 2q(1+ℓ_*²) − 2mq + 2mq = (1+m)² + ℓ_*² = P_*².
(ii) P_*(λc₊ + c₋) = λ(1+m) + λ − m = 2 + 2h_*m + h_*m² = h_*(1+ℓ_*² + 2m + m²) = h_*P_*².
(iii) Since 1 − c = sin²β/(1+c) and λ = sin β₋/sin β₊, the inequality w < λ², that is W < λ³, is equivalent to
sin β₊(1+cos β₊) < sin β₋(1+cos β₋). The function g(β) = sin β(1+cos β) has g′ = (2cos β − 1)(cos β + 1), so it decreases
strictly on [π/3, π/2]. It remains to see π/3 < β₋ < β₊ < π/2. We have m ≈ −0.1075, λ ≈ 0.9685, ℓ_* ≈ 2.4142, so
cot β₊ = (1+m)/ℓ_* ≈ 0.370 > 0 and cot β₋ = (λ−m)/(λℓ_*) ≈ 0.460 < cot(π/3) ≈ 0.577. And β₋ < β₊ because sin β₋ < sin β₊. ∎

The hypothesis β > π/3 is where "t small compared with the radius" enters.

**3.2. The equation as an ordinary differential equation.** For ℓ > 0, m ↦ Φ(ℓ,m) decreases strictly from ∞ to 0, and
Φ(ℓ,m) = Q > 0 iff m = R(ℓ,Q) := (ℓ² − Q²)/(2Q) − 1. So the equation D = G reads

(3.1)  u′ = R(u,Q), Q = G + Φ(v,−v′),

where v is determined by (2.3) from the values of u further to the left.

**3.3. Data.** Fix x₀ ∈ (0,a) and x₁ = S₀(x₀), x₂ = S₀(x₁). Let D₀ = [ϑ₀,ϑ₁] be the arc with ϑ_i − e₀(ϑ_i) = x_i. By (2.1) and
S₀(x₀) = x₁, also ϑ₀ + e₀(ϑ₀) = x₁ and ϑ₁ + e₀(ϑ₁) = x₂. Choose a family α_η ∈ C_c^∞((ϑ₀,ϑ₁)), 0 < η < η₀, with α_η ≢ 0,
α_η → 0 in every C^k, and

(3.2)  the arc of the curve of Ψ₀ + α_η over D₀ has the same length as the arc of the curve of Ψ₀ over D₀.

This is possible. The first variation of the length at Ψ₀ for variations with compact support in (ϑ₀,ϑ₁) is ∫ mα dΘ
with a continuous m > 0, because the curvature is positive and an increase of Ψ moves the curve outwards. Take linearly
independent β₁, β₂ ∈ C_c^∞ with ∫mβ₁ = 0, ∫mβ₂ = 1. By the implicit function theorem there is s(η) = o(η) such that
α_η = ηβ₁ + s(η)β₂ satisfies (3.2).

In the variable x of e₊, the data define u on [x₀,x₁], equal to u₀ near both ends.

**Lemma 3.2 (forward propagation).** For small η there is a unique extension of u to a C² function on [x₀,a) such that
S(x) > x and S′ > 0, S maps [x₀,a) onto [x₁,a), and D = G holds on [x₁,a) with v defined on [x₁,a) by (2.3). The
difference u − u₀ and its first two derivatives tend to 0 at a, and ‖u − u₀‖_{C²([x₀,a))} → 0 as η → 0.

*Proof.* **Construction.** Put z₀ = x₀, z₁ = x₁. Suppose u is known on [x₀,z_k], k ≥ 1, is C² there with S′ > 0, solves the
equation on [x₁,z_k], and satisfies z_{k+1} := S(z_k) > z_k. (S(z₀) = z₁ since u = u₀ near x₀.) Then (2.3) defines v ∈ C² on
[x₁,z_{k+1}], and Q ∈ C¹. If Q > 0, extend u by solving (3.1) on [z_k,z_{k+1}] from the known value u(z_k). For k = 1 the
solution is u₀ near x₁, because v = v₀ near x₁, so u is C² there. For k ≥ 2 the ODE solution on [x₁,z_{k+1}] coincides with
the known u on [x₁,z_k] by uniqueness, so u is C² there too. Put Y_k = [z_{k−1},z_k], d_k = a − z_{k−1}.
S maps Y_k onto Y_{k+1}. We must show that this never stops, and prove the estimates.

**Finitely many steps.** Fix k₀. Composition and inversion are continuous in C², and solutions of ODEs depend
continuously on Q ∈ C¹. So for η small (depending on k₀) the first k₀ steps can be made, and as η → 0 we have z_k → S₀^k(x₀)
and u − u₀ → 0 in C²([x₀,z_{k₀}]).

**The conserved quantity.** For x′ ∈ [x₁,z_{k+1}] let x = S^{−1}(x′) and I(x′) = ∫_x^{x′} P(u,u′)ds − u(x′) − v(x′). This is
the number E of Lemma 1.1 in terms of u, up to a constant. Directly, the computation in Lemma 3.1(i), with u(x), u′(x), S′(x)
in place of ℓ_*, m, λ, gives P(u,u′)(x) = S′(x)·P(v,−v′)(x′). Hence I′ = Φ(u,u′) − Φ(v,−v′) = G. The same holds for I₀, defined
with u₀. At x′ = x₁ we have x = x₀, and the integral is the arc length over D₀. So (3.2) gives I(x₁) = I₀(x₁). Therefore I = I₀.
With A := u − u₀, B := v − v₀, and x̂ := S₀^{−1}(x′), this says

(3.3)  A(x′) + B(x′) = ∫_x^{x′}[P(u,u′) − P(u₀,u₀′)]ds + ∫_x^{x̂} P(u₀,u₀′)ds.

**One step near a.** Below, C denotes constants that depend only on ε and on fixed compact neighbourhoods of the
values of u₀, u₀′, u₀″, Q₀. Let d = d_k, A_i = sup_{Y_k}|A^{(i)}|, N = N_k = max(A₀, dA₁, d²A₂), and similarly A_i⁺, d⁺, N⁺ for
k+1. **Hypothesis:** N ≤ d² and d ≤ r₀, with r₀ small depending only on C. All points of Y_k, Y_{k+1} are within Cd of a. Note
A₀ + A₁ ≤ CN/d ≤ Cd. Let x ∈ Y_k and x′ = S(x) ∈ Y_{k+1}.

*(a) The end-points.* For x ∈ Y_k, a − S(x) = a − S₀(x) − [h(u) − h(u₀)](x) = (a−x)(λ + O(d)) + O(N). For x = z_{k−1} this is
d(λ+O(d)). So d⁺ = (λ+O(d))d. For x = z_k use A(z_k): |A(z_k)| ≤ N ≤ d², while a − z_k = d⁺ ≥ (λ/2)d, so
a − S(z_k) = (λ+O(d))(a − z_k). This lies strictly between 0 and a − z_k. Thus z_k < z_{k+1} < a, and S′ = 1 + h(u)′ > 0 on Y_k.

*(b) B in terms of A.* From S₀(x̂) = S(x) = S₀(x) + h(u(x)) − h(u₀(x)) we get

 x̂ − x = (h_*/λ + O(d))A(x).

So B(x′) = u(x) − u₀(x̂) = A(x)[1 − h_*m/λ + O(d)] = (λ^{−1} + O(d))A(x). Next, v′(x′) = F(u(x),u′(x)) with F(ℓ,μ) = μ/(1+h′(ℓ)μ)
and ∂_μF = (1+h′μ)^{−2}, and v₀′(x′) = F(u₀(x̂),u₀′(x̂)). Differentiating once more, v″(x′) = [F_ℓu′ + F_μu″]/S′. As u₀ ∈ C^∞ and
|x̂ − x| ≤ C|A(x)|,

 B′(x′) = (λ^{−2} + O(d))A′(x) + O(|A(x)|), B″(x′) = (λ^{−3} + O(d))A″(x) + O(|A(x)| + |A′(x)|).

In particular |B| + |B′| ≤ CN/d ≤ Cd on Y_{k+1}.

*(c) Existence on Y_{k+1} and a crude bound.* Q − Q₀ = O(|B|+|B′|) is small, so Q > 0. By Gronwall on an interval of length
≤ d, the solution of (3.1) exists on Y_{k+1}, and |A| ≤ C(|A(z_k)| + d·N/d) ≤ CN there. Since u′ = R(u,Q),
|A′| ≤ C(|A|+|B|+|B′|) ≤ CN/d there.

*(d) First and second derivatives.* We have Φ_m(ℓ,m) = (1+m)/P − 1. Its value at the + end at a is −(1−c₊), and at the
− end −(1−c₋). Expand Φ(u,u′) − Φ(u₀,u₀′) = Φ(v,−v′) − Φ(v₀,−v₀′) at x′, with coefficients differing by O(d) from their
values at a:

 A′(x′) = −W B′(x′) + O(d)(|A′(x′)|+|B′(x′)|) + O(|A(x′)|+|B(x′)|).

With (b) and (c): |A′(x′)| ≤ (Wλ^{−2} + Cd)A₁ + Cd·N/d + CN ≤ (Wλ^{−2} + Cd)A₁ + CN. Hence
d⁺A₁⁺ ≤ (λ+Cd)[(Wλ^{−2}+Cd)N + CdN] ≤ (w + Cd)N. Differentiate (3.1): u″ = R_ℓu′ + R_Q[G′ + Φ_ℓ(v,−v′)v′ − Φ_m(v,−v′)v″]. The
coefficient of v″ is −R_QΦ_m(v,−v′). At a, R_Q = 1/Φ_m(ℓ_*,m) = −1/(1−c₊), so this coefficient is −W. Hence
A″(x′) = −(W+O(d))B″(x′) + O(|A|+|A′|+|B|+|B′|), and so |A″(x′)| ≤ (Wλ^{−3}+Cd)A₂ + CN/d. Therefore
(d⁺)²A₂⁺ ≤ (λ+Cd)²[(Wλ^{−3}+Cd)N + CdN] ≤ (w + Cd)N.

*(e) Values.* In (3.3) the integrand of the first integral is P_m(u₀,u₀′)A′ + O(|A|+|A′|²), and P_m(u₀,u₀′) = c₊ + O(d). The
interval has length ≤ Cd. By (c) the first integral is c₊(A(x′) − A(x)) + O(d·d·N/d + dN + d(N/d)²) = c₊(A(x′)−A(x)) + O(dN),
since (N/d)² ≤ N by the hypothesis N ≤ d². The second integral is (P_* + O(d))(x̂−x) = (P_*h_*/λ + O(d))A(x). With (b),

 (1−c₊)A(x′) = A(x)[−c₊ − λ^{−1} + P_*h_*λ^{−1}] + O(dN) = −((1−c₋)/λ)A(x) + O(dN),

by Lemma 3.1(ii). So A(x′) = −wA(x) + O(dN), and A₀⁺ ≤ (w + Cd)N.

*(f) Conclusion.* N⁺ ≤ (w+Cd)N and d⁺ ≥ (λ−Cd)d. By Lemma 3.1(iii) there is θ < 1 with N⁺/(d⁺)² ≤ θN/d², provided d ≤ r₀. Also
d⁺ < d. So the hypothesis passes to k+1.

**End of the proof.** Choose k₀ with a − S₀^{k₀−2}(x₀) < r₀. For η small the finite part gives d_{k₀} ≤ r₀ and N_{k₀} ≤ d_{k₀}².
Then the step applies for all k ≥ k₀. We get d_k → 0 and N_k/d_k² ≤ θ^{k−k₀}N_{k₀}/d_{k₀}² → 0. As |A| ≤ N_k, |A′| ≤ N_k/d_k,
|A″| ≤ N_k/d_k² on Y_k, all three tend to 0 at a, and sup|A^{(i)}| → 0 as η → 0. ∎

## 4. Propagation towards 0 and end of the proof of Proposition 2.1

**4.1.** Lemma 3.2 gives a curve over [ϑ₀,a]. Indeed e₊ = arctan u − Ψ_*, and Θ = x + e₊(x) recovers e(Θ) = e₊(x). It is a C²
function e = e₀ + α on [ϑ₀,a]. It equals e₀ + α_η on D₀. The 2-jet of α vanishes at a, and α has small C² norm. (The graphs
u and u₀ have 2-jets whose difference tends to 0 at a, and the passage from u to e is the same smooth operation for both.)
The equation D[e] = G holds for all lines x ∈ [x₁,a]. For such x both end-points lie over [ϑ₀,a].

**4.2. Reflection.** For a function e on J put ě(Θ) = e(a−Θ). From (2.1), ě₊(x) = e₋(a−x) and ě₋(x) = e₊(a−x). Hence

 D[ě](x) = Φ(v,−v′)(a−x) − Φ(u,u′)(a−x) = −D[e](a−x).

Also ě₀ = e₀. So D[e] = G at x iff D[ě] = G at a−x. The reflected data α̌_η are supported in [a−ϑ₁, a−ϑ₀]. The corresponding
values of Θ − e₀ at the ends are a − x₂ and a − x₁ = S₀(a−x₂). The arc has the same length property (3.2). So
Lemma 3.2 applies with a − x₂ in place of x₀. It gives ě on [a−ϑ₁,a] satisfying the equation for the lines [a−x₁,a].
Reflecting back, we get e = e₀ + α on [0,ϑ₁], equal to e₀ + α_η on D₀, with zero 2-jet of α at 0, small C² norm, and
D[e] = G for x ∈ [0,x₁].

**4.3.** The two extensions agree on D₀. Together they give α ∈ C²(J) with zero 2-jets at 0 and a, small in C², not
identically zero, with D[e₀+α] = G on J = [0,x₁] ∪ [x₁,a]. Extend α by 0 to [a,σ] and σ-periodically. Then α ∈ C²(R), and
D[e₀+α] = G everywhere by the remark at the end of Section 2. This proves Proposition 2.1 and the first two sentences of Theorem 1. ∎

**4.4. Non-congruent pairs.** Let K_α be the body of Ψ₀ + α with α as in 4.3, and let Λ(α) be the length of ∂K_α over J minus the
length of ∂M₀ over J. On the line x = 0 we have Θ₋ = 0 and Θ₊ = 3σ. The end-points are unchanged, and the arc between them contains three of
the eight modified arcs. So the constant E_{K_α} − E_{M₀} equals 3Λ(α), while per K_α = per M₀ + 8Λ(α). By Lemma 1.1,

(4.1)  per(K_α ∩ S₁(n_φ)) = per(M₀ ∩ S₁(n_φ)) + 2Λ(α) for all φ.

Hence **any two bodies K_α, K_{α′} with Λ(α) = Λ(α′) have the same strip perimeters.**

Choose x₀ so that D₀ is symmetric about a/2. (This means x₀ + x₂ = a. Such an x₀ exists by the intermediate value theorem, since
x₀ + S₀²(x₀) goes from 0 to 2a.) Take linearly independent β₁, β₃ ∈ C_c^∞((ϑ₀,ϑ₁)) with ∫mβ₁ = ∫mβ₃ = 0 and β₁ not symmetric about a/2. As in
3.3 we get data α_η = η₁β₁ + η₃β₃ + s(η)β₂ with s(η) = o(|η|), for η in a small disc in R², and bodies K_η. The map η ↦ α_η is continuous
and injective. The map η ↦ Λ is continuous. Indeed each fixed finite number of steps in Lemma 3.2 depends continuously
on η in C², and the remaining parts of J have length ≤ Cd_k, with |A|,|A′| ≤ d_k there, uniformly in η. For small η₁ ≠ 0, α_{(η₁,0)} = η₁β₁ + o(η₁)
on D₀ is not symmetric about a/2. So there is a disc V around such a point (η₁,0) for which no α_η, η ∈ V, is the reflection
Θ ↦ a − Θ of an α_{η′}, η′ ∈ V. A continuous real function on V is not injective (V minus a point is connected). So there are η ≠ η′
in V with Λ(α_η) = Λ(α_{η′}). By (4.1), K_η and K_{η′} have the same strip perimeters.

They are not congruent. Let g be an isometry with g(K_{η′}) = K_η. It fixes the centre 0. The function Ψ of either body has the minimum
Ψ_* − ε, attained exactly at the 16 angles 3π/32 + (π/8)Z: on J + σZ we have e > 0 inside, and elsewhere e = ε sin 16Θ. (For small data,
e > 0 on (0,a), because e₀ ≥ cΘ(a−Θ) and |α| ≤ ½cΘ(a−Θ), as α is C²-small and vanishes at 0 and a.) So g permutes these 16
directions. Therefore g belongs to the symmetry group of M₀. If g exchanges J + σZ with J + π/8 + σZ, then α_η and α_{η′} vanish,
which is false. Otherwise g is a rotation by a multiple of σ, so α_η = α_{η′}, or a reflection that acts on J (mod σ) as Θ ↦ a − Θ. Both are
excluded. This completes the proof of Theorem 1. ∎

**Remark 4.1 (freedom).** The data α_η were arbitrary up to the single condition (3.2), so K₀ has an infinite-dimensional family
of such modifications. The numbers 16, 3π/8 can be replaced by 4N, jπ/(2N) with 2/3 < j/N < 1 and ε small.

**Remark 4.2 (numerical illustration; not used).** `check_pair.py` carries out the construction in floating point with
ε = 0.0012. It finds sup|ρ_K − ρ_L| = 5.1·10⁻⁸. The strip perimeters, recomputed from scratch in 400 directions, differ by at
most 5.3·10⁻¹⁰, 2.4·10⁻¹¹, 1.7·10⁻¹² for 30, 60, 120 steps per block, which is consistent with the fourth-order integrator used.
The same initial bump without propagation gives 1.3·10⁻⁸. The perturbation is tiny because M₀ was chosen with a high frequency.

## 5. Areas of strips in the plane: proof of Theorem 2

Again t = 1. Let K be an origin-symmetric convex body containing the closed unit disc in its interior; no smoothness is
assumed. Λ_φ meets ∂K in p_±(φ) = n_φ ± ℓ_±(φ)v_φ. A point p outside the disc is the + end of exactly one line, φ = φ₊(p), and
the − end of exactly one line, φ₋(p) = φ₊(p) + 2arctan ℓ(p), where ℓ(p) is its tangent length. The maps φ_± : ∂K → R/2πZ are
homeomorphisms, since every line has exactly one end of each kind. Put g_K(φ) = ℓ₊(φ)². This is continuous, positive and
π-periodic, and it determines K. The **chord map** is the homeomorphism S_K(x) = x + 2arctan√g_K(x) of R/πZ. It is φ₋∘φ₊^{−1}.
It has a rotation number.

The area C(φ) of the cap {⟨x,n_φ⟩ > 1} ∩ K is C¹, with C′ = ½(ℓ₊² − ℓ₋²) (rotate the line about the point of contact). The
strip area is |K| − 2C. With G_K := ℓ₊² − ℓ₋² we have ℓ₋²(S_K(x)) = g_K(x), so

(5.1)  g_K(S_K(x)) = g_K(x) + G_K(S_K(x)).

Let K and L have equal strip areas. Then G_K = G_L =: G.

*Step 1: Z = {x : g_K(x) = g_L(x)} is not empty.* Otherwise, say, g_K < g_L everywhere. Then every ray from 0 meets ∂K before
∂L, so K ⊂ int L. (Each point of ∂K is p₊(φ) for some φ, and it lies strictly inside the chord of L.) Then K ∩ S has smaller
area than L ∩ S for every strip S, a contradiction.

*Step 2.* By (5.1), Z is invariant under S_K, S_K = S_L on Z, and S_K(Z) = Z. (If x′ ∈ Z, then S_K^{−1}(x′) = x′ − 2arctan√(g_K(x′) − G(x′)) is
the same for L.) Let the rotation number of S_K be irrational and suppose Z ≠ R/πZ. Let I be a component of the
complement of Z. The end-points of I are in Z, so S_K and S_L map I onto the same interval S(I). This is again a component
of the complement. The intervals S^k(I), k ≥ 0, are pairwise disjoint, since otherwise some S^k(I) = I and S_K would have a periodic point.

*Step 3.* Say g_K < g_L on I. Let Λ_I = {(x,y) : x ∈ I, g_K(x) < y < g_L(x)}. The map f(x,y) = (x + 2arctan√y, y + G(x + 2arctan√y)) is
injective and preserves Lebesgue measure (a horizontal shear followed by vertical translations). For x′ ∈ S(I), y > 0 and
x = x′ − 2arctan√y, we have y > g_K(x) iff S_K(x) < x′ iff x < S_K^{−1}(x′) iff y > g_K(S_K^{−1}(x′)) = g_K(x′) − G(x′). Similarly y < g_L(x)
iff y < g_L(x′) − G(x′). Hence f(Λ_I) = {(x′,y′) : x′ ∈ S(I), g_K(x′) < y′ < g_L(x′)} = Λ_{S(I)}. This set has the same positive area
as Λ_I. (S_K < S_L on I gives S_K^{−1} > S_L^{−1} on S(I), so g_K < g_L on S(I).) By induction area Λ_{S^k(I)} = area Λ_I > 0 for all k. But
area Λ_{S^k(I)} ≤ (max g_K + max g_L)|S^k(I)| → 0, because the intervals are disjoint. This contradiction proves Z = R/πZ, so K = L.

*Step 4: L a disc.* Then ℓ₊ = ℓ₋ for L, so G = 0 and g_K∘S_K = g_K. The orbit of x is S_K^k(x) = x + 2k·arctan√g_K(x). So the rotation
number of S_K is 2arctan√g_K(x)/π mod 1, for every x. By continuity g_K is constant. So K is a disc, and its radius is that
of L because the strip area increases strictly with the radius. ∎

**Remark 5.1.** So two different bodies with equal strip areas would be two invariant curves, meeting each other, of one
area-preserving twist map f, with the same rational rotation number. No such pair is constructed here.

## 6. The ball in R³: proof of Proposition 3

**6.1. Multiplier.** For ρ near 1 and L = K_ρ, vol(K_ρ ∩ S_t(ξ)) = ⅓∫_{S²} min(ρ(u), t/|⟨u,ξ⟩|)³du. Its derivative at ρ = 1 in the
direction h ∈ C(S²) is ∫_{|⟨u,ξ⟩|<t} h(u)du. By the Funk–Hecke formula a spherical harmonic of even degree k is multiplied by
2π∫_{−t}^tP_k = 4π∫₀ᵗP_k. For k ≥ 1, ((1−s²)P_k′)′ = −k(k+1)P_k and P_k′(0) = 0 (k even) give
4π∫₀ᵗP_k = −4π(1−t²)P_k′(t)/(k(k+1)). For k = 0 it is 4πt ≠ 0.

**6.2. Non-vanishing.** Let k = 2m+2. Up to a non-zero constant, P_k′(s) = s·₂F₁(−m, m+5/2; 3/2; s²). So we must show that
F_m := ₂F₁(−m, m+5/2; 3/2; 3/7) vanishes only for m = 1. Put T = m(2m+5) and T_i = i(2i+5), so (m−i)(2m+5+2i) = T − T_i, T₀ = 0,
T₁ = 7. Then

 F_m = Σ_{j≥0} c_j ∏_{i<j}(T − T_i), c_j = (−1)^j(3/7)^j/(j!(2j+1)!!).

The sum is finite, since T = T_m. As c₀ = 1 and c₁ = −1/7,

 F_m = (T−7)·B, B = −1/7 + Σ_{j≥2} c_j T ∏_{2≤i<j}(T − T_i).

Let v be the 3-adic valuation and s₃ the sum of digits in base 3. From (2j+1)! = (2j+1)!!·2^j·j! and Legendre's formula,
v(c_j) = j − v((2j+1)!) = (s₃(2j+1) − 1)/2 ≥ 0. So all c_j are 3-integral.

* If m ≢ 1 (mod 3), then T ≡ 0 (mod 3) and B ≡ −1/7 ≢ 0 (mod 3).
* If m = 1 + 3r, then T = 7 + 27r + 18r² ≡ 7 (mod 9). As T₄ = 52 ≡ 7 (mod 9), all terms with j ≥ 5 are 0 mod 9. Modulo 9,
 1/7 ≡ 4, c₂ = 3/490 ≡ 3, c₃ = −3/(343·70) ≡ 6, c₄ = 1/(2401·280) ≡ 4, T−T₂ = T−18 ≡ 7, T−T₃ = T−33 ≡ 1. So
 B ≡ −4 + 7(3 + 7·6 + 7·1·4) = −4 + 7·73 ≡ 3 (mod 9).

In both cases B ≠ 0. (If m is small and the sum stops earlier, the missing terms contain the factor T − T_m = 0, so the
computation is unchanged.) And T = 7 only for m = 1 among integers m ≥ 0. ∎

`check_resonance.py` confirms F_m ≠ 0 and the valuations exactly for m < 400, and compares the multiplier with quadrature.

## 7. Why this does not settle i = n (heuristic, no claim)

Linearise the equation for i = n at a hyperbolic periodic orbit with multiplier λ, for bodies of revolution. The leading terms
suggest that the normal displacement ψ of a perturbation satisfies |ψ(Tp)| ≈ λ^{−1}|ψ(p)| over one period. So it grows like
1/distance instead of decaying. (For n = 2 this is exact: ℓ dℓ is transported by an area-preserving map.) The mechanism of
Theorem 1 therefore gives nothing for volumes. There the natural route is a KAM or Newton scheme at the resonance of
Proposition 3, as in [arXiv:2612.32525](https://arxiv.org/abs/2612.32525) (J. Haddad) and
[hexagonmath 2610.00629](https://hexagonmath.org/2610.00629v1) (T. de Groot, L. Price; unrefereed). It was not carried out.

## 8. Credits and literature

* The question: Ryabogin–Yaskin (arXiv:1201.0544, Question 2.6) and the survey. They show that origin symmetry cannot be dropped.
* Polytopes, volumes: V. Yaskin, M. Yaskina, *Thick sections of convex bodies*, Adv. Appl. Math. 71 (2015) 174–189 (cited from
 arXiv:2603.00002; the paper itself was not opened). Polygons with other inner sets: B. Matthews, arXiv:2603.00002, which also
 says that the analogous uniqueness question for *perimeters* of slabs of polygons "eludes us". Theorem 1 does not concern polygons.
* The chord map as a circle map in problems with a fixed inner ball: Haddad–Ryabogin (arXiv:2605.00299) and Haddad (arXiv:2612.32525).
 Their use of it is different (rotations and small divisors); here a hyperbolic orbit is used.
* The fact behind Theorem 2 (two invariant circles of an area-preserving twist map with the same irrational rotation number
 coincide) is standard in Aubry–Mather theory. A direct proof is given for completeness. For chord *lengths* and a disc the
 planar analogue is due to Santaló (as quoted in the survey). No novelty is claimed for Step 4.

## Remarks added after the review

An independent AI referee checked Sections 1–6 by hand, line by line, and found **no gap; no repair is needed**
([report](../ryz9-review/REPORT.md)). Theorem 1, Theorem 2 and Proposition 3 are each marked correct. This is not
human peer review.

1. **What is answered.** The survey and arXiv:1201.0544 (Question 2.6) ask one question for all n and "some i
   (1 ≤ i ≤ n)". A counterexample at (n, i) = (2, 1) makes the statement as printed false. The volume case i = n and
   every i for n ≥ 3 stay open. The headline is "negative for n = 2, i = 1", not "Question 9 solved". V₁ is half the
   full perimeter, chords included, as the proof uses.
2. **The weakest step, Lemma 3.2 (propagation towards the attracting point), holds.** The conserved quantity (3.3)
   is exact for the nonlinear equation; the length condition (3.2) removes the constant that would stop the change
   from decaying; the induction closes with constants depending only on the base body, and the change and its first
   two derivatives tend to 0, so the curve is C²; each line gives one equation linking consecutive blocks, so nothing
   is over-determined. κ = 2.61248 at ε = 1/1000; rescaling covers every t > 0.
3. **The referee's numerics** (own code, 80-bit floating point; evidence, not proof). For perturbations of size
   2.2·10⁻⁸, 5.6·10⁻⁷ and 1.5·10⁻³ the spread of per(K∩S) − per(M₀∩S) over 130 directions is at most 8.2·10⁻¹⁷,
   against 5.8·10⁻⁸, 1.5·10⁻⁶ and 1.2·10⁻³ for unpropagated controls: the equality is an exact identity, not a
   second-order effect. (The largest perturbation is not convex and tests only the identity.) For Proposition 3, an
   exact computation finds only k = 4 among even k ≤ 1500. The coordinating session reran the referee's script for
   Proposition 3 and Theorem 2.
4. **Optional edits (not carried out):** a narrower opening verdict, one clarifying sentence in 4.1, and the journal
   reference of arXiv:2603.00002.
5. **Priority.** No earlier answer to the planar i = 1 case was found in either direction; arXiv:2603.00002 says the
   perimeter version for polygons "eludes us" (Theorem 1 does not concern polygons).
6. **Not checked:** the full text of Yaskin–Yaskina (2015) (paywalled); MathSciNet; the heuristic Section 7 and its
   references; no explicit non-congruent pair was computed (Section 4.4 was checked by hand).
