# Tanner's Conjecture 1 in dimension three (all scales)

*AI-generated research draft. Not peer reviewed. Computer-assisted: five inequalities in one or two real variables are checked in ball arithmetic by `verify_d3.py`.*

## 0. Source question, verdict, what is and is not claimed

**Source.** R. M. Tanner, *Some content maximizing properties of the regular simplex*, Pacific J. Math. 52 (1974), 611–616, Section 2, p. 615, <https://msp.org/pjm/1974/52-2/pjm-v52-n2-p31-p.pdf#page=6>. Copied from the page image (the printed "(n = 1)" is a misprint for "(n − 1)"):

> Let S be an arbitrary simplex and Ŝ a regular simplex of n-dimensions centered on the origin. Define the function s(r) = μ_{n−1}{X ∈ S : |X| = r} where μ_{n−1} is (n = 1)-dimensional measure. The function thus represents the amount of a shell of radius r contained within the simplex. S. Let ŝ(r) be the corresponding function for the regular simplex. The first conjecture is that for a given intersection volume the regular simplex minimizes the shell, or surface, content.
>
> *Conjecture 1.* If ∫₀^{r₀} ŝ(r)dr = ∫₀^{r₀} s(r)dr then ŝ(r₀) ≦ s(r₀).
>
> The second conjecture is weaker than the first, being implied by the first. Now S and Ŝ are restricted to being formed by hyperplanes which are all at some constant distance d from the origin. Under the restriction, the conjecture is that Ŝ minimizes the content in the following strict sense.
>
> *Conjecture 2.* ŝ(r) ≦ s(r) for all r.

There is no normalisation other than the equality of the two integrals; S need not contain the origin; the size of Ŝ is free.

**Verdict: PARTIAL (n = 3 solved completely; n ≥ 4 open in part).**

**Theorem.** Conjecture 1 holds for n = 3, for every tetrahedron S, every r₀ > 0 and every size of the regular tetrahedron Ŝ. If moreover the inradius β̂ of Ŝ satisfies 1/3 < β̂/r₀ < 1/√3, equality ŝ(r₀) = s(r₀) holds only if S is congruent to Ŝ by a rotation or reflection about the origin.

**Not claimed.** Nothing new is claimed for n ≥ 4; there the range 1/n < β̂/r₀ < √((n−1)/(2n)) remains open. (An earlier note in this repository covers n = 2 and, for n ≥ 3, β̂/r₀ ≥ √((n−1)/(2n)). For n = 3 that range is re-proved in Section 7, so this file does not depend on the note.) Conjecture 2 is a theorem in all dimensions, arXiv:2612.06442 (Jin, Li, Tan, Wang), whose authors state explicitly that Conjecture 1 is different; it is not used here.

## 1. Notation and reduction

Scale r₀ = 1. B is the closed unit ball in R³, S² its boundary, σ surface measure. For a tetrahedron P put s(P) = σ(P ∩ S²) and v(P) = |P ∩ B| = ∫₀¹ s(r) dr. Let T_b be the centred regular tetrahedron with inradius b, unit outer normals u₁,…,u₄, ⟨u_i,u_j⟩ = −1/3. We must show: v(P) = v(T_b) implies s(P) ≥ s(T_b).

* b ≤ 1/3: the circumradius 3b is ≤ 1, so s(T_b) = 0. Trivial.
* b ≥ 1: v(P) = |B| forces B ⊂ P, so s(P) = 4π.
* 1/√3 ≤ b < 1: Section 7.
* 1/3 < b < 1/√3: Sections 2–6. Write b = b₀.

**Parameters.** For β ∈ (0, π/3) write δ = π/3 − β and

    k(β) = 2δ/(δ + sin β cos β),   q(β) = 1 − k(β) sin²β/3.                              (1.1)

Let β₀ be defined by b₀² = cos²β₀/(2 + cos²β₀); b₀ ↔ β₀ is a decreasing bijection (1/3, 1/√3) → (0, π/3). Put ρ₀² = 1 − b₀² = 2/(2 + cos²β₀) and

    κ = k(β₀)/ρ₀²,    c = √3 q(β₀) sin β₀ /√(2 + cos²β₀),    λ = 1 − κ/3 − c.               (1.2)

*k is strictly decreasing from 2 to 0 on (0,π/3):* k = 2/(1 + g/δ) with g = sin β cos β, and (g/δ)′ = (δ cos 2β + g)/δ². This is positive for β ≤ π/4, and for β ∈ [π/4, π/3] it is ≥ (√3/4 − π/24)/δ² > 0. Hence κ = k(β₀)(1 + cos²β₀/2) decreases from 3 to 0, so 0 < κ < 3. Also q > 1/3 > 0 and 0 < c < 1, since c² < 3·(3/4)/(9/4) = 1.

**Reduction.** Put J(P) = s(P) − κ v(P). Since κ is fixed by b₀, Conjecture 1 for T_{b₀} follows from

> **(Main)** J(P) ≥ J₀ := J(T_{b₀}) for every tetrahedron P.

## 2. The cell function and the statement of the cell theorem

For 0 < b < 1 let θ_b = arccos b, ρ² = 1 − b². Fix a unit vector u and let φ be the angle to u. Let C = C_b = {φ < θ_b}. Define

    G_b(φ) = −(κ/3) b³/cos³φ   for φ < θ_b,      G_b(φ) = 1 − κ/3   for φ ≥ θ_b,
    g = g_b = λ − G_b.

So g = −c outside C, and in C: g = W − c with W(φ) = 1 − (κ/3)(1 − b³/cos³φ), W ≤ 1. For b ≥ 1 put G_b ≡ 1 − κ/3.

*Meaning.* If the ray in direction x leaves P through the plane {⟨u,·⟩ = b}, it does so at distance R = b/cos φ. Then −(κ/3)min(R,1)³ + 1_{R≥1} is the contribution of the ray to s − κv, and it equals G_b(φ).

Let Φ(b,h,α) = ∫_T g_b dσ, where T = T(h,α) is the spherical right triangle with vertex u, angle α at u, right angle at the foot f, and leg |uf| = h (0 ≤ h < π/2, 0 < α < π/2). On the ray from u with angle ψ ∈ [0,α] from uf the triangle ends at φ(ψ), tan φ(ψ) = tan h/cos ψ.

Let h₀ = arccos(1/√3). For T_{b₀}, the cone from 0 over a face meets S² in the regular triangle with inradius h₀ (angle between a face normal and the direction of an edge midpoint of that face) and area π; it consists of six copies of T(h₀, π/3). Put Φ₀ = Φ(b₀, h₀, π/3). Summing over the four faces,

    J₀ = 4πλ − 24 Φ₀.                                                                     (2.1)

> **Cell Theorem.** For every b > 0, every unit vector u and every spherical triangle Δ (an intersection of three closed hemispheres), ∫_Δ g_b dσ ≤ 6Φ₀. For b < 1 equality holds only if b = b₀ and Δ is regular with centre u and inradius h₀; for b ≥ 1 the inequality is strict.

**Cell Theorem ⇒ (Main) when 0 ∈ int P.** Write P = ∩{⟨u_i,x⟩ ≤ b_i}, b_i > 0. The cones over the facets cut S² into four spherical triangles Δ_i. J(P) = Σ_i ∫_{Δ_i} G_{b_i}, so 4πλ − J(P) = Σ_i ∫_{Δ_i} g_{b_i} ≤ 24Φ₀ = 4πλ − J₀. The case 0 ∉ int P is treated in Section 6.

**Primitive.** Γ_b(φ) = ∫₀^φ g_b sin φ′dφ′. Direct integration gives

    Γ_b(φ) = λ(1 − cos φ) + (κ/6) b³ tan²φ                              (φ ≤ θ_b)
    Γ_b(φ) = (1 − κ/3)(1 − b) − c(1 − cos φ) + (κ/6) b ρ²               (φ ≥ θ_b)            (2.2)

so Φ(b,h,α) = ∫₀^α Γ_b(φ(ψ)) dψ and ∂_αΦ = Γ_b(φ(α)). Note Γ_b(θ_b) = λ(1−b) + κbρ²/6.

**h-derivative.** Let ℓ be the length of the leg opposite u; cos φ = cos h cos t at distance t from f on that leg, and cos φ(α) = cos h cos ℓ. Moving the great circle orthogonally at f by dh moves its point at distance t by cos t dh. Hence ∂_hΦ = ∫₀^ℓ g cos t dt. If h < θ_b let the leg's line cross ∂C at t = ℓ_c, cos ℓ_c = b/cos h, and w = sin ℓ_c. If ℓ ≥ ℓ_c, then, using ∫₀^{ℓ_c}(cos t)^{-2}dt = w cos h/b,

    ∂_hΦ = w(1 − κw²/3) − c sin ℓ,      w² = 1 − b²/cos²h.                                (2.3)

If h ≥ θ_b, ∂_hΦ = −c sin ℓ.

**b-derivative.** From (2.2), ∂_bΓ_b(φ) = (κ/2)b² tan²φ for φ < θ_b and = κρ²/2 − 1 for φ > θ_b. So

    ∂_bΦ = (κ/2)∫₀^α min(ρ², b² tan²φ(ψ)) dψ − |{ψ ∈ (0,α): φ(ψ) > θ_b}|.                  (2.4)

## 3. The two-variable maximum (α = π/3)

**Lemma 1.** Let 0 < κ < 3, c = 1 − κ/3 − λ > 0 be given and let M = sup{Φ(b,h,π/3) : 0 < b < 1, 0 ≤ h < π/2}. Assume M > max(0, λπ/3). Then M is attained, and the critical system ∂_bΦ = ∂_hΦ = 0 with ℓ > ℓ_c has exactly one solution; every maximiser is that solution.

*Proof.* *Attainment.* Φ extends continuously to the closed rectangle except possibly at (0,π/2). The boundary values are: h = 0: Φ = 0. b = 1: −c|T| ≤ 0. b = 0, h < π/2: λ|T| ≤ max(λ,0)π/3. h = π/2, b > 0: αΓ_b(π/2), and this side cannot carry the supremum because ∂_hΦ = −c sin ℓ < 0 for h ∈ [θ_b, π/2). At the corner (0,π/2): by (2.2), Γ_b(φ) ≤ Γ_b(θ_b) ≤ max(λ,0) + κb/6 when g ≥ 0 in C, and in general Γ_b ≤ max(λ,0) + κb/6; so limsup Φ ≤ max(λ,0)π/3 there. All these are < M (on the side h = π/2, Φ is smaller than at a nearby interior point), so M is attained at an interior point (b,h), where both derivatives vanish.

*Equations.* By (2.4), ∂_bΦ = 0 forces some rays to end beyond C (otherwise ∂_bΦ > 0 as h > 0). If h ≥ θ_b then ∂_hΦ < 0. So h < θ_b and the hypotenuse end lies outside C: φ(π/3) > θ_b. Let β ∈ (0,π/3) be the angle ψ with φ(β) = θ_b: cos β = b tan h/ρ. Then ∫₀^β b²tan²h cos^{-2}ψ dψ = ρ² sin β cos β, and (2.4) reads κρ²(δ + sin β cos β) = 2δ, i.e.

    κρ² = k(β).                                                                            (3.1)

In (2.3): w = ρ sin β [check: w² = 1 − b²(1 + tan²h) = ρ² − ρ²cos²β], κw² = k sin²β, and sin ℓ = sin(π/3) sin φ(π/3), where tan φ(π/3) = 2 tan h = 2(ρ/b) cos β. So sin²ℓ = 3ρ²cos²β/(b² + 4ρ²cos²β), and ∂_hΦ = 0 is

    c² = (q²/3) tan²β (b² + 4ρ²cos²β) = (q²/3)[tan²β + (4 sin²β − tan²β) k(β)/κ]          (3.2)

by b² = 1 − k/κ. Conversely β with k(β) < κ determines b and h. So critical points correspond to solutions β ∈ (β_κ, π/3) of (3.2), where k(β_κ) = κ if κ < 2 and β_κ = 0 if κ ≥ 2.

*Uniqueness.* The right side of (3.2) is U(β) + V(β)/κ with U = q² tan²β/3 and V = q²(4sin²β − tan²β)k/3. Its β-derivative is affine in 1/κ ∈ (0, 1/k(β)), so it is positive if

    (a) U′ > 0      and      (b) U′ + V′/k > 0        on (0,π/3).

(a) q′ = −(k′ sin²β + 2k sin β cos β)/3 ≥ −(2/3)k sin β cos β as k′ < 0. So (q tan β)′ ≥ q − (2/3)k sin²β = 1 − k sin²β. Now k sin²β ≤ 2δ tan β, and tan β ≤ (3√3/π)β by convexity, δβ ≤ (π/6)², so k sin²β ≤ 2·(3√3/π)(π²/36) = √3π/6 < 0.91 < 1.

(b) 3(U′ + V′/k) = (4q² sin²β)′ + q²(4sin²β − tan²β)k′/k, and k′/k = −M₁/(δN) with N = δ + sin β cos β, M₁ = δ cos 2β + sin β cos β. Multiplying by δN/(q sin β) > 0, (b) is H > 0, where

    H = 8(q cos β + q′ sin β) δN − q sin β (4 − sec²β) M₁.

As δ → 0: N, M₁ → √3/4, 4 − sec²β = 8√3δ + O(δ²), k′ → −8/√3, q′ → 2/√3, so both terms of H are 3√3 δ + O(δ²), and H(0) = H′(0) = 0 as a function of δ. **(V1)**, ball arithmetic: H″(δ) > 0 on [0, 1/10] and H > 0 on [1/10, π/3]. So H > 0 on (0,π/3). ∎

**Corollary 2.** For κ, c, λ from (1.2): sup_{b,h} Φ(b,h,π/3) = Φ₀, attained only at (b₀,h₀).

*Proof.* (b₀,h₀) solves the system: b₀ tan h₀/ρ₀ = b₀√2/ρ₀ = cos β₀, (3.1) is the definition of κ, and in (3.2) b₀² + 4ρ₀² cos²β₀ = 9cos²β₀/(2 + cos²β₀), so (3.2) gives the c of (1.2). **(V5)**: 6Φ₀ > 2π max(λ,0) for all β₀ ∈ (0,π/3) (and Φ₀ > 0). So M ≥ Φ₀ > max(0, λπ/3) and Lemma 1 applies. ∎

At a solution of (3.1)–(3.2) the value is, with A(x) = arcsin(sin x cos h) (area of T(h,x) is x − A(x)),

    Φ = (1 − κ/3)(π/3 − A(β)) − c(π/3 − A(π/3)) − ((2 − κ)/3) b δ,                          (3.3)

which the script evaluates. [From (2.2), Φ = λ(α − A(α)) + (κbρ²/6)(α − β + sin β cos β) − (1−κ/3)(b(α−β) − A(α) + A(β)), then use (3.1).]

## 4. Extremal triangles for fixed b

Hypotheses in this section: 0 < κ < 3, c > 0, 0 < b < 1, and

    g > 0 in C_b   (so W > c in C_b).                                                       (4.1)

(4.1) holds if λ ≥ 0, since κ > 0.

Let Ψ(Δ) = ∫_Δ g dσ on the compact set of triples (n₁,n₂,n₃) of unit vectors, Δ = ∩{⟨n_k,x⟩ ≤ 0}. Ψ is continuous, so it has a maximiser Δ. Suppose Ψ(Δ) > 0.

**Lemma 3.** Δ is a proper spherical triangle. Each edge contains in its relative interior the whole chord in which its great circle meets the closure of C; all three vertices lie outside the closure of C at a common distance φ* ∈ (θ_b, π/2) from u, and the foot of the perpendicular from u to each edge is the midpoint of the edge.

*Proof.* If an effective constraint n_k is rotated, n_k + εη with η ⊥ n_k, the boundary moves at the edge point p by −ε⟨η,p⟩ + o(ε). ∂C is not a great circle, so g is continuous a.e. on the edge e, and maximality gives ∫_e g(p)⟨η,p⟩dt = 0 for all η ⊥ n_k, i.e.

    ∫_e g(p) p dt = 0.                                                                     (4.2)

*Hemisphere.* Suppose Δ is a hemisphere; e is a full great circle at distance h ∈ [0,π/2] from u. If h < θ_b, pairing (4.2) with the direction of the foot gives ∫(g + c) cos t dt = ∫_{|t|<ℓ_c} W cos t dt > 0, a contradiction (∫cos t = 0 on the full circle; W > c > 0). So h ≥ θ_b, and either C ∩ int Δ = ∅, Ψ < 0, or C ⊂ Δ; then using a second constraint to cut off a part of Δ outside C, where g = −c < 0, increases Ψ. Contradiction. *Lune.* If Δ is a lune with vertices ±v (two effective constraints), one of ±v lies outside the closure of C, and the third constraint can be used to cut off a small neighbourhood of it. This increases Ψ. Contradiction. So Δ is a proper triangle, its edges are shorter than π and (4.2) holds on all three.

*Chord.* Parametrise the great circle of an edge by t, with cos φ = cos h cos t, and e = [t₁,t₂], t₂ − t₁ < π. By (4.2), ∫_e g(t) sin(t − a) dt = 0 for every a. On the circle g > 0 on the open chord |t| < ℓ_c (empty if h ≥ θ_b) and g = −c off it, and ℓ_c < π/2. If the interior of e contains at most one of the points ±ℓ_c, then g changes sign at most once on e; take a to be that point, or a = t₁ if there is none. As |t − a| < π on e, g(t) sin(t − a) has one strict sign a.e., a contradiction. So both ±ℓ_c lie in the interior of e, and as e is shorter than π < 2π − 2ℓ_c it contains the chord, not the complementary arc: t₁ < −ℓ_c < ℓ_c < t₂.

*Symmetry.* Take a = 0: g is even, so ∫_{ℓ_c}^{t₂} sin t dt = ∫_{ℓ_c}^{|t₁|} sin t dt with t₂, |t₁| ∈ (ℓ_c, π), so |t₁| = t₂ =: ℓ < π/2. Both ends then have cos φ = cos h cos ℓ > 0. Adjacent edges share a vertex, so all vertices have the same φ = φ* < π/2. ∎

Let h_k be the distance from u to edge k, y_k = w_k² = 1 − b²/cos²h_k ∈ (0, ρ²]. (4.2) with a = π/2 and (2.3) give w_k(1 − κw_k²/3) = c sin ℓ_k with cos ℓ_k = cos φ*/cos h_k. With e = cos²φ*/b² ∈ (0,1), sin²ℓ_k = 1 − e + e y_k, so each y_k solves

    r(y) = c²,      r(y) = y(1 − κy/3)²/(1 − e + ey),   0 < y ≤ ρ².                           (4.3)

y r′/r = (1−e)/(1−e+ey) − 2κy/(3 − κy) is strictly decreasing in y. So r is increasing, or increasing and then decreasing, and (4.3) has at most two solutions. If there are two, y_g < y_b, then r′(y_b) ≤ 0 and r < c² on (y_b, ρ²]. Call h_g > h_b the corresponding heights ("good", "bad").

**Lemma 4.** If κ ≤ 2 and λ ≥ 0, a bad solution does not exist: (4.3) has at most one solution.

*Proof.* Let y be a solution with r′(y) ≤ 0; y < 1. Put p = (1−e)/(1−e+ey) and x = κy/3 < 1. Then p ≤ 2x/(1−x), and e(1 − p + py) = 1 − p [solve the definition of p for e], so y/(1−e+ey) = (1−p)/e = 1 − p(1−y). Hence

    r(y) = (1−x)²(1 − p(1−y)) ≥ (1−x)² − 2x(1−x)(1−y)
         = (1 − κ/3)² + (κ/3)(1−y)²[2 − (κ/3)(1+2y)] > (1−κ/3)² ≥ c²,

since κ/3 ≤ 2/3 and y < 1, and 0 < c = 1 − κ/3 − λ ≤ 1 − κ/3. Contradiction. ∎

*(The identity: with K = κ/3, x = Ky, (1−x)² − (1−K)² = K(1−y)(2−x−K), and 2−x−K−2y(1−x) = (1−y)(2−K(1+2y)).)*

**Position of u.** In the gnomonic projection from u, Δ becomes a Euclidean triangle inscribed in a circle centred at u. Let 2α_k be the angle at u subtended by edge k, cos α_k = tan h_k/tan φ*. Either u ∈ Δ and α₁+α₂+α₃ = π, Ψ(Δ) = 2ΣΦ(b,h_k,α_k); or u ∉ Δ and, for the edge 3 separating u from Δ, α₃ = α₁ + α₂ < π/2, so h₃ < h₁, h₂.

**Proposition 5.** Assume κ ≤ 2, λ ≥ 0. Then for all b ∈ (0,1) and all Δ, ∫_Δ g_b ≤ 6 max(0, M), M as in Lemma 1; if the maximum is positive, a maximiser is a regular triangle centred at u.

*Proof.* By Lemma 4 all h_k are equal. This excludes u ∉ Δ, and for u ∈ Δ gives α_k = π/3, Ψ(Δ) = 6Φ(b,h,π/3). ∎

## 5. Proof of the Cell Theorem

For b ≥ 1, ∫_Δ g_b = −c σ(Δ) ≤ 0 < 6Φ₀. Let b < 1. By **(V2)**: λ ≥ 0 whenever κ ≤ 2, and λ ≥ −0.005κ always.

**κ ≤ 2.** Proposition 5 and Corollary 2 give ∫_Δ g_b ≤ 6Φ₀; for equality Δ is a maximiser for this b, so it is regular with centre u and 6Φ(b,h,π/3) = 6Φ₀, thus (b,h) = (b₀,h₀).

**2 < κ < 3.** Put λ^± = max(±λ,0), Γ̂ = λ⁺ + κ/(9√3), τ̂ = (3c/2 − κ/6)⁺·2/(3√3) + λ⁻. **(V3)**: for all β₀ with κ ≥ 2,

    πΓ̂ < 6Φ₀,   (4π/3)Γ̂ + (π/3)τ̂ < 6Φ₀,   (2π/3)(Γ̂ + τ̂) < 6Φ₀,   2πκ·0.273/6 < 6Φ₀.          (5.1)

*If λ < 0 and b < 0.3:* g ≤ (κ/3)b³/cos³φ in C and g < 0 outside, so ∫_Δ g ≤ 2πκbρ²/6 ≤ 2πκ·0.273/6 < 6Φ₀ (bρ² increases for b < 1/√3).

*Otherwise* (4.1) holds: if λ < 0, then b ≥ 0.3 and λ + κb³/3 ≥ κ(0.009 − 0.005) > 0. Let Δ be a maximiser for this b, Ψ(Δ) > 0. We use Section 4. As g > 0 in C and g < 0 outside, the integral of g sin φ over any interval of φ is at most Γ_b(θ_b) = λ(1−b) + κbρ²/6 ≤ Γ̂, because bρ² ≤ 2/(3√3).

(i) u ∉ Δ. The rays from u that meet Δ fill an angle 2α₃ < π and each contributes at most Γ̂. So Ψ ≤ πΓ̂ < 6Φ₀.

(ii) u ∈ Δ and all h_k equal. Then α_k = π/3 and Ψ = 6Φ(b,h,π/3) ≤ 6Φ₀, with equality only for (b₀,h₀).

(iii) u ∈ Δ and both values h_g > h_b occur; α_g < π/3 < α_b. (If h_b = 0, then α_b = π/2 and the bad right triangles are degenerate with Φ = 0, which agrees with the bound below; let h_b > 0.) Let τ = Γ_b(φ*). For 0 < h ≤ h_b let α(h) = arccos(tan h/tan φ*) and n(h) = Φ(b,h,α(h)) − τα(h). Since ∂_αΦ = Γ_b(φ*) = τ at α(h), n′(h) = ∂_hΦ = w(1−κw²/3) − c sin ℓ, which has the sign of r(y) − c² with y = 1 − b²/cos²h > y_b, so n′ < 0 on (0,h_b). As h → 0, α(h) → π/2, and Φ → 0 by dominated convergence, so n(0+) = −τπ/2. Hence Φ(b,h_b,α_b) < −τ(π/2 − α_b) ≤ τ⁻π/6, τ⁻ = max(−τ,0).

Bound for τ⁻: h_g < θ_b and cos α_g > 1/2 give tan φ* = tan h_g/cos α_g < 2ρ/b, so cos φ* > b/√(b²+4ρ²) = b/√(1+3ρ²) ≥ b(1 − 3ρ²/2). By (2.2), −τ = c(b − cos φ*) − λ(1−b) − κbρ²/6 ≤ bρ²(3c/2 − κ/6) + λ⁻ ≤ τ̂.

For good edges Φ(b,h_g,α_g) ≤ α_gΓ̂. If one edge is bad, 2α_g < 2π/3, and Ψ ≤ 2(τ̂π/6 + (2π/3)Γ̂) = (4π/3)Γ̂ + (π/3)τ̂. If two are bad, Ψ ≤ 2(2τ̂π/6 + (π/3)Γ̂) = (2π/3)(Γ̂+τ̂). Both are < 6Φ₀. ∎

## 6. The case 0 ∉ int P

Let z be the point of P nearest to 0, t = |z|. If t ≥ 1 then s(P) = v(P) = 0 and J(P) = 0 > J₀ (J₀ < 0 by (2.1) and (V5)). Let 0 ≤ t < 1, ρ_t² = 1 − t², and ẑ = z/t (for t = 0, ẑ is an inner normal of a supporting plane at 0). Then P ⊂ {⟨x,ẑ⟩ ≥ t}, z ∈ ∂P.

**Polar coordinates at z.** P is star-shaped about z; let R_P(d) be the distance from z to ∂P in direction d (0 if d does not point into P). Only directions with y = ⟨d,ẑ⟩ ≥ 0 matter. Let D = √(1−t²+t²y²), R_S = D − ty the distance from z to S². The area element of S² at z + R_S d is (R_S²/D) dd, because ⟨z + R_S d, d⟩ = D. So

    J(P) = ∫ [ (R_S²/D) 1_{R_P ≥ R_S} − (κ/3) min(R_P,R_S)³ ] dd,

over the directions d pointing into P. Put E(y) = ρ_t^{-3}[R_S²/D + (κ/3)(ρ_t³ − R_S³)], ν = min(1, min_y E), κ′ = κ/ν and R̂ = R_P/ρ_t. Since R_S ≤ ρ_t, for each d

    integrand ≥ ν ρ_t³ · (1 − κ′/3) if R̂ ≥ 1,    ≥ −ν ρ_t³ (κ′/3) R̂³ if R̂ < 1.

(If R_P ≥ R_S and R̂ ≥ 1 the integrand is ρ_t³(E − κ/3) ≥ ρ_t³(ν − κ/3). If R_P ≥ R_S and R̂ < 1 it is ≥ −(κ/3)R_S³ ≥ −(κ/3)R_P³. If R_P < R_S it is −(κ/3)R_P³ and R̂ < 1.)

The facets of P not containing z — at most three — are seen from z under spherical triangles Δ_j, which fill the set of directions pointing into P. On Δ_j, R̂ = b_j′/cos φ, b_j′ > 0. So with G^{κ′}_b the function of Section 2 for κ′,

    J(P) ≥ −3νρ_t³ m(κ′) = −3κρ_t³ μ(κ′),   m(κ′) = sup_{b>0,Δ} ∫_Δ(−G^{κ′}_b) (≥ 0),   μ(κ′) = m(κ′)/κ′.   (6.1)

**Minimum of E.** With ′ = d/dy, D′ = t²y/D, R_S′ = −tR_S/D, one finds E′ = ρ_t^{-3}(tR_S²/D²)·Q(y), Q = −2 − ty/D + κR_S D. Here y/D is increasing and (R_S D)′ = −(t/D)(D − ty)² ≤ 0, so Q is nonincreasing, E is monotone or increasing-then-decreasing, and min E = min(E(0), E(1)). E(0) = 1/ρ_t² ≥ 1. So with a(t) = (1−t)²/ρ_t³ = (1−t)^{1/2}(1+t)^{-3/2},

    1/κ′ = min(1/κ, E(1)/κ),    E(1)/κ = a(t)(1/κ − (1−t)/3) + 1/3.                         (6.2)

**Bounds for μ.** (α) −G^{κ′}_b/κ′ equals b³/(3cos³φ) or 1/3 − 1/κ′, so μ is nondecreasing. (β) In every case ∫_Δ(−G^{κ′}_b) ≤ 2π[κ′bρ²/6 + (κ′/3 − 1)⁺] for b < 1, and ≤ 2π(κ′/3 − 1)⁺ for b ≥ 1, because a spherical triangle has area ≤ 2π and −G is ≤ (κ′/3 − 1)⁺ outside C. So μ(κ′) ≤ 2π[1/(9√3) + (1/3 − 1/κ′)⁺]. (γ) For 0 < κ′ ≤ 2 apply Sections 3–4 with κ′, λ′ = 0, c′ = 1 − κ′/3 > 0: (4.1) holds, M > 0 = max(0,λ′π/3) (take ℓ = ℓ_c, b = 1/√3: then T lies in the closure of C and Φ > 0), so by Proposition 5 and Lemma 1, m(κ′) = 6Φ at the unique solution β of (3.2) with κ′, c′, evaluated by (3.3). (δ) Trivially J(P) ≥ −κv(P) ≥ −κ(2π/3)ρ_t³, as P ∩ B lies in directions y ≥ 0 and R_S ≤ ρ_t.

**Comparison.** Let j(κ) = −J₀/κ = 4(6Φ₀ − πλ)/κ. It is nondecreasing in κ: by Corollary 2 and (2.1) applied to each T_b (0 < b < 1), J_κ(T_b) ≥ J₀, so j(κ) = max_b (v(T_b) − s(T_b)/κ), a maximum of nondecreasing functions; and j(κ) ≥ v(T_{1/3}) = 8√3/27. **(V4)**: for all κ ∈ (0,3) and t ∈ [0,1),

    min{ 3ρ_t³ μ̄(κ′), (2π/3)ρ_t³ } < j(κ),                                               (6.3)

where μ̄ is the bound from (γ) for κ′ ≤ 2 and from (β) for κ′ > 2. Hence J(P) > −κ j(κ) = J₀. The largest ratio of the two sides found on the verification grid is 0.978, near κ = 0, t = 0, where the true limit of the ratio is (1/2)/(8√3/27) ≈ 0.974.

This proves (Main), hence the Theorem for 1/3 < b₀ < 1/√3. *Equality:* if v(P) = v(T_{b₀}) and s(P) = s(T_{b₀}) then J(P) = J₀, so 0 ∈ int P, and by the equality case of the Cell Theorem b_i = b₀ and Δ_i is regular with centre u_i and inradius h₀. The centres of adjacent Δ_i are symmetric about their common edge, so all angles between the u_i equal 2h₀ and P is congruent to T_{b₀} about 0. ∎

## 7. The range 1/√3 ≤ b₀ < 1

This is the argument of the earlier note, specialised to n = 3 and rechecked. Here θ₀ = arccos b₀ satisfies 2θ₀ ≤ arccos(−1/3), so the four caps cut off by T_{b₀} have disjoint interiors. Let a be the area of a spherical cap of height 1 − b (a = 2π(1−b)) and F(a) = π(1−b)²(2+b)/3 the volume of the ball cap; F(0) = 0, F′(a) = (1−b²)/2, so F is convex on [0,2π], F(2π) = 2π/3 and F(a) ≤ a/3 there. Let a₀ = 2π(1−b₀): T_{b₀} omits area 4a₀ and volume 4F(a₀). Let ℓ(a) = F(a₀) + F′(a₀)(a − a₀), slope (1−b₀²)/2 ≤ 1/3. So ℓ ≤ F ≤ a/3 on [0,2π], and ℓ(a) ≤ a/3 also for a ≥ 2π.

Let P = ∩{⟨u_i,x⟩ ≤ b_i} with v(P) = v(T_{b₀}) > 0, so b_i > −1. For b_i < 1 let θ_i = arccos b_i and C_i the open cap of radius θ_i about u_i. Assign x ∈ ∪C_i to D_i if i is the least index minimising d(x,u_i) − θ_i; then D_i ⊂ C_i, and by the triangle inequality D_i contains with x the geodesic from u_i to x. Put a_i = σ(D_i) (a_i = 0 if b_i ≥ 1). The volume of B∖P in directions of D_i is at least ℓ(a_i):

* b_i < 0: every point rx, x ∈ D_i, 0 < r ≤ 1, has ⟨u_i,rx⟩ > b_i, so the volume is a_i/3 ≥ ℓ(a_i).
* 0 ≤ b_i < 1: on the ray at angle φ < θ_i from u_i the omitted length contributes f(φ) = (1 − b_i³/cos³φ)/3, nonincreasing in φ. In each azimuth D_i is an initial interval, so the average of f over it with weight sin φ is at least its average over (0,θ_i). So the volume is at least a_i F(A_i)/A_i, A_i = σ(C_i) ≤ 2π, and this is ≥ F(a_i) ≥ ℓ(a_i) by convexity, F(0) = 0 and a_i ≤ A_i.
* b_i ≥ 1: 0 = F(0) ≥ ℓ(0).

Summing, 4F(a₀) = |B∖P| ≥ Σℓ(a_i) = 4F(a₀) + F′(a₀)(Σa_i − 4a₀), so the omitted area Σa_i of P is at most 4a₀, i.e. s(P) ≥ s(T_{b₀}). ∎

## 8. What the script checks

`python3 verify_d3.py` (needs python-flint; about 2 s). Expected output: five lines (V1), (V2), (V3), (V4), (V5), each ending in `True`, and "worst ratio in (V4): 0.9775…". All comparisons are between arb balls at 100 bits; near δ = 0, where all quantities vanish, Taylor coefficients on whole subintervals (arb power series) are used.

* (V1) H > 0 on (0,π/3). One variable.
* (V2) λ ≥ 0 if κ ≤ 2, and λ ≥ −0.005κ. One variable. (δ = π/3 − β₀; κ increases with δ; κ > 2 at δ = 0.71.)
* (V3) inequalities (5.1). One variable, δ ∈ [0.70, π/3], κ < 2 at δ = 0.70.
* (V4) inequality (6.3). Two variables (δ,t) on a 500 × 500 grid; monotonicity of μ and j reduces each cell to its corners; μ is tabulated at 300 values κ′ ≤ 2 by certified bisection of (3.2).
* (V5) 6Φ₀ > 2πmax(λ,0) and Φ₀ > 0. One variable.

## 9. Steps most worth a referee's attention

1. Lemma 3 (first variation and the sign-change argument), in particular the exclusion of hemispheres and lunes, and the use of hypothesis (4.1).
2. Lemma 4 and case (iii) of Section 5 (two different edge heights): this is the only place where non-regular critical triangles are excluded.
3. Section 6: the pointwise comparison of the integrand with a unit-ball problem of parameter κ′, and the 2.2% margin in (V4).
4. The formula (3.2) and the reduction of (b) to H > 0.

Floating-point checks made independently of the proof: the constrained problem was minimised numerically from random, near-regular and near-degenerate starts (no competitor below the regular one); the Cell Theorem was minimised directly over triangle and plane for b₀ = 0.36, 0.42, 0.48, 0.54, always returning the regular configuration; (3.3), Φ and j were compared with direct geometric evaluation of s and v.

## Remarks added after the review

An independent AI referee rederived every step by hand and found no gap ([report](../tanner-review/REPORT.md)). The result
is for **dimension three only**; Tanner's Conjecture 1 is stated for all n and stays open for n ≥ 4 in the overlapping
range. This is not human peer review. The referee's remarks, which are part of this document:

- **Statement.** The page image of p. 615 of Tanner's paper matches the quotation (direction of the inequality, equal
  integrals, S arbitrary with only the regular simplex centred). A degenerate S is not a simplex and is not claimed.
- **Reduction.** κ depends only on the reference tetrahedron, so J(P) ≥ J₀ gives the constrained statement at once; no
  Jensen or concavity step over the four cells is needed, because λ is a linear multiplier for area and the four areas
  sum to 4π.
- **Lemma 3.** Where two constraints coincide they are rotated together. In the hemisphere case a second hemisphere
  containing the cap exists because θ_b < π/2.
- **Section 6.** The value 0.978 printed by the script is a grid value. The true supremum of the ratio is its limit as
  κ → 0, (1/2)/(8√3/27) = 0.9743, so the margin of about 2.5% does not close as the grid is refined.
- **Second certificate.** The referee's own `cert.py` (different derivatives, a different formula for Φ, adaptive
  bisection, ball arithmetic) certifies the same five inequalities; the coordinating session reran it.
- **Tests** (floating point, evidence only): 1.52 million random tetrahedra in the overlapping range, including flat ones,
  near-regular ones and ones not containing the origin, with no violation; local minimisation at seven volumes returning
  the regular tetrahedron.
- **To check and cite before novelty is claimed:** the classical "moment theorem" literature for polyhedra with few
  faces, which is the closest ancestor of the Cell Theorem and which the referee could not read: L. Fejes Tóth;
  A. Florian, *Integrale auf konvexen Polyedern*, Period. Math. Hungar. 1 (1971), 243–278; Florian's chapter in the
  Handbook of Convex Geometry (1993). Also: an apparently earlier version of arXiv:2612.06442 (Conjecture 2 only) is
  Zenodo record 24578404. Nothing settling Conjecture 1 for n ≥ 3 was found (web, arXiv, hexagonmath.org, Zenodo, zbMATH,
  OpenAlex by title; Crossref not covered).
