# Tanner's Conjecture 1 in dimension four: a middle range of the overlapping case, and a dimension-reduction step

*AI-generated research draft. Not peer reviewed. Computer-assisted: three explicit inequalities in one or two real variables are checked in ball arithmetic by `verify_d4.py`. The proof uses the three-dimensional theorem of `../tanner/PROOF.md` as input and is only as reliable as that theorem.*

## 0. Source question, verdict, what is and is not claimed

**Source.** R. M. Tanner, *Some content maximizing properties of the regular simplex*, Pacific J. Math. 52 (1974), 611–616, p. 615, <https://msp.org/pjm/1974/52-2/pjm-v52-n2-p31-p.pdf#page=6>. S is an arbitrary n-simplex, Ŝ a regular simplex centred at the origin, s(r) the (n−1)-measure of {X ∈ S : |X| = r}, ŝ(r) the same for Ŝ.

> *Conjecture 1.* If ∫₀^{r₀} ŝ(r)dr = ∫₀^{r₀} s(r)dr then ŝ(r₀) ≦ s(r₀).

S need not contain the origin; the size of Ŝ is free. Let b₀ = (inradius of Ŝ)/r₀. Known in this repository: n = 2 and n = 3 completely (n = 3: `../tanner/PROOF.md`); n ≥ 4 for b₀ ≤ 1/n (trivial) and b₀ ≥ √((n−1)/(2n)) (caps cut off by the facets do not overlap). Open: 1/n < b₀ < √((n−1)/(2n)); for n = 4 this is 0.25 < b₀ < 0.6123….

**Verdict: PARTIAL.**

**Theorem A (n = 4).** Let S be a 4-simplex, and Ŝ a centred regular 4-simplex with ∫₀^{r₀}ŝ = ∫₀^{r₀}s.
(i) If 0.35 ≤ b₀ ≤ 0.483, then ŝ(r₀) ≤ s(r₀).
(ii) If 0.325 ≤ b₀ ≤ 0.483 and 0 is an interior point of S, then ŝ(r₀) ≤ s(r₀).
In both cases equality holds only if S is congruent to Ŝ by an orthogonal map.

**Theorem B (all n ≥ 3, conditional).** If Conjecture 1 holds in dimension n−1, then in dimension n the statement at b₀, for simplices with 0 in the interior, follows from an inequality for a function of two real variables, provided the area multiplier λ(b₀) is ≥ 0 (Section 3). Simplices with 0 not in the interior are covered whenever one explicit integral inequality holds (Section 5).

**Not claimed.** Conjecture 1 for n = 4 remains open for 0.25 < b₀ < 0.35 and 0.483 < b₀ < √(3/8) (part (ii) shrinks the first gap to 0.25 < b₀ < 0.325 for simplices with 0 inside). Nothing unconditional is proved for n ≥ 5. No counterexample was found. Section 7 shows that the direct four-dimensional analogue of the three-dimensional Cell Theorem is *false* at b₀ = 0.26, so the first gap cannot be closed by certifying more of the same.

## 1. Notation

Scale r₀ = 1. Let n ≥ 3, m = n−1, B the closed unit ball of Rⁿ, 𝕊 = ∂B, σ its surface measure. For a simplex P: s(P) = σ(P ∩ 𝕊), v(P) = |P ∩ B|. T_b is the centred regular n-simplex with inradius b.

In R^m: B_r is the centred ball of radius r, T̂_τ the centred regular m-simplex with inradius τ (circumradius mτ), and for a set D

    V_D(r) = |D ∩ B_r|,   s_D(r) = H^{m−1}(D ∩ ∂B_r),   V̂(τ,r) = V_{T̂_τ}(r),   ŝ(τ,r) = s_{T̂_τ}(r).

For an m-simplex D, s_D is continuous (a hyperplane meets a sphere centred at 0 in a set of measure 0 on it), so V_D is C¹ with V_D′ = s_D.

**Hypothesis (H_m).** Conjecture 1 holds in dimension m: if V_D(r) = V̂(τ,r) then s_D(r) ≥ ŝ(τ,r), for all m-simplices D and all r, τ > 0. For m = 3 this is the theorem of `../tanner/PROOF.md`.

**Multipliers.** Fix b₀ ∈ (1/n, 1), ρ₀² = 1−b₀², and κ > 0. Write w = 1 − κ/n, and let λ be a real number, c = w − λ. For 0 < b < 1 put R₀(b) = √(1−b²)/b and

    h(r) = (1+r²)^{−n/2},
    F_b(r) = λ h(r) + κ bⁿ/n   (r < R₀(b)),       F_b(r) = −c h(r)   (r ≥ R₀(b)).            (1.1)

For b ≥ 1 put F_b = −c h.

## 2. The monotonicity lemma

**Lemma 1.** Assume (H_m). Let D be an m-simplex, R > 0 and V_D(R) > 0. There is τ ∈ (0,R] with V_D(R) = V̂(τ,R),

    V_D(r) ≤ V̂(τ,r) for r ≤ R,      V_D(r) ≥ V̂(τ,r) for r ≥ R.                            (2.1)

*Proof.* For fixed r, V̂(·,r) is strictly increasing on [0,r] from 0 to |B_r|, with ∂_τV̂ > 0 on (0,r) (∂_τV̂ is the total area of the part of the facets of T̂_τ in B_r), and V̂ is C¹ in {0 < τ < r}.

Let I = {r > 0 : 0 < V_D(r) < |B_r|}. If 0 ∈ int D, let a be the largest radius with B_a ⊂ D; then V_D = |B_r| for r ≤ a and I = (a,∞). If 0 ∉ D, let a be the distance from 0 to D; V_D = 0 for r ≤ a, I = (a,∞). If 0 ∈ ∂D, I = (0,∞) and a := 0. On I define τ(r) ∈ (0,r) by V̂(τ(r),r) = V_D(r). By the implicit function theorem τ is C¹ and

    ∂_τV̂(τ(r),r) τ′(r) = s_D(r) − ŝ(τ(r),r) ≥ 0

by (H_m). So τ(·) is nondecreasing on I.

*R ∈ I.* Take τ = τ(R). For r ∈ I (2.1) follows from the monotonicity of τ(·) and of V̂(·,r). For r ≤ a: if 0 ∉ int D, V_D(r) = 0. If 0 ∈ int D, then V_D(r′) → |B_a| as r′ ↓ a, hence τ(r′) → a, so τ ≥ a ≥ r and V̂(τ,r) = |B_r|. So (2.1) holds.

*R ∉ I.* Then, V_D(R) being positive, 0 ∈ int D and R ≤ a. Take τ = R. For r ≤ a, V_D(r) = |B_r| ≥ V̂(τ,r), with equality for r ≤ R. For r > a, τ(r) ≥ a ≥ R as above, so V_D(r) ≥ V̂(R,r). ∎

**Lemma 2.** Assume (H_m), λ ≥ 0, c ≥ 0, κ > 0, 0 < b < 1. For every m-simplex D, either ∫_D F_b(|y|)dy ≤ 0, or

    ∫_D F_b(|y|)dy ≤ ∫_{T̂_τ} F_b(|y|)dy    for some τ ∈ (0,R₀(b)].                          (2.2)

*Proof.* Let R = R₀(b). If V_D(R) = 0 the integral is −c∫_D h ≤ 0. Otherwise take τ from Lemma 1. On (0,R), F_b is C¹ and nonincreasing (λ ≥ 0), and

    ∫_{D∩B_R}F_b = ∫₀^R F_b dV_D = F_b(R−)V_D(R) + ∫₀^R V_D(r)(−F_b′(r))dr.

Since V_D(R) = V̂(τ,R) and V_D ≤ V̂(τ,·) on (0,R), this is at most the same expression for T̂_τ. On (R,∞), as V_D is bounded and h → 0,

    ∫_{D∖B_R} h = −h(R)V_D(R) + ∫_R^∞ V_D(r)(−h′(r))dr,

which is at least the same expression for T̂_τ, as h′ < 0. Multiply by −c ≤ 0 and add. ∎

## 3. Reduction of simplices with 0 in the interior (Theorem B)

Let P = ∩_{i=0}^{n}{⟨u_i,x⟩ ≤ b_i} be an n-simplex, |u_i| = 1, 0 ∈ int P, so all b_i > 0. Let F_i be the facets and Δ_i = {x ∈ 𝕊 : R₊x meets F_i}. The Δ_i cover 𝕊 with overlaps of measure 0. A ray in direction x ∈ Δ_i leaves P at distance t = b_i/⟨u_i,x⟩, so by polar coordinates

    s(P) − κ v(P) = Σ_i ∫_{Δ_i} G_i dσ,   G_i(x) = 1_{t ≥ 1} − (κ/n) min(t,1)ⁿ.            (3.1)

So G_i = −(κ/n) b_iⁿ/⟨u_i,x⟩ⁿ where ⟨u_i,x⟩ > b_i, and G_i = w elsewhere.

*Chart.* Since ⟨u_i,·⟩ > 0 on Δ_i, use y = x/⟨u_i,x⟩ − u_i ∈ u_i^⊥ ≅ R^m. Then ⟨u_i,x⟩ = (1+|y|²)^{−1/2}, dσ = h(|y|)dy, and Δ_i is mapped onto D_i = b_i^{−1}(F_i − b_iu_i), an m-simplex. The condition ⟨u_i,x⟩ > b_i is |y| < R₀(b_i) (never satisfied if b_i ≥ 1). Hence (λ − G_i)h = F_{b_i} from (1.1) and

    λσ(𝕊) − (s(P) − κv(P)) = Σ_i ∫_{D_i} F_{b_i}(|y|)dy.                                    (3.2)

Put Ψ(b,τ) = ∫_{T̂_τ}F_b. For P = T_{b₀} all D_i equal T̂_{τ₀}, where τ₀ = √((n+1)/(n−1)) (the facet of T₁ has circumradius √(n²−1), hence inradius √(n²−1)/(n−1)). Let Ψ₀ = Ψ(b₀,τ₀). So λσ(𝕊) − J₀ = (n+1)Ψ₀ with J₀ = s(T_{b₀}) − κv(T_{b₀}).

**Theorem B.** Assume (H_{n−1}), κ > 0, λ ≥ 0, c ≥ 0, Ψ₀ ≥ 0 and

    Ψ(b,τ) ≤ Ψ₀    for all 0 < b < 1, 0 < τ ≤ R₀(b).                                        (3.3)

Then s(P) − κv(P) ≥ J₀ for every n-simplex P with 0 ∈ int P. In particular v(P) = v(T_{b₀}) implies s(P) ≥ s(T_{b₀}).

*Proof.* By Lemma 2 (and trivially if b_i ≥ 1) each integral in (3.2) is ≤ Ψ₀. ∎

**Equality.** Suppose moreover λ > 0, c > 0, Ψ₀ > 0 and equality in (3.3) only at (b₀,τ₀). If s(P) − κv(P) = J₀, then each integral in (3.2) equals Ψ₀ > 0, so b_i = b₀ and the τ of Lemma 2 is τ₀; in the proof of Lemma 2 F_b′ < 0 and h′ < 0 force V_{D_i} = V̂(τ₀,·) on (0,∞). So D_i ⊃ B_{τ₀} and D_i has the volume of T̂_{τ₀}. Among m-simplices containing B_{τ₀} the regular circumscribed ones are the only ones of least volume, so D_i is congruent to T̂_{τ₀} by an orthogonal map. Hence all ridges F_i ∩ F_j are seen from 0 with the angle arctan τ₀ between u_i and the foot of the perpendicular from 0 to the ridge, and the same for u_j; the foot lies in the span of u_i,u_j, so all angles between u_i and u_j are equal. With b_i = b₀ this gives P = T_{b₀} up to an orthogonal map.

## 4. Dimension four, 0 ∈ int P: verification of (3.3)

Now n = 4, m = 3. For 1/3 ≤ x ≤ 1 let T̂_x ⊂ R³ be the regular tetrahedron with inradius x and

    p(x) = area(T̂_x ∩ ∂B₁),  q(x) = |T̂_x ∩ B₁|,  α(x) = area of (facet of T̂_x) ∩ B₁,  k(x) = p(x)/q(x).

**Formulas.** The facet is a regular triangle with inradius √2x, the disc cut by its plane has radius √(1−x²). Put u = √(max(1−3x²,0)), tan β = u/(√2x) (β is half the angle of each arc of the circle outside the triangle). Then

    α = (1−x²)(π − 3β) + 3√2 x u,      q = (p + 4xα)/3,      p(1/3) = 0,
    p′ = 8π − 24β,   q′ = 4α.                                                               (4.1)

(q: cones from 0. q′: motion of the four facets. p′: a plane section moving by dx sweeps the area dx·(arc length)/√(1−x²) on the sphere; the arcs inside one facet have total angle 2π − 6β.) Closed form, used by the script: p = 4π(2x−1) for x ≥ 1/√3 and p = 4π(2x−1) + 12(π − A − 2Θx) for 1/3 < x < 1/√3, cos A = (−1/3−x²)/(1−x²), cos Θ = (4/3)x/(√(1−x²)√(8/9)). [Inclusion–exclusion: four caps of area 2π(1−x), six lenses, no triple overlaps since the common part of three outer half-spaces is at distance ≥ 3x > 1 from 0. By Gauss–Bonnet the lens of two caps has area 2π − 2A − 4Θx: exterior angles A, and two arcs of half-angle Θ with geodesic curvature integral 2Θx each.]

**Lemma 3.** p and q are increasing on [1/3,1], and k is strictly increasing on [1/3,1] from 0 to 3.

*Proof.* p′,q′ > 0 on (1/3,1), as β < π/3 there. For 1/3 < x < 1/√3, with cos β = √2x/√(1−x²),

    p′/q′ = 2(π/3−β)/((1−x²)(π/3−β + sin β cos β)).

Here 1/(1−x²) increases in x, β decreases in x, and δ/(δ+sin β cos β), δ = π/3−β, is strictly decreasing in β (`../tanner/PROOF.md`, Section 1: the function k(β) there). So p′/q′ is strictly increasing; for x ≥ 1/√3 it is 2/(1−x²), increasing, and it is continuous at 1/√3. As p(1/3) = 0, p(x) = ∫_{1/3}^x (p′/q′)q′ < (p′/q′)(x)·(q(x) − q(1/3)) < (p′/q′)(x) q(x), so (p/q)′ > 0. Finally k(1) = 4π/(4π/3) = 3. ∎

Extend k by 0 on [0,1/3] and by 3 on [1,∞).

**Choice of κ, λ.** Let x₀ = b₀τ₀/ρ₀ = √(5/3) b₀/√(1−b₀²), which increases with b₀, and

    κ = k(x₀)/ρ₀² = k(x₀)(1 + 3x₀²/5).                                                      (4.2)

κ is increasing in b₀. The multiplier c is defined in (4.5) below and λ = w − c, w = 1 − κ/4.

**The variable b.** Write ρ² = 1−b², R₀ = ρ/b, x = τ/R₀ = τb/ρ. Then

    Ψ(b,τ) = λσ_τ − w O + (κ/4) b⁴ V̂(τ,R₀),   σ_τ = ∫_{T̂_τ}h,   O = ∫_{T̂_τ∖B_{R₀}}h.

Using h(R₀) = b⁴, dR₀/db = −1/(b²ρ), ŝ(τ,R₀) = R₀²p(x), V̂(τ,R₀) = R₀³q(x) (for x ≥ 1 with p = 4π, q = 4π/3; for x ≤ 1/3 with p = 0):

    ∂_bΨ = (w + κ/4) b⁴ ŝ dR₀/db + κb³V̂ = ρ q(x) [κρ² − k(x)].                              (4.3)

Let 0 < κ < 3. For fixed τ, as b runs through (0,1), κρ² decreases strictly from κ to 0, x increases from 0 to ∞ and k(x) is nondecreasing from 0 to 3. So the bracket has exactly one zero b*(τ), Ψ(·,τ) increases before and decreases after it, and

    Ψ(b,τ) ≤ Ψ*(τ) := Ψ(b*(τ),τ),  with equality only for b = b*(τ).

At b*, x ∈ (1/3,1) and k(x) = κρ² < κ. Conversely let x_κ ∈ (1/3,1) be defined by k(x_κ) = κ. For x ∈ (1/3,x_κ) put

    ρ² = k(x)/κ,   b² = 1 − k(x)/κ,   τ = xρ/b.                                             (4.4)

τ is a C¹ strictly increasing function of x with range (0,∞). So (4.4) parametrises all pairs (b*(τ),τ). By (4.2), x = x₀ gives (b₀,τ₀).

**The variable τ.** Let E = ∫_f h, where f is a facet of T̂_τ, and E_in = ∫_{f∩B_{R₀}}h; a point of f∩B_{R₀} contributes to ∂_τΨ the density λh + κb⁴/4 = (−c+w)h + κb⁴/4 and other points −ch. Since ∂_bΨ = 0 at b*,

    dΨ*/dτ = ∂_τΨ = 4E·(Y − c),    Y = [w E_in + (κ/4) b⁴ |f∩B_{R₀}|]/E.

*Computation of Y as a function Y(κ,x).* f is a regular triangle with inradius a = √2τ at distance τ from 0. Put M = b²+x²ρ², e² = b²+3x²ρ², g = √2x/e. Then 1+τ² = M/b², 1+τ²+a² = e²/b², R₀² − τ² = ρ²(1−x²)/b². Polar coordinates in the plane of f give

    E = (3b²/M) gρ arctan(√3 gρ),
    E_in = (πb²/M)ρ²(1−x²) − 3(b²/M)[β ρ²(1−x²) − gρ arctan(gρ tan β)],
    |f∩B_{R₀}| = (ρ²/b²) α(x),

(the bracket is the part of the disc outside the triangle: 6·½∫₀^β[(1+τ²+a²sec²ψ)^{−1} − b²]dψ; it vanishes for x ≥ 1/√3). Therefore

    Y(κ,x) = { w[(1−x²)(π − 3β) + (3g/ρ) arctan(gρ tan β)] + κMα(x)/4 } / { (3g/ρ) arctan(√3gρ) },   (4.5)
    where ρ² = k(x)/κ, b² = 1−ρ²;    c := Y(κ,x₀).

By (4.5), Y > 0, so c > 0.

**Verified inequalities** (ball arithmetic, Section 6):

* **(V1)** For 0.325 ≤ b₀ ≤ 0.483: 0 < κ < 3 and λ = 1 − κ/4 − Y(κ,x₀) > 0.
* **(V2)** For all κ ∈ [κ(0.325), κ(0.483)] and x ∈ [1/3,1]: k(x) > κ, or ∂_xY(κ,x) < 0, or Y(κ,x) > 1 − κ/4.

**Proposition 4.** For 0.325 ≤ b₀ ≤ 0.483, (3.3) holds with equality only at (b₀,τ₀), and Ψ₀ > 0.

*Proof.* By (V1), c = w − λ < 1 − κ/4. On (1/3,x_κ) we have k < κ by Lemma 3, so by (V2) at every zero x of Y(κ,·) − c, ∂_xY < 0. A continuous function on an interval that is differentiable with negative derivative at each of its zeros has at most one zero. x₀ is a zero (x₀ < x_κ as k(x₀) = κρ₀² < κ). So Y > c for x < x₀ and Y < c for x > x₀, and Ψ* is strictly increasing up to τ₀ and strictly decreasing after τ₀. As Ψ*(τ) → 0 for τ → 0 (0 ≤ (κ/4)b⁴V̂ and all terms are bounded by a constant times |T̂_τ|), Ψ₀ = Ψ*(τ₀) > 0. ∎

(Y is C¹ in x on (1/3,1), also at 1/√3: near u = 0 the function α, p and the bracket differ from smooth functions of x by u³ times smooth functions; formula (6.1).)

*Proof of Theorem A(ii).* Theorem B with (H₃) = `../tanner/PROOF.md`, (V1) and Proposition 4; for equality see the end of Section 3. ∎

## 5. Simplices with 0 not in the interior

Let n ≥ 3 and assume (H_{n−1}). For k > 0 let

    j_{n−1}(k) = max_{0≤b≤1} ( v(T̂_b) − s(T̂_b)/k ),

where v,s refer to the unit ball and sphere of R^{n−1}. It is nondecreasing in k. By (H_{n−1}), v(Q) − s(Q)/k ≤ j_{n−1}(k) for every (n−1)-simplex Q: choose b ∈ (0,1] with v(T̂_b) = v(Q); then s(Q) ≥ s(T̂_b).

**Lemma 5.** Let P be an n-simplex with 0 ∉ int P, and μ > 0. With ρ_h = √(1−h²),

    v(P) − s(P)/μ ≤ ∫₀¹ ρ_h^{n−1} j_{n−1}(μρ_h²)dh.                                          (5.1)

*Proof.* Some facet has the form F₁ ⊂ {⟨u,x⟩ = b₁}, P ⊂ {⟨u,x⟩ ≤ b₁}, with b₁ ≤ 0. For 0 < h < 1 let P_h = P ∩ {⟨u,x⟩ = −h}, viewed in R^{n−1} with origin −hu. P_h is empty, a point, or an (n−1)-simplex homothetic to F₁. By Fubini and by the coarea formula on 𝕊 (the gradient of ⟨u,·⟩ on 𝕊 has length ρ_h),

    v(P) = ∫₀¹|P_h ∩ B_{ρ_h}|dh,     s(P) = ∫₀¹ H^{n−2}(P_h ∩ ∂B_{ρ_h}) dh/ρ_h.

With Q = P_h/ρ_h the integrand of v(P) − s(P)/μ is ρ_h^{n−1}v(Q) − ρ_h^{n−3}s(Q)/μ = ρ_h^{n−1}[v(Q) − s(Q)/(μρ_h²)]. This is ≤ ρ_h^{n−1}j_{n−1}(μρ_h²), and 0 ≤ j_{n−1} for empty slices. ∎

Consequently, if for some μ > 0

    ∫₀¹ ρ_h^{n−1} j_{n−1}(μρ_h²)dh < v(T_{b₀}) − s(T_{b₀})/μ,                                (5.2)

then v(P) = v(T_{b₀}), 0 ∉ int P, imply s(P) > s(T_{b₀}).

For n = 4, j₃(k) = max_{1/3≤x≤1}(q(x) − p(x)/k) (for b < 1/3 use s = 0 and v ≤ q(1/3)), and moving the five facets,

    s(T_b) = ∫_{1/4}^b 5ρ p(x)db′,   v(T_b) = 25√5/384 + ∫_{1/4}^b 5ρ³q(x)db′,   ρ² = 1−b′², x = √(5/3)b′/ρ.   (5.3)

* **(V3)** For 0.35 ≤ b₀ ≤ 0.483, (5.2) holds for n = 4 with μ = 1.4 κ(b₀). (Largest certified ratio left/right: 0.9815.)

*Proof of Theorem A(i).* If 0 ∈ int S use (ii); otherwise (V3). ∎

## 6. The verification script

    python3 verify_d4.py          # needs python-flint; about 90 s, < 100 MB

Expected output (times vary):

    kappa range 0.2988644749227958 2.1412810811332212
    (V1) (True, 0.00015474959198764307) 3s
    (V3) (True, 0.981489335368325, 's0,v0 at right end', 1.6017640243335933, 1.7166629751505351) 4s
    (V4) b0=0.26: True [1.054 +/- 4.73e-4] 4s
    (V2) (True, 8414) 90s

All comparisons are certified comparisons of arb balls. (V1): the number shown is a lower bound of λ. (V2): 8414 boxes. (V3): the worst ratio; the slice integral is bounded above by a left Riemann sum of a decreasing majorant, j₃ by a table on a grid of 4000 values of x using the monotonicity of p and q, and (5.3) by monotone enclosures on 600 intervals. The floats in the j₃ table are rounded outwards by relative 10⁻¹².

*Regular form of (4.5).* To evaluate Y near x = 1/3 (ρ = 0) and x = 1/√3 (u = 0) the script uses B(v) = ∫₀¹t²/(1+vt²)dt = (1 − arctan(√v)/√v)/v, i.e. arctan y = y − y³B(y²), and

    α = π(1−x²) − 3u³[1/(√2x) − (1−x²)B(u²/2x²)/(2√2x³)],
    Y = { w[π(1−x²)/3 + u³H] + κMα/12 } / { √3 g²(1 − vB(v)) },   v = 3g²ρ²,                 (6.1)
    H = −M/(√2x e²) + (1−x²)B(u²/2x²)/(2√2x³) − gρ²B(ρ²u²/e²)/e³,

obtained from (4.5) by cancelling the terms linear in u: (u/(√2xe²))[2x² − (1−x²)e²] = −u³M/(√2xe²), as e² = 1−ρ²u². ∂_xY and ∂_x∂_κY are computed by exact differentiation rules (second-order dual numbers), using u as the variable for x < 1/√3; on each box a Taylor polynomial of degree 4 at the centre with remainder coefficient evaluated on the whole box is used.

## 7. What stops the method outside the range

* **(V4)** At b₀ = 0.26 (n = 4), with κ, λ as above, λσ(𝕊)/2 > Ψ₀ (ratio 1.054 ± 0.001). Since Ψ(b,τ) → λσ(𝕊)/2 when b → 0 and τ → ∞, (3.3) and the literal analogue "∫_Δ(λ−G_b)dσ ≤ Ψ₀ for all cells" of the three-dimensional Cell Theorem are false there. κ and λ are forced by the condition that the regular cell be critical in b and in τ. This is not a counterexample to the conjecture: a simplex cannot have all its cells nearly hemispherical. In floating point the failure occurs for b₀ < 0.287.
* λ(b₀) changes sign at b₀ ≈ 0.4835 (floating point). For λ < 0 the density F_b increases on (0,R₀) and Lemma 2 breaks: a comparison of V_D and V̂ alone is not sufficient.
* The slicing inequality (5.2) fails, for every μ, for b₀ below ≈ 0.342 (floating point), because the slices are optimised independently.

## 8. Steps most likely to be wrong, and what was checked

1. *Lemma 1* (monotonicity of τ(·), and the end cases R ≤ a, r ≤ a). Every r and every simplex D in R³ occurs, including D not containing 0, so the full strength of (H₃) is used. Test: 4800 random (b,D) for each of b₀ = 0.33, 0.36, 0.42, 0.48, with D in any position and ∫_DF_b evaluated from an independent closed form of s_D: the largest ratio to Ψ₀ was 0.9997; for D = T̂_{τ₀} the ratio was 1 up to 6·10⁻⁶.
2. *Formula (4.5)/(6.1) and (V2).* The function in the script was compared with an independently written quadrature-free version and its first and mixed derivatives with difference quotients (agreement to the accuracy of the quotients).
3. *Lemma 5 and (V3)*, in particular the weight dh/ρ_h and the scaling μρ_h². s(T_b), v(T_b) from (5.3) were compared with Monte Carlo at b = 0.483 (1.6018, 1.7167 against 1.6025, 1.7168), and J(P) ≥ J₀ was tested on random 4-simplices at b₀ = 0.4 (no violation).

These tests are floating point and are not part of the proof.
