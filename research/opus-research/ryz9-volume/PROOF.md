# Ryabogin–Yaskin–Zvavitch, Question 9 for volumes (i = n): the answer is negative for n ≥ 3, n ≠ 4

**AI-generated research draft, 25 December 2026. Not peer reviewed.**

**Verdict. Question 9 with i = n (volumes of slabs) is answered NEGATIVELY in every dimension n ≥ 3 except n = 4, for every t > 0.**
The proof is a text proof: a bifurcation from the ball with small divisors, followed by a Newton iteration. It uses the analytic scheme of
[ryz19](../ryz19/PROOF.md) (Lemmas 1, 3, 6, parts of 5, 7, 8, 10, and the iteration) and the arithmetic Theorem A of [ryz19-dims](../ryz19-dims/PROOF.md), both in this
repository and both checked by AI referees only. What differs is written out here. The present text has not been refereed. The scripts are floating-point sanity checks, not part of the proof.
**Not settled here: n = 2, n = 4, and the intrinsic volumes V_i with i < n.**

**Source.** [RYZ survey, p. 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=6): "*Question 9. Let K and L be origin-symmetric convex bodies in Rⁿ
that contain the Euclidean ball of radius t in their interiors. Suppose that for some i (1 ≤ i ≤ n) V_i(K ∩ S_t(ξ)) = V_i(L ∩ S_t(ξ)), ∀ξ ∈ S^{n−1}. Is it true that K = L?*"
Here S_t(ξ) = {x : |⟨x,ξ⟩| ≤ t}. (Also Question 2.6 of [arXiv:1201.0544](https://arxiv.org/abs/1201.0544); the case i = n is "Conjecture 2" of
[arXiv:2603.00002](https://arxiv.org/abs/2603.00002), which says it is known for polytopes by Yaskin–Yaskina.)

> **Theorem.** Let n ≥ 3, n ≠ 4, t > 0. There are two different origin-symmetric convex bodies K ≠ L in Rⁿ, bodies of revolution about the same axis with real-analytic
> boundaries of positive curvature, both containing tBⁿ in their interiors, with vol_n(K ∩ S_t(ξ)) = vol_n(L ∩ S_t(ξ)) for all ξ ∈ S^{n−1}.
>
> More precisely there are h ∈ (0,1) and an even L₀ ≥ 4 such that for all small ε > 0 one can take t = h (then scale) and radial functions
> 1 + ε(Z_{L₀}(ξ₁)+ψ(ξ₁)) + O(ε²) for K and 1 + εψ(ξ₁) + O(ε²) for L, with the same bounded zonal polynomial ψ (depending on ε).

**Three ideas.** (1) We do not look for a body with *constant* slab volume. The comparison body L = L_y is an explicit body depending on three real parameters y; the parameters freeze the
rotation number of the chord map, the constant κ in the small divisors, and the solvability condition in the resonant degree. So nothing has to be solved for L, and no parameter is excluded
during the iteration. (2) The derivative of a cap volume in the direction of the plane is a first moment of a section. In terms of the *derivative* of the normal displacement it is a section
operator in dimension n+2, plus a term of the same order multiplied by a small function. (3) The resonance is therefore a zero of a Gegenbauer polynomial of dimension n+2 and *odd* prime
degree p, where ryz19-dims applies. The body is perturbed in the *even* degree L₀ = p+1, which is compatible with origin symmetry.

**Notation.** λ = (n−2)/2, λ′ = λ+1. Z_l = C_l^λ/C_l^λ(1) (dimension n), W_l = C_l^{λ+1}/C_l^{λ+1}(1) (dimension n+2). ν_θ = (cos θ, sin θ), ν′_θ = (−sin θ, cos θ).
⟨·⟩ is the mean over a period, s = sin a, κ_m the volume of B^m. Constants C, P depend only on n, a, L₀, 2i, 2j unless said otherwise. The norms ‖·‖_ρ on strips, "polynomial loss", T_{±a},
f_± = f(x±a), U_± = diag(e^{±ika}), D = diag(k), |A|_ρ and the class 𝒮_ρ with *symbols* (α₀,α₁) are those of ryz19, Sections 2 and 3.

**The angle.** Theorem A of ryz19-dims, applied in dimension n+2 (which is ≥ 5), gives an odd prime p and h = cos a ∈ (0,1) with
 (R1) W_p(h) = 0; (R2) W_l(h) ≠ 0 for all l ≥ 0, l ≠ p; (R3) a/π is irrational.
(Example: n = 3, p = 3, h² = 3/7.) Put **L₀ = p+1**, even and ≥ 4. h is algebraic, so Lemma 1 of ryz19 holds: |sin(ma)| ≥ γ₀|m|^{−τ}, m ≠ 0.

## 1. Gegenbauer facts

With k = l+λ:
(1.1) Z_l′ = ((k²−λ²)/(2λ+1)) W_{l−1}; d/dσ[(1−σ²)^{λ+1/2}W_{l−1}(σ)] = −(2λ+1)(1−σ²)^{λ−1/2}Z_l(σ) (l ≥ 1);
(1.2) Z_l = [(k+λ)(k+λ+1)W_l − (k−λ)(k−λ−1)W_{l−2}]/(2k(2λ+1)) (from C_l^λ = (λ/k)(C_l^{λ+1}−C_{l−2}^{λ+1})).

**Asymptotics.** Z_l(h) = c_n k^{−λ}(e^{iφ_k}P_k + c.c.), φ_k = ka−πλ/2, P_k = 1 + i r_n/k + O(k^{−2}), **r_n = ½λ(λ−1)cot a**, c_n = (Γ(2λ)/Γ(λ))(2s)^{−λ}.
*Proof.* This is (1.1) of ryz19 (Darboux); we need the constants. With q = e^{−2ia} the generating function (1−ze^{ia})^{−λ}(1−ze^{−ia})^{−λ} is, near z = e^{−ia}, (1−q)^{−λ}w^{−λ}(1−λwq/(1−q)+…),
w = 1−ze^{ia}. The coefficient of z^l in w^{−λ+1} is that in w^{−λ} times (λ−1)/(l+λ−1). The Gamma quotient from w^{−λ} and from C_l^λ(1) is Γ(k)/Γ(k+λ) = k^{−λ}(1−λ(λ−1)/(2k)+O(k^{−2})). So
P_k = 1−(λ(λ−1)/k)(½+q/(1−q))+… = 1−(λ(λ−1)/(2k))(1+q)/(1−q)+…, and (1+q)/(1−q) = −i cot a. ∎
In dimension n+2 the index is again k = (l−1)+λ′ = l+λ, and W_{l−1}(h) = c k^{−λ′}d*_k, d*_k = e^{iφ′_k}P′_k + c.c., φ′_k = φ_k−π/2, with first-order constant
(1.3) r := r_{n+2} = ½λ(λ+1)cot a, r_n − r = −λ cot a, c := c_{n+2}, c_n/c = s/(2λ+1).
As in ryz19 the P_k, P′_k are *defined* so that these formulas are exact. The phases are c_± = e^{∓iπλ′/2} (dimension n+2) and c^n_± = e^{∓iπλ/2} = ±i c_±.

## 2. Meridians and the first moment of a section

**Meridians** γ = (X,Y) are as in ryz19 (X even, Y odd, analytic, near γ*(u) = (cos u, sin u)), and in addition **γ(u+π) = −γ(u)**, so K_γ is origin-symmetric. S, N, ℓ, e(x), n(x) = ν_{θ(x)}, q(x), τ_±
are as there: the line {z·n(x) = q(x)} joins γ(x−a) and γ(x+a), and e = (−n₂,n₁) = ν′_{θ(x)}. We have n(x+π) = −n(x), q(x+π) = q(x), θ(x+π) = θ(x)+π. Displacements are δγ = ψN+wγ′, ψ even, w odd,
**both π-periodic**. Put
 p(x,u) = n(x)·γ(u)−q(x) = e₀(x,u)(cos(u−x)−cos a), ϱ = XX′+YY′ = ½(|γ|²)′, **g(u) = ϱ(u)/sin u**, 𝓈 = −SY/X′ = S·(Y/sin u)/(−X′/sin u).
g is analytic, even, g(u+π) = −g(u), and g = 0 at γ*. 𝓈 is analytic, even, π-periodic, 𝓈 = 1 at γ*.

Let 𝓑(x) = n₂(x)^{−1}∫_{K_γ∩{z·n=q}}(z·e)dz (dz: (n−1)-dimensional measure). Let dμ_x, dμ^♭_x be the invariant probabilities on {ω·ν_x = h} in S^{n+1} resp. S^{n−1}, functions of u being read as
functions of ω with ω₁ = cos u. Define
 Tφ(x) = ∫φ(u)b(x,u)dμ_x, b = (sin x/n₂(x))^{n−1}(e₀(x,u)e₀(x,−u))^λ,
 T^♭φ(x) = ∫φ(u)b^♭(x,u)dμ^♭_x, b^♭ = (sin x/n₂(x))^{n−3}(e₀(x,u)e₀(x,−u))^{λ−1}.
At γ*, b = b^♭ = 1, and by Funk–Hecke T, T^♭ have the multipliers W_l(h) on W_l(cos ·), Z_l(h) on Z_l(cos ·). b, b^♭ are analytic, near 1, even in x and in u, and invariant under (x,u) ↦ (x+π,u+π).

**Lemma 1.** Let m₁ = κ_{n−2}m₀^{(n+2)}/|S^{n−1}|, where m₀^{(d)} = |S^{d−2}|s^{d−3} is the mass of δ(ω·ν−h)dω on S^{d−1}. For real γ near γ*:
(a) 𝒜 := 𝓑/m₁ = T[g].
(b) If ∂K_γ moves with normal velocity ψ and the plane (n(x),q(x)) is fixed, then, with Ψ = 𝓈ψ,
(2.1) δ𝒜 = 𝕋ψ := T[Ψ_u/sin u] + ((2λ+1)/s²) T^♭[gΨ].
(c) The derivative of 𝒜 in the height q is 𝒜_q = (n𝒜 − 𝕋[γ·N])/q. At γ*, 𝒜_q = 0.

*Proof.* Let sin x > 0 (the rest by symmetry and continuity). (a) Write z = qn+σe+ζ with ζ orthogonal to the meridian plane. In terms of the axial coordinate X(u), σ = (qn₁−X)/n₂, and the section is
|ζ|² ≤ D₀/n₂², D₀(u) = n₂²Y²−(q−n₁X)² = −p(x,u)p(x,−u). As n₁q−X = n₂σ, differentiation gives
(2.2) D₀′ = 2n₂²ϱ + 2n₂σX′.
Hence ∫(z·e)dz = κ_{n−2}n₂^{−2λ}∫σ(D₀)₊^λdσ = −κ_{n−2}n₂^{−2λ−1}∫₀^πσX′(D₀)₊^λdu = κ_{n−2}n₂^{−2λ}∫₀^πϱ(D₀)₊^λdu, since ∫₀^π(D₀)₊^λD₀′du = 0. So 𝓑 = κ_{n−2}n₂^{−(n−1)}∫₀^πg sin u (D₀)₊^λdu. For γ* the measure
(sin x)^{−(n−1)}sin u(D₀*)₊^λdu on [0,π] is (m₀^{(n+2)}/|S^{n−1}|)dμ_x (proof of Lemma 4(a) of ryz19 in dimension n+2). Dividing, and using D₀/D₀* = e₀(x,u)e₀(x,−u) > 0, gives (a).
(b) The derivative of ∫_{K∩{z·n=q}}(z·e)dz is ∫_{∂K}ψ(z·e)δ(n·z−q)dS, which by the computation in Lemma 4(a) of ryz19 is |S^{n−3}|n₂^{−(n−3)}∫₀^πψσSY(D₀)₊^{λ−1}du. Since SYψ = −X′Ψ, (2.2) and an integration
by parts (λ > 0; (D₀)₊^λ is absolutely continuous and vanishes at the ends) give
 −∫ΨσX′(D₀)₊^{λ−1}du = (1/(2λn₂))∫Ψ_u(D₀)₊^λdu + n₂∫Ψϱ(D₀)₊^{λ−1}du.
Divide by n₂m₁. As κ_{n−2} = |S^{n−3}|/(2λ), the first term is T[Ψ_u/sin u]. For γ*, (sin x)^{−(n−3)}sin u(D₀*)₊^{λ−1}du = (m₀^{(n)}/|S^{n−3}|)dμ^♭_x, so the second is (m₀^{(n)}/m₁)T^♭[gΨ], and
 m₀^{(n)}/m₁ = s^{−2}|S^{n−2}||S^{n−1}|/(κ_{n−2}|S^n|) = s^{−2}(n−1) = (2λ+1)/s² (use |S^{m−1}| = mκ_m and κ_{n−1}κ_n/(κ_{n−2}κ_{n+1}) = (n+1)/n).
(c) 𝓑 is homogeneous: 𝓑(e^τK, n, q) = e^{nτ}𝓑(K, n, e^{−τ}q); differentiate at τ = 0. At γ*, g = 0, γ·N = 1, Ψ_u = 0. ∎

(2.1) and (c) are analytic in γ, so they define 𝕋, 𝒜_q for complex γ near γ*. For ψ = Z_l(cos u) at γ*, Ψ_u/sin u = −Z_l′(cos u), so by (1.1)
(2.3) 𝕋*Z_l(cos ·) = −((k²−λ²)/(2λ+1)) W_{l−1}(h) W_{l−1}(cos x) (l ≥ 1), 𝕋*1 = 0. **By (R1), (R2), the kernel of 𝕋* is spanned by 1 and Z_{L₀}.**

**The comparison body.** For small y = (y₀,y₁,y₂) ∈ C³ let ψ_y(ω) = y₀+y₁Z_{2i}(ω₁)+y₂Z_{2j}(ω₁), with even 2i ≠ 2j, both **> 2L₀**, chosen in Lemma 4. L_y is the body with radial function 1+ψ_y; for real
small y it is an origin-symmetric analytic convex body of revolution. Let 𝒱_y(θ) be the volume of its cap {z·ν_θ > h}.

**Lemma 2.** There is a function ℰ(y,σ), holomorphic for y near 0 in C³ and σ in the region {cos θ: |Im θ| < 3}, with 𝒱_y′(θ) = m₁ sin θ·ℰ(y,cos θ), ℰ(0,·) = 0, ℰ(y,−σ) = −ℰ(y,σ). The map
(y,n₁) ↦ ℰ(y,n₁(x)) is analytic near (0,cos x) for the norms ‖·‖_ρ, uniformly in ρ ≤ 2, and all its y-derivatives at y = 0 are polynomials in n₁. Moreover ∂_yℰ(0,cos x)y = 𝕋*ψ_y(x).
*Proof.* In polar coordinates about ν_θ, 𝒱_y(θ) = ∫_{η∈S^{n−2}}∫₀^{φ₀}n^{−1}[(1+ψ_y(ω))ⁿ−(h/cos φ)ⁿ]sin^{n−2}φ dφdη, ω₁ = cos φ cos θ−sin φ sin θ η₁, where φ₀(η₁,θ,y) near a solves (1+ψ_y(ω))cos φ₀ = h. For
|Im θ| ≤ 3.1, ω₁ stays in a bounded set, so ψ_y is small with y and the implicit function theorem gives φ₀ analytic in (θ,y). So 𝒱_y(θ) is holomorphic there; it is even, 2π-periodic, and π-periodic as L_y = −L_y. An even
2π-periodic holomorphic function on the strip is a holomorphic function of cos θ; ℰ is −m₁^{−1} times its derivative. 𝒱₀ is constant. For the composition expand ℰ(y,cos x+f) in powers of f: by Cauchy's estimates on a slightly
larger strip the coefficient of f^j has ‖·‖₂-norm ≤ Cr^{−j}. The derivative D_y^j𝒱 at 0 is the value on ψ_y,…,ψ_y of an O(n)-equivariant linear map from a finite-dimensional O(n)-module of polynomials to C(S^{n−1}); its
image is finite-dimensional and invariant, hence consists of polynomials. The last formula: at a fixed plane, both sides are the derivative of the same first moment in the direction ψ_y, starting from the ball. ∎

**The equations.** Unknown z = (γ,y). Let κ* = r+εb₀, b₀ ∈ [0,1], ε > 0, and let κ(γ) be the number defined in (3.5). [u]_l is the coefficient of Z_l(cos ·) of an even function u, [u]′_l the coefficient of
W_l(cos ·). F(z) = (V,H,k,α,v):
 V(x) = 𝒜(x)−ℰ(y,n₁(x)), H(x) = q(x)−h, k = κ(γ)−κ*, α = [γ·γ*]_{L₀}−ε,
 v = 2κ_{n−1}∫_a^{π/2}Y^{n−1}(−X′)du − vol_n(L_y ∩ {|z₁| ≤ h}).
V is even and V(x+π) = −V(x); H is even and π-periodic. The first term of v is the volume of K_γ ∩ {|z₁| ≤ q(0)}, because X(a) = q(0).

**Lemma 3.** If F(z) = 0 for a real z near z* = (γ*,0), then vol_n(K_γ∩S_h(ξ)) = vol_n(L_y∩S_h(ξ)) for all ξ.
*Proof.* θ(x) is a homeomorphism of the circle and q ≡ h. The cap volume 𝒱_K(θ) of {z·ν_θ > h} is C¹ with 𝒱_K′(θ) = ∫_{K∩{z·ν_θ=h}}(z·ν′_θ)dz. So V = 0 says 𝒱_K′ = 𝒱_y′. For origin-symmetric K the slab volume is
|K|−2𝒱_K(θ). So the difference of the two slab volumes does not depend on θ, and v = 0 says that it vanishes at θ = 0. By rotation invariance this covers all ξ. ∎

**Variation.** Lemma 5 of ryz19 holds with 𝕋 in the place of T (its proof uses only the chain rule): for δz = (ψN+wγ′, δy)
(2.4) δH = ζψ+c_V(T_a−T_{−a})w+H′(τ₊w₋−τ₋w₊)/ℓ, ζψ = (τ₊(n·N₋)ψ₋−τ₋(n·N₊)ψ₊)/ℓ, c_V = θ′τ₊τ₋/ℓ,
(2.5) δV = 𝕋ψ−∂_yℰ(y,n₁)δy+𝒜_qδH+(V′−𝒜_qH′)δθ/θ′.
At γ*: ζψ = ½cos a(ψ₊+ψ₋), c_V = −½s, 𝒜_q = 0, and
(2.6) δv = ℓ₀(ψ)−ℓ₀(ψ_{δy})+M₁δH(0), ℓ₀(f) = 2|S^{n−2}|∫_a^{π/2}f sin^{n−2}u du, ℓ₀(1) > 0, ℓ₀(Z_{L₀}) = 0
(the last by (1.1): the integral is a multiple of W_{L₀−1}(h) = 0, the boundary term at π/2 being 0 since W_{L₀−1} is odd).

## 3. Reduction of 𝕋 to order k^{−2}

**Primitive.** Let Φ be even with Φ(u+π) = −Φ(u), Φ = Σ_{l≥2 even}φ_kW_{l−1}(cos u). By (1.1) the functions Ψ with Ψ_u = Φ sin u are
(3.1) Ψ = ψ₀+JΦ, JΦ = −Σφ_k(2λ+1)(k²−λ²)^{−1}Z_l(cos u).
Define 𝕋̃Φ = TΦ+((2λ+1)/s²)T^♭[gJΦ] and t = ((2λ+1)/s²)T^♭[g]. By (2.1), 𝕋ψ = 𝕋̃Φ+ψ₀t if ψ = 𝓈^{−1}(ψ₀+JΦ). **The constant ψ₀, invisible in Φ, is an extra scalar unknown**, matched by the extra equation v. t vanishes at γ*.

**Index sets.** H_n, H_{n+2} send functions to their coefficient sequences for (Z_l), (W_{l−1}), both indexed by k = l+λ; the index sets are Λ_n = λ+{0,1,…} and Λ_{n+2} = λ+{1,2,…}. Matrices between them belong to 𝒮_ρ if, extended by
zero at k = λ, they have the form of ryz19, Section 3. (Deleting the row or column λ from a matrix of the class changes only the remainder: in the row j = λ, |j−k| = k−λ, so |α_{0,j−k}| ≤ C(1+|j−k|)²|α_{0,j−k}|k^{−2}.) Lemma 6 of ryz19
(products, conjugation by U_± and by powers of D, the matrices A_p of multiplication by cos pu) then holds for both dimensions. We need three more facts.
 (i) R := H_{n+2}H_n^{−1}. By (1.2) its column k has the entries ±(k/(2(2λ+1)))(1±(2λ+1)/k+λ(λ+1)/k²) in the rows k±1. So RD^{−1} ∈ 𝒮 has the symbol (i sin x, (2λ+1)cos x)/(2λ+1).
 (ii) D²·(H_nJH_{n+2}^{−1}) = −(2λ+1)diag(k²/(k²−λ²)) has the symbol (−(2λ+1),0).
 (iii) If A has symbol (α₀,α₁), then D^{−λ}AD^λ has symbol (α₀,α₁+iλα₀′) and DAD^{−1} has symbol (α₀,α₁−iα₀′) (Lemma 6(b) of ryz19 with exponents λ and −1). For the matrix A[g] of multiplication by g(u) in dimension n, D^{−λ}A[g]D^λ has symbol (g(x),0).

**The operator.** Put 𝕃 := c^{−1}H_{n+2}𝕋̃H_{n+2}^{−1}D^{λ′}. First term: by (3.1) of ryz19 in dimension n+2 it is Σ_±𝕃¹_±U_± with symbol
 c_±(β¹_±, ±irβ¹_±−i(λ+1)(∂_xb)_±), β¹_± = b(x,x±a), (∂_xb)_± = (∂_xb)(x,x±a).
Second term: c^{−1}((2λ+1)/s²)·R·[H_nT^♭M_gH_n^{−1}]·J·D^{λ+1}. With b^♭ = Σb^♭_{pq}cos px cos qu, the computation of (3.1) of ryz19 in dimension n gives H_nT^♭M_gH_n^{−1}D^λ = c_n𝒦, 𝒦 = Σ_±𝒦_±U_±, 𝒦_± with symbol
c^n_±(f_±, ±ir_nf_±−iλ(∂_xb^♭)_±g_±), where **f_±(x) := b^♭(x,x±a)g(x±a)**. Since D^{−λ}JD^{λ+1} = D^{−1}(D²J), the second term is, by c_n/c = s/(2λ+1),
 (1/s)·(RD^{−1})·(D𝒦D^{−1})·(D²J).
Multiplying the symbols, with c^n_± = ±ic_±:
 zeroth: ±c_±(sin x/s)f_±;
 first: ic_±{(r_n/s)sin x f_± ∓ (1/s)[sin x(λ(∂_xb^♭)_±g_±+f_±′)+(2λ+1)cos x f_±]}.
So 𝕃 = 𝕃₊U₊+𝕃₋U₋ with 𝕃_± ∈ 𝒮 of symbol
(3.2) **c_±(β_±, iβ_±(±r+μ_±))**, β_± = β¹_± ± (sin x/s)f_±,
 β_±μ_± = −(λ+1)(∂_xb)_± + ((r_n−r)/s)sin x f_± ∓ (1/s)[sin x(λ(∂_xb^♭)_±g_±+f_±′)+(2λ+1)cos x f_±].
β_± and μ_± are real for real γ, π-periodic, and equal 1 and 0 at γ*. Evenness of b, b^♭ under (x,u) ↦ (−x,−u) and of g gives f_−(x) = f₊(−x), f_−′(x) = −(f₊′)(−x), (∂_xb)_−(x) = −(∂_xb)₊(−x), and the same for b^♭, hence
(3.3) β_−(x) = β₊(−x), μ_−(x) = −μ₊(−x).

**The reduction.** Define with Lemma 3(c) of ryz19 (all functions π-periodic)
 (T_a−T_{−a})log v̂ = log β_−−log β₊, v̂ even, ⟨log v̂⟩ = 0; e₁ := β₊v̂(x+a) = β_−v̂(x−a);
(3.4) (T_a−T_{−a})q̂ = 2(κ−r)−(μ₊−μ_−), q̂ odd; ς := q̂(x+a)+r−κ+μ₊;
(3.5) **κ = κ(γ) := r+⟨μ₊⟩**.
By (3.3) the right side of the first equation is odd, that of (3.4) is even, and (3.5) is exactly the solvability condition of (3.4). Let Q, 𝔼 ∈ 𝒮 have symbols (v̂,iv̂q̂), (e₁,ie₁ς) and zero remainder, and 𝒟(κ) = diag(d*_k−2(κ−r)k^{−1}sin φ′_k).

**Proposition 1.** 𝕃Q = 𝔼𝒟(κ(γ))+𝓡, 𝓡_{jk} = ϱ_{jk}k^{−2}, with |ϱ| bounded with polynomial loss on admissible meridians; 𝓡 = 0 at γ*.
*Proof.* 𝒟(κ) = Π₊U₊+Π_−U_−, Π_± of symbol c_±(1,±iκ). So 𝓡 = Σ_±[𝕃_±(U_±QU_±^{−1})−𝔼Π_±]U_±. The zeroth symbol of the bracket is c_±(β_±v̂(x±a)−e₁) = 0. Its first symbol divided by ic_±e₁ is ±r+μ_±+q̂(x±a)−ς∓κ. For the sign + it
vanishes by the definition of ς; for the sign − it is −2r+2κ+μ_−−μ₊−(q̂(x+a)−q̂(x−a)) = 0 by (3.4). At γ* all the matrices are diagonal and the identity is exact with 𝓡 = 0: there g = 0, b = 1, v̂ = e₁ = 1, q̂ = ς = 0, κ = r, 𝕃_± = Π_±. (Here Π_± is defined as in ryz19:
the exact diagonal of c_±-phase times P′_k resp. its conjugate, plus ±i(κ−r)c_±D^{−1}.) ∎
All matrices 𝕃, Q, 𝔼, 𝓡 preserve the parity of l (T, T^♭ are invariant under (x,u) ↦ (x+π,u+π), g is antiperiodic, the symbols are π-periodic), so we restrict to **l even, l ≥ 2**: k ∈ Λ^e = λ+{2,4,…}. The resonant index is k₀ := L₀+λ.

**Admissibility and (St).** As in ryz19, Section 3. The chain of operations is: shifts x ↦ x±a (isometries); ℓ^{±1}, e, n, q, τ_±, θ′, S^{±1}, N, c_V^{±1}, q^{−1}; the quotients n₂/sin x, Y/sin u, X′/sin u, g = ϱ/sin u (Lemma 3(b) of ryz19) and
the inverses of the first three; e₀ (Lemma 3(a)); the powers b, b^♭; restriction to u = x±a; log β_±, β_±^{−1}, one derivative; log v̂, q̂, w (division by sin ma); exponentials; the matrices of the class 𝒮; H_n, H_{n+2} and inverses; J, R; 𝓈^{±1};
ℰ(y,n₁) (Lemma 2); the integral in v. Each is linear with polynomial loss, multilinear, or a fixed analytic function of a quantity φ_i that vanishes at z*. Call z = (γ,y) (ρ,δ)-admissible if the φ_i needed at step i have norm at most a fixed small
constant on the strip ρ−iδ, and |y| is at most that constant. If m is the number of steps, all objects exist on the strip ρ−mδ with norms ≤ Cδ^{−P}, and
 (St) for ρ₁ ≤ ρ−mδ, δ₁ ≤ δ, ‖η‖_{ρ₁} ≤ c₀δ₁^P, all objects for z+η differ on the strips ρ₁−iδ₁ from those for z by ≤ Cδ₁^{−P}‖η‖_{ρ₁}, and are analytic in η.
*Proof.* Induction over the chain. A linear step adds its loss; for a multilinear step telescope the difference; for f(φ_i) use ‖f(φ+Δ)−f(φ)‖ ≤ ‖Δ‖Σj|f_j|(‖φ‖+‖Δ‖)^{j−1} (Banach algebra). The numerators of all divisions vanish identically
(by parity, or by the definition of n and q), not only at solutions, and no composition with a change of variable occurs except the real shifts and the substitution of n₁ in ℰ (Lemma 2). For 𝓡 the symbols of the brackets vanish for both meridians, so the
difference is a difference of remainders. ∎ (The same proof, with the individual losses, is written for the chain of ryz19 in [ryz19-review2](../ryz19-review2/REPORT.md), A.1–A.2.) P depends only on the chain.

## 4. Linear and quadratic analysis at the ball

For y ∈ R³ let ζ_y be the direction (ψ_yN*+w_yγ*′, y) with w_y the odd solution of c_V(T_a−T_{−a})w = −ζψ_y+⟨ζψ_y⟩ at γ*. Then DH(z*)ζ_y = cos a⟨ψ_y⟩, and the V-component of DF(z*)ζ_y is 𝕋*ψ_y−∂_yℰ(0,cos x)y = 0 (Lemma 2). Here ⟨ψ_y⟩ := ⟨ψ_y(cos u)⟩.

**Lemma 4.** Let f(u) = Σ_{m≥2 even}f_m cos mu (finite), w odd, with DH(z*) = 0 for the direction fN*+wγ*′. Then
(4.1) **Dκ(γ*)[fN*+wγ*′] = −½λ(λ−1)cot a·Σ_m m f_m.**
Consequently, for n ≠ 4, even 2i, 2j > 2L₀ can be chosen so that y ↦ (⟨ψ_y⟩, Dκ(γ*)[ζ_y], y₀) is an isomorphism of R³.
*Proof.* As μ₊ = 0 and β₊ = 1 at γ*, Dκ is the mean of the first variation of β₊μ₊. By (3.2) and g = 0 at γ*, with b₁, g₁ the first variations of b, g,
 Dκ = −(λ+1)⟨(∂_xb₁)(x,x+a)⟩ − (λcot a/s)⟨sin x g₁(x+a)⟩ − (1/s)⟨sin x g₁′(x+a)+(2λ+1)cos x g₁(x+a)⟩.
*First summand.* It is the quantity of Lemma 8 of ryz19 in dimension n+2. In that proof the power (n−4)/2 of e₀(x,u)e₀(x,−u) contributes ((n−4)/2)(J₁+J₂) to ⟨∂_x log b⟩ with J₁ = 0, J₂ = ½cot aΣm f_m independent of the dimension, and the factor depending on x alone
has a logarithmic derivative of mean 0. With the exponent λ the summand is −½λ(λ+1)cot aΣm f_m.
*The others.* |γ|² = 1+2f+…, so ϱ₁ = f′, and for f = cos mu, m even, g₁ = −m sin(mu)/sin u = −mΣ_{j=0}^{m−1}e^{i(m−1−2j)u}. The frequencies ±1 occur with coefficient −m, so ⟨e^{±ix}g₁(x+a)⟩ = −me^{∓ia}, ⟨cos x g₁(x+a)⟩ = −m cos a,
⟨sin x g₁(x+a)⟩ = m s. An integration by parts turns the last bracket into 2λ⟨cos x g₁(x+a)⟩. Total: −λm cot a+2λm cot a = λm cot a. Adding, −½λ(λ+1)+λ = −½λ(λ−1).
*Choice of 2i, 2j.* As in Lemma 8 of ryz19 (valid for all λ > 0): with μ_j = ⟨Z_{2j}(cos u)⟩ > 0 and Σ_j = Σm f_m for Z_{2j}(cos u), Σ_j/μ_j → ∞. Take 2i, 2j > 2L₀ with different quotients. If y₀ = 0 and ⟨ψ_y⟩ = 0, then ψ_y is a multiple of
Z_{2i}/μ_i−Z_{2j}/μ_j, on which (4.1) is not 0 unless the multiple is 0, because λ(λ−1) ≠ 0 for n ≥ 3, n ≠ 4. ∎

**Lemma 5 (second variation).** Let 𝒲(R)(ν) be the volume of the cap {z·ν > h} of the star body with radial function R. Let f₁ = Z_{L₀}(ω₁)+ψ_{y′}(ω₁), z₁ = (f₁N*+w₁γ*′, y′) with DH(z*)z₁ = 0, and z(τ,σ) = z*+τz₁+σζ_y. Then at τ = σ = 0
(4.2) [∂_τ∂_σV]′_p = c₁c₂y₀ + c₃⟨ψ_y⟩, [∂_τ²V]′_p = c₁(2c₂y′₀+c₄), c₁ ≠ 0, **c₂ = −|S^{n−2}|s^{n−1}(n−1)^{−1}h W_p′(h) ≠ 0**, c₄ = [D²𝒲(1)[Z_{L₀},Z_{L₀}]]_{L₀}.
*Proof.* Let G(θ,q;τ,σ) be, for the *fixed* plane (θ,q), the normalised first moment 𝓑/m₁ of K_{γ(τ,σ)} minus ℰ(τy′+σy,cos θ). So V(x) = G(θ(x),q(x);τ,σ). G(θ,q;0,0) = 0 for all θ, q. By (2.3) and Lemma 2, G_τ(θ,h) = 𝕋*Z_{L₀} = 0 and G_σ(θ,h) = 0 for all θ.
At 0 we have q_τ = 0, q_σ = cos a⟨ψ_y⟩. Hence ∂_τ∂_σV = G_{τσ}(x,h)+cos a⟨ψ_y⟩G_{τq}(x,h) and ∂_τ²V = G_{ττ}(x,h). Now m₁ sin θ G(θ,h;τ,σ) is the θ-derivative of 𝒲(R_{τ,σ})−𝒲(1+ψ_{τy′+σy}) at ν_θ, where R_{τ,σ} = 1+τf₁+σψ_y+(quadratic terms) is the
radial function of K_{γ(τ,σ)}. Taking d/dθ and dividing by m₁ sin θ maps Z_{L₀}(cos θ) to c₁W_p(cos θ), c₁ ≠ 0, and no other Z_l to a multiple of W_p. The quadratic terms of R enter through D𝒲(1), whose multiplier on Z_l, l ≥ 1, is by (1.1)
|S^{n−2}|s^{n−1}(n−1)^{−1}W_{l−1}(h): it is 0 on degree L₀. There remain D²𝒲(1)[f₁,ψ_y]−D²𝒲(1)[ψ_{y′},ψ_y] = D²𝒲(1)[Z_{L₀},ψ_y], resp. D²𝒲(1)[f₁,f₁]−D²𝒲(1)[ψ_{y′},ψ_{y′}] = D²𝒲(1)[Z_{L₀},Z_{L₀}]+2D²𝒲(1)[Z_{L₀},ψ_{y′}].
*Modes 2i, 2j:* [D²𝒲(1)[Z_{L₀},Z_{2i}]]_{L₀} = 0 by the weight argument in Lemma 7 of ryz19 (an O(n)-invariant trilinear form on ℋ_{L₀}×ℋ_{2i}×ℋ_{L₀} vanishes for 2i > 2L₀). *Constant mode:* the derivative of 𝒲 at the ball of radius ϱ₀ has on degree L₀ the multiplier
|S^{n−2}|(n−1)^{−1}ϱ₀^{n−1}(1−h²/ϱ₀²)^{(n−1)/2}W_p(h/ϱ₀); since W_p(h) = 0, its derivative at ϱ₀ = 1 is c₂. Zeros of orthogonal polynomials are simple, so c₂ ≠ 0. ∎

**Lemma 6 (approximate solutions).** For every M there are z₁,…,z_M with trigonometric polynomial entries (and y-components in R³), polynomial in b₀, such that z^{(M)} = z*+Σε^iz_i satisfies ‖F(z^{(M)})‖₂ ≤ C_Mε^{M+1} for b₀ ∈ [0,1] and small ε, and z₁ = (f₁N*+w₁γ*′, y′) with f₁ = Z_{L₀}+ψ_{y′}.
*Proof.* The Taylor coefficients of F at z* on trigonometric polynomials are trigonometric polynomials (the divisions are exact; Lemma 2 for ℰ). DF(z*)(ψ,w,δy) has the components 𝕋*(ψ−ψ_{δy}); ½cos a(ψ₊+ψ₋)+c_V(T_a−T_{−a})w; Dκ; [ψ]_{L₀}; ℓ₀(ψ−ψ_{δy})+M₁δH(0).
By (2.3), DF(z*)ζ = G is solvable iff [G_V]′_p = 0: the coefficients of ψ−ψ_{δy} of even degrees l ≠ 0, L₀ are then determined; [ψ]_{L₀} is given by the α-row (note [ψ_{δy}]_{L₀} = 0); the constant term of ψ−ψ_{δy} is given by the v-row, as ℓ₀(1) > 0; w exists iff ⟨ψ⟩ has a
prescribed value; and δy ∈ R³ is free subject to the two affine conditions "⟨ψ⟩ prescribed" and "Dκ prescribed". The general solution is ζ⁰+ζ_{δy} with ζ⁰ independent of δy.
Inductively let F(z^{(j)}) = O(ε^{j+1}) and [F_V(z^{(j)})]′_p = O(ε^{j+2}); this holds for j = 0, where F(z*) = (0,0,−εb₀,−ε,0). Choose ζ to cancel the order ε^{j+1}. The order ε^{j+2} of [V]′_p at z^{(j)}+ε^{j+1}ζ is, for j ≥ 1, known+[D²V(z*)[z₁,ζ_{δy}]]′_p = known+c₁c₂δy₀+c₃⟨ψ_{δy}⟩; for j = 0 it is
½[∂_τ²V]′_p = c₁(c₂y′₀+½c₄). So δy has to satisfy three affine conditions, on ⟨ψ_{δy}⟩, Dκ[ζ_{δy}] and δy₀, which are solvable by Lemma 4 and c₂ ≠ 0. For j = 0 they are ⟨Z_{L₀}+ψ_{y′}⟩ = 0, Dκ[z₁] = b₀, y′₀ = −c₄/(2c₂). ∎
(Unlike in ryz19, L₀ is even, so ⟨Z_{L₀}(cos u)⟩ ≠ 0, Dκ[Z_{L₀}] ≠ 0 and c₄ need not vanish. This only changes the right sides of the three conditions.)

**Constants and b₀.** By Proposition 1 and (St) on the strip 2 with fixed δ there is C₀, depending only on sup_{b₀}‖z₁‖₂ and not on M, such that for ε < ε(M) the remainders ϱ of 𝓡 and of 𝔼^{−1}𝓡 at z^{(M)} satisfy |ϱ|₁ ≤ C₀ε. Put M₀ = 8C₀.

**Lemma 7.** For small ε there is b₀ ∈ [0,1] such that d_k := d*_k−2εb₀k^{−1}sin φ′_k satisfies |d_k| ≥ 2M₀εk^{−2} for all k ∈ Λ^e, k ≠ k₀.
*Proof.* This is Lemma 10 of ryz19 in dimension n+2; it uses only Lemma 1 there, the asymptotics (1.3), and d*_k ≠ 0 for k ≠ k₀, which is (R2). ∎
Fix this b₀ = b₀(ε). The d_k are the entries of 𝒟(κ*); d_{k₀} = O(ε), and d_k → d*_k ≠ 0 for each fixed k ≠ k₀.

## 5. The approximate inverse

**Proposition 2.** There are P and, for each M, ε_M > 0 such that for ε < ε_M: if z is real, (ρ,δ)-admissible with ½ ≤ ρ−mδ, ρ ≤ 1, 0 < δ ≤ δ_*, if 𝔼^{−1}𝓡 has remainder norm ≤ 2C₀ε on the strip ρ−mδ, and if ‖z−z^{(M)}‖_{1/2} ≤ ε², then there is a real linear operator η(z) with
 ‖η(z)g‖_{ρ−2mδ} ≤ Kε^{−P}δ^{−P}‖g‖_{ρ−mδ}, ‖F′(z)η(z)g−g‖_{ρ−2mδ} ≤ Kε^{−P}δ^{−P}‖F(z)‖_{ρ−mδ}‖g‖_{ρ−mδ}.
(K may depend on M but not on ε, δ, z; P does not depend on M; m is enlarged for finitely many further losses.)

*Proof.* Let g = (g_V,g_H,g_k,g_α,g_v) (g_V antiperiodic, g_H periodic under x ↦ x+π, both even). Unknowns: a sequence χ on Λ^e, ψ₀ ∈ R, δy ∈ R³, w. Put H_{n+2}Φ = D^{λ′}Qχ and ψ = 𝓈^{−1}(ψ₀+JΦ). The equations are
 (i) c𝔼(𝒟(κ*)+𝓡̃)χ = H_{n+2}[g_V−𝒜_qg_H−ψ₀t+∂_yℰ(y,n₁)δy], 𝓡̃ = 𝔼^{−1}𝓡;
 (ii) ζψ+c_V(T_a−T_{−a})w = g_H; (iii) Dκ(γ)[ψN+wγ′] = g_k; (iv) [δγ·γ*]_{L₀} = g_α; (v) Dv(z)[δz] = g_v.
*Error.* By Proposition 1, H_{n+2}(𝕋ψ−ψ₀t) = c𝕃Qχ = c𝔼(𝒟(κ*)+𝓡̃)χ+c(κ(γ)−κ*)𝔼diag(−2k^{−1}sin φ′_k)χ, and κ(γ)−κ* is a component of F(z). With (2.4), (2.5), the errors in the V- and H-components are sums of terms containing k = κ(γ)−κ*, H′ or V′ as a factor; the other components are exact.
This gives the second estimate once δz is bounded.

*Solution.* Write χ = χ₀e_{k₀}+χ_⊥. The rows k ≠ k₀ of c^{−1}𝔼^{−1}(i) read (𝒟_⊥+𝓡̃_⊥)χ_⊥ = (right side)_⊥−𝓡̃_{⊥0}χ₀. By Lemma 7 |𝓡̃_⊥𝒟_⊥^{−1}| ≤ 2C₀ε/(2M₀ε) = 1/8, so they are solved by a Neumann series without loss of strip, and 𝒟_⊥^{−1} costs Cε^{−1}δ^{−2}. There remain **five scalar
unknowns Y = (χ₀,ψ₀,δy) and five scalar equations**: row k₀ of c^{−1}𝔼^{−1}(i); the solvability condition ⟨c_V^{−1}(g_H−ζψ)⟩ = 0 of (ii); (iii); (iv); (v). (As in ryz19, w is the odd solution of (ii) after removal of the mean.) Let 𝓜 be the 5×5 matrix.

*Claim: ‖𝓜^{−1}‖ ≤ C/ε for small ε.* Let g = 0, |Y| ≤ 1; all is computed on a fixed small strip, so fixed losses are constants. Put χ̂ = −(2λ+1)k₀^{λ′}(k₀²−λ²)^{−1}χ₀.
*First*, uniformly in Y and z, in norm on a fixed strip, as ε → 0
(5.1) ψ → ψ⁰ := χ̂Z_{L₀}(cos u)+(ψ₀−δy₀)+ψ_{δy}.
Indeed the right side of the ⊥-system is c^{−1}H_{n+2}[∂_yℰ(0,cos x)δy]+O(ε) (t and 𝓡̃ are O(ε)). By Lemma 2 and (2.3) the main part is supported on the degrees 2i, 2j, and as cd*_kk^{−λ′} = W_{l−1}(h) ≠ 0 there, its solution for d_k → d*_k gives in Φ the components of Ψ_u/sin u for Ψ = ψ_{δy}. The rest solves
(𝒟_⊥+𝓡̃_⊥)χ¹ = εw¹, ‖w¹‖ ≤ C, so ‖χ¹‖_{ρ−δ} ≤ C sup_ke^{−δk}ε/|d_k| → 0, because ε/|d_k| ≤ k²/(2M₀) and ε/|d_k| → 0 for each fixed k ≠ k₀. The constant term of Ψ is ψ₀, that of ψ_{δy} is δy₀; and Q → 1, 𝓈 → 1.
*Second*, let ϖ be the residual of row k₀. The other rows hold exactly, so the residual of (i) is cϖ𝔼e_{k₀}, and cϖ𝔼_{k₀k₀} = [𝕋ψ−∂_yℰ(y,n₁)δy]′_p+O(ε²), since κ(γ)−κ* = O(ε²) (hypothesis and Lemma 6); 𝔼_{k₀k₀} = 1+O(ε). Write z = z*+εz₁+O(ε²). Let 𝕋 act on Ψ (with ψ = 𝓈^{−1}Ψ); as operators with fixed loss
𝕋 = 𝕋*+ε𝕋₁+O(ε²), and [𝕋*Ψ]′_p = 0 for *every* Ψ by (2.3); likewise [∂_yℰ(0,cos x)δy]′_p = 0. So cϖ/ε → [𝕋₁ψ⁰−(∂_yℰ(y,n₁)δy)₁]′_p, (·)₁ denoting the derivative along z₁. This is linear in (χ̂,ψ₀−δy₀,δy). For χ̂ = 0, ψ₀ = δy₀ it is the τ-derivative at 0 of
[G_σ(θ(x),q(x);τ,0)]′_p in the notation of Lemma 5 with y replaced by δy, up to the effect of the difference (of order τ) between the displacement of normal component Ψ/𝓈 and the normal component of the fixed vector ζ_{δy}; on that difference 𝕋* has zero W_p-coefficient. (Tangential displacements do not move the body, so they do not
enter G_σ.) As G_{σθ}(θ,h) = 0 and q_τ = 0, this derivative is [G_{τσ}(x,h)]′_p = c₁c₂δy₀.
*Third*, the limits of the other rows: the mean row is a non-zero multiple of ⟨ψ⁰⟩; (iii) is Dκ(γ*) of the limit direction; (iv) is χ̂, because N*·γ* = 1, γ*′·γ* = 0, [ψ_{δy}]_{L₀} = 0; (v) is ℓ₀(ψ⁰−ψ_{δy}) = ℓ₀(1)(ψ₀−δy₀) by (2.6), plus a multiple of the mean row.
So, after division of the row k₀ by ε, 𝓜 tends to a matrix which in the variables (χ̂, ψ₀−δy₀, δy) reads

| row | χ̂ | ψ₀−δy₀ | δy |
|---|---|---|---|
| (iv) | 1 | 0 | 0 |
| (v) | 0 | ℓ₀(1) | 0 |
| k₀, divided by ε | * | * | c₁c₂δy₀ |
| mean | * | * | ⟨ψ_{δy}⟩ |
| (iii) | * | * | Dκ(γ*)[ζ_{δy}] |

up to non-zero factors and multiples of the mean row added to the rows (iii), (v). The entries * are bounded uniformly in b₀. The last block is invertible by Lemma 4 and c₂ ≠ 0. So the limit matrix has an inverse bounded uniformly in b₀, and the convergence is uniform. This proves the claim.
Thus all unknowns are bounded by Kε^{−P}δ^{−P}‖g‖. For real g replace η(z)g by its real part. ψ is even and π-periodic (l even), and w is odd and π-periodic. ∎

## 6. Newton iteration and conclusion

The iteration of ryz19, Section 7, applies without change: it uses only Proposition 2, (St), the size of F(z^{(M)}) and Cauchy's estimate. (With δ_j = δ_*(j+1)^{−2}, R₀ = 1, R_{j+1} = R_j−4mδ_j, z₀ := z^{(M)}, z_{j+1} = z_j−η(z_j)F(z_j), ε_j = ‖F(z_j)‖_{R_j−mδ_j} one gets
ε_{j+1} ≤ Kε^{−P}2^{Pj}ε_j². Since P does not depend on M, we may fix M ≥ 3P+10. For small ε the ε_j then decrease doubly exponentially, Σ‖z_{j+1}−z_j‖ ≤ ε³, and the admissibility constants and the bound 2C₀ε persist.) All iterates stay in the class of symmetric meridians. The limit
z_∞ = (γ,y) is real and analytic on the strip ½, F(z_∞) = 0, and ‖z_∞−z*−εz₁‖_{1/2} ≤ C_Mε².

By Lemma 3, K = K_γ and L = L_y satisfy vol_n(K∩S_h(ξ)) = vol_n(L∩S_h(ξ)) for all ξ. Both are origin-symmetric, C²-close to the unit ball, hence convex of positive curvature, with analytic boundary, and contain hBⁿ in their interiors since h < 1. Tangential displacements change the radial
function only at second order, so
 R_K = 1+ε(Z_{L₀}(ξ₁)+ψ_{y′}(ξ₁))+O(ε²), R_L = 1+εψ_{y′}(ξ₁)+O(ε²),
and R_K−R_L = εZ_{L₀}(ξ₁)+O(ε²) ≠ 0: **K ≠ L**. For given t > 0 scale both bodies by t/h. ∎

**Remark (cut-off volumes).** Replace v by the difference of the *cap* volumes in the axis direction. In (2.6), ℓ₀(f) becomes |S^{n−2}|∫₀^af sin^{n−2}u du, which is again positive on 1 and zero on Z_{L₀}. The same proof then gives, for n ≥ 3, n ≠ 4, different origin-symmetric analytic convex bodies
K′, L′ with tBⁿ in their interiors and vol_n(K′∩{⟨x,ξ⟩ > t}) = vol_n(L′∩{⟨x,ξ⟩ > t}) for all ξ. (Not claimed to be the same pair as in the Theorem.)

## 7. Not claimed

* n = 2: the method fails (dimension n+2 = 4 has no isolated resonance). n = 4: resonances exist (dimension 6), but λ = 1 makes (4.1) vanish, so κ cannot be frozen in this way. Nothing suggests here that the answer is positive in these dimensions.
* Nothing for i < n (e.g. surface area or mean width of slabs); for n = 2, i = 1 see [ryz9](../ryz9/PROOF.md).
* Nothing about one body: no non-spherical body with *constant* slab volume is claimed.
* The ratio of t to the size of the bodies is close to a zero of W_p. No explicit ε, no explicit pair.
* The quoted parts of ryz19 and ryz19-dims are not reproved. Neither those texts nor this one has been read by a human expert, and this one has had no independent check at all.

**Steps a referee should press first:** the symbol computation (3.2) and the constants (1.3); formula (4.1); the "Second" part of the Claim in Proposition 2; the 5×5 count (ψ₀ against v).

## 8. Numerical checks (floating point, illustrations)

| script | what it tests | result |
|---|---|---|
| `check_reduction.py` | n = 3, 5, 6 at a generic (not origin-symmetric) meridian near the circle: Lemma 1(a) against direct integration; Proposition 1 (k²·remainder with the κ of (3.5), and a control with κ replaced by r); formula (4.1) | (a) to 10^{−12}; k²·remainder stays below 5 for the k tested, up to 160; the control becomes clearly larger at large k for n = 5, 6, though irregularly (n = 3: κ−r is small and the control is weak); (4.1) to about 6 digits |
| `check_critical.py` | n = 3, p = 3: multipliers (zero only in degree 4 among 2,…,10), c₂, vanishing for modes 10, 12 > 2L₀ (not for 6, 8), predicted y′₀ = −0.0809 | agrees |
| `check_slab3.py` | n = 3, h² = 3/7: truncated Newton for slab(K) = slab(ball of radius 1+y₀), K = 1+εP₄+… | the defect on a fine grid falls with the truncation 8, 16, 24: 1.7·10^{−5}, 3·10^{−7}, 5·10^{−9} (ε = 0.02); 2·10^{−6}, 10^{−8}, 4·10^{−11} (ε = 0.01). y₀/ε = −0.058, −0.069, consistent with −0.081 as ε → 0 |

In the last experiment neither the rotation number nor κ is prescribed and L is a ball, so it is not the system of the proof; it shows only that truncated solutions exist, and it is no evidence about convergence to an exact one. The variation formula (2.1) is not tested separately: Proposition 1 is tested with both terms of (2.1) computed by
quadrature. Lemma 6 for M > 1, Proposition 2 and the iteration were not tested numerically.

## 9. Literature and credits

* Question: D. Ryabogin, V. Yaskin, A. Zvavitch; also Ryabogin–Yaskin, arXiv:1201.0544. Polytopes: V. Yaskin, M. Yaskina, *Thick sections of convex bodies*, Adv. Appl. Math. 71 (2015) 174–189 (not accessible to us; known only through the description in arXiv:2603.00002). Planar polygons with hedgehogs: arXiv:2603.00002, which states
 the case i = n for general bodies as a conjecture.
* Method: ryz19 and the sources credited there (T. de Groot and L. Price; related: J. Haddad, arXiv:2612.32525, on the Barker–Larman problem in dimension 4). Different here: the comparison body with free parameters, the first-moment operator and the passage to dimension n+2 (Lemma 1, (3.2)), formula (4.1), Lemma 5, the 5×5 system.
* Contrast: M. Ghomi, R. Howard, M. Lai ([arXiv:2610.06261](https://arxiv.org/abs/2610.06261), abstract read) prove that a convex surface is a sphere if the *surface area* cut off by slabs of one fixed width depends only on the direction of the slab. That is a one-body statement about area, not volume.
* Search on 25 December 2026: four web searches (two aimed at 2026 preprints), arXiv listings in math.MG (slabs; Barker; non-central sections), the nine works that OpenAlex lists as citing Yaskin–Yaskina (titles; abstracts of a few), one Crossref query, one Zenodo query. No answer to Question 9 with i = n was found in either direction.
 zbMATH gave no usable result, and hexagonmath.org was not searched directly.

## Remarks added after the review

An independent AI referee (one reader) found **no error** ([report](../ryz9-volume-review/REPORT.md)): the theorem
(n ≥ 3, n ≠ 4, every t > 0) is correct as far as it could determine. It is conditional on the quoted parts of
ryz19 and on Theorem A of ryz19-dims, both checked by AI only. Not human peer review. The edits below have not
been carried out in the text above.

1. **Symbol (3.2):** correct, rederived by hand; its two-term prediction matches direct quadrature with error
   O(k⁻²) for n = 3, 5, 6. Formula (2.1), not tested separately by the author, matches finite differences.
   **(4.1):** correct; it takes J₁ and J₂ from ryz19, which the referee did not rederive. **Proposition 2 and its
   Claim:** correct, including the 5×5 count.
2. **Nonlinear step: not a gap.** The variation, reduction, finite system and approximate solutions are proved for
   the new functional; the Newton iteration is quoted, but it uses nothing specific to the functional. The
   stability statement (St) is only a short proof, and an expert should read it most carefully.
3. **All dimensions.** Theorem A of ryz19-dims applies verbatim in dimension n+2 and covers n = 4 too; n = 4 is
   excluded only because λ(λ−1) = 0 in (4.1), not by arithmetic. An exact check for n = 3–30, l ≤ 80 found no
   accidental common zeros.
4. **The bodies** are convex, origin-symmetric and not rotations of each other; the last point is a one-line
   addition to the text.
5. **Numerics by the referee** (floating point): the slab multipliers agree with a formula that uses no meridians;
   for n = 3 with a non-spherical comparison body the truncated solution leaves a defect O(ε³) and y₀/ε tends to
   about −0.081, as predicted; n = 6 behaves the same way; n = 5 with the degree-3 zero is irregular at ε ≥ 0.01,
   probably a small divisor in degree 14 (the proof uses p = 7 there). None of this tests convergence of the full
   iteration.
6. **Prior art.** The survey's Question 9 explicitly includes i = n. arXiv:2603.00002 (2026) states this case as an
   open conjecture and says Yaskin–Yaskina proved it for polytopes, which does not conflict with the claim.
   **Neither the author nor the referee could read Yaskin–Yaskina 2015** (doi:10.1016/j.aam.2015.09.010); someone
   should before any announcement. No earlier answer was found, but the search was short. arXiv:2611.35364 is an
   arithmetic paper (used through ryz19-dims), not the source of the ryz19 scheme.
7. **Not checked:** the internal proofs of ryz19 and ryz19-dims, Baker–Wüstholz, explicit constants or an
   admissible ε, the full system with rotation number and κ prescribed.
