# Two different origin-symmetric convex bodies in R³ with equal perimeters of all central sections

**AI-generated research draft, 22 December 2026. Not peer reviewed.**

**Source question.** R. J. Gardner, *Geometric Tomography*, Problem 7.6, p. 289 (2nd ed. 2006; Problem 7.5, p. 258 in the
1995 edition), as quoted in V. Yaskin, [On perimeters of sections of convex polytopes](https://www.math.ualberta.ca/~vladyaskin/papers/Perimeters.pdf),
Introduction: *Let P and Q be origin-symmetric convex bodies in R³ such that L(P∩H)=L(Q∩H) for every plane H through the
origin, where L is the length of the corresponding boundary curve. Is it true that P=Q?* Gardner's
[update, version 3, p. 12](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12) lists the problem, "in all its versions", as still open.

**Verdict: DISPROVED (the answer is no).**

> **Theorem 1.** There are two different origin-symmetric convex bodies K₊ ≠ K₋ in R³, with C⁸ boundaries of everywhere positive
> curvature, such that L(K₊∩H)=L(K₋∩H) for every plane H through the origin.
>
> **Theorem 2.** The pair can be chosen so that K₊ and K₋ are not congruent.

The proof is an existence proof (bifurcation from a long body of revolution); it uses no computer calculation. The scripts in this folder
are floating-point sanity checks only.

**Not claimed.** No explicit pair is written down. Nothing is claimed about sections of dimension ≥ 3 or about ambient dimension ≥ 4,
about pairs one of which is a ball, or about bodies of revolution (where uniqueness is known: Howard–Nazarov–Ryabogin–Zvavitch,
unpublished) or polytopes (Yaskin). The result is consistent with those theorems and with local uniqueness near the ball and near a
generic body: the pairs found here lie close to certain special, very elongated bodies.

**Idea.** For a body of revolution K, the derivative of the perimeter map is a weighted Funk transform. It splits into azimuthal modes
cos mφ. In mode m=4 its invertibility is decided by a 2×2 determinant (Section 6). For bodies stretched by a large factor a along the
axis, the sign of that determinant is the sign of an elementary number 12θ−6 depending on the shape near the equator (Section 7). It changes sign
along a path of convex bodies of revolution. A change of sign forces F(ρ+f)=F(ρ−f) to have solutions f≠0 (Section 4).

Notation: C denotes constants that may change from line to line; Section 7 states what they may depend on.

---

## 1. Set-up

Let a>1, A=diag(1,1,a), c=a²−1. For ν∈S² let S(ν)=S²∩ν^⊥, with arc length dθ; for w∈S(ν) let τ=ν×w be the unit tangent at w. For a
function ρ on S² and w∈S(ν) let ∂ρ(w) be the derivative along S(ν) in direction τ. For positive ρ let K[ρ]={rw: 0≤r≤ρ(w)}. Put

 F(ρ)(ν) = ∫_{S(ν)} |A(∂ρ·w+ρ·ν×w)| dθ(w),  (1.1)

the length of A(∂K[ρ]∩ν^⊥)=∂(A K[ρ])∩A(ν^⊥). Since ν^⊥↦A(ν^⊥) is a bijection of the planes through 0, the bodies A K[ρ₁], A K[ρ₂] have equal
perimeters of all central sections iff F(ρ₁)=F(ρ₂). All functions on S² below are even. F(ρ) is then even.

**Linearisation.** Let ρ=1/q be smooth, with K[ρ] of positive curvature. Fix ν, write ′ for d/dθ on S(ν). The curve is x=Aw/q. Under the
variation ρ→ρ(1+ηg) the velocity is g·x, so dL/dη=∫κ g⟨x,n⟩ds (n the outer normal in the plane A ν^⊥, κ the curvature). With y=w/q, |y∧y′|=q^{-2}, |y′∧y″|=(q+q″)q^{-3},
and A multiplies areas in ν^⊥ by J(ν)=|(cof A)ν|. As κ=|x′∧x″|/|x′|³ and ⟨x,n⟩ds=|x∧x′|dθ,

 DF(ρ)[ρg](ν)=∫_{S(ν)}B(ν,w)g(w)dθ,  B=J(ν)² q(q+q″)/|A(q w′−q′w)|³ > 0.  (1.2)

**Bodies of revolution.** Let q depend only on the latitude ω of w. Write p=dq/dω, μ=q+d²q/dω², λ=q−p tan ω, s=ν₃, t=w₃=sin ω,
e=w′₃². Since (ν₃,w₃,w′₃) is a unit vector, e=1−s²−t². Let x=e/(1−t²): this is the squared component of w′ along the meridian. Then
q′²=p²x, q+q″=μx+λ(1−x), |qw′−q′w|²=q²+p²x and (qw₃′−q′w₃)²=x(q cos ω−p sin ω)²=x(1−t²)λ². Hence B=J²·q(μx+λ(1−x))/(q²+p²x+cx(1−t²)λ²)^{3/2}.
The surface has positive curvature iff μ>0 and λ>0.

**The family.** Fix an even χ∈C_c^∞(−1,1), 0≤χ≤1, χ=1 on [−1/2,1/2], and a small δ₀∈(0,π/8). For θ∈[0,1] let

 q_θ(ω)=1−θ ω⁴χ(ω/δ₀),  ρ_θ=1/q_θ.  (1.3)

As ω⁴χ(ω/δ₀) and its first two derivatives are O(δ₀²), for δ₀ small we have q,μ,λ∈[1/2,2] for all θ; so ρ_θ is smooth, K[ρ_θ] is a convex
body of revolution with positive curvature, equal to the unit ball for θ=0, and q_θ=1 for |ω|≥δ₀. The bodies A K[ρ_θ] are convex too.

## 2. Mapping properties

H^σ denotes Sobolev spaces of even functions on S². Let R be the Funk transform (B≡1). Its multipliers on even degrees ℓ are 2πP_ℓ(0), |P_ℓ(0)|≍(1+ℓ)^{-1/2}, so
R:H^σ→H^{σ+1/2} is an isomorphism for every σ. For a function b(ν,w) let T_b g(ν)=∫_{S(ν)}b(ν,w)g(w)dθ.

**Lemma 2.1.** If b is continuous on S²×S², six times differentiable in ν with these derivatives continuous, and ‖b‖_*=max_{j≤6}sup|∇_ν^j b|, then ‖T_b g‖_{H^{1/2}}≤C‖b‖_*‖g‖_{L²}.

*Proof.* Expand b=Σ b_{ℓi}(w)Y_{ℓi}(ν) in spherical harmonics in ν; |b_{ℓi}(w)|≤C(1+ℓ)^{-6}‖b‖_*. Multiplication by Y_{ℓi} has norm ≤C(1+ℓ)^{3/2} on L² and
H¹, hence on H^{1/2}. The Funk transform is bounded L²→H^{1/2} (it kills odd functions). So T_b g=Σ Y_{ℓi}R(b_{ℓi}g) has norm at most CΣ_ℓ(2ℓ+1)(1+ℓ)^{3/2-6}‖b‖_*‖g‖. ∎

**Lemma 2.2.** Let b>0 be smooth on the incidence set {ν⊥w}, with b(−ν,w)=b(ν,w)=b(ν,−w). Then T_b:H^σ→H^{σ+1/2} is Fredholm of index 0 for all σ, and
T_b g∈H^{σ+1/2}, g∈H^{σ'} for some σ', imply g∈H^σ. The transpose T_b^t g(w)=∫_{S(w)}b(ν,w)g(ν)dθ has the same properties.

*Proof.* This is standard (Guillemin; E. T. Quinto, Trans. AMS 257 (1980)): T_b is an elliptic Fourier integral operator with the canonical relation of R, and R^{-1}T_b is
a pseudodifferential operator of order 0 with principal symbol at (w,ξ) equal to b(ξ/|ξ|,w)>0. The path (1−σ)+σb joins it to the identity through elliptic operators, so the index is 0. ∎

**Proposition 2.3.** Let X=H^{10}, Y=H^{10+1/2}, U={ρ∈X:ρ>0}. Then F:U→Y is C¹, and DF is given by differentiation under the integral.

*Proof.* Let L_iρ(w)=d/dt ρ(exp(t e_i×)w)|₀, so that ∂ρ(w)=Σν_iL_iρ(w) on S(ν). Let 𝒢(ν,w,r,P)=|A((ν·P)w+r ν×w)|·χ₁(ν·w), with χ₁ a
cutoff equal to 1 near 0 and supported in |ν·w|<1/2. As |(ν·P)w+rν×w|²=(ν·P)²+r²(1−(ν·w)²), 𝒢 is smooth for r>0, and
F(ρ)(ν)=∫_{S(ν)}𝒢(ν,w,ρ,Lρ)dθ. By rotation invariance, L_i^ν∫_{S(ν)}h(ν,w)dθ=∫_{S(ν)}(L_i^ν+L_i^w)h dθ, and (L_i^ν+L_i^w) applied to
(ν,w)↦(ν·L)ρ(w) gives (ν·L)(L_iρ)(w)=∂(L_iρ)(w). Let first ρ be smooth and apply a word L^α, |α|=10. We obtain a finite sum of integrals over S(ν) of
(smooth function of ν,w,ρ,Lρ)·∏_k D_k, where D_k=L^{α_k}ρ or D_k=∂L^{α_k}ρ, |α_k|≥1, Σ|α_k|≤10. The terms with |α₁|=10 are
∫(𝒢_ρ L^αρ+𝒢_p ∂L^αρ)dθ=∫(𝒢_ρ−∂(𝒢_p))L^αρ dθ (𝒢_p is the derivative in the slot ∂ρ; integrate by parts on the circle). Here the weight involves at most two derivatives of ρ,
which are continuous, and L^αρ∈L². In all other terms every factor has order ≤10, so is in L², and all but one factor have |α_k|≤5, so order ≤6 and lie in H⁴⊂C⁰.
Since the dependence on ν is through smooth functions of ν and finitely many continuous functions of w, Lemma 2.1 bounds each term in H^{1/2}, and each term depends continuously on ρ∈U. By density
of smooth functions, F maps U continuously to Y. The operator f↦∫(𝒢_ρ f+𝒢_p∂f)dθ is treated in the same way (the total number of
derivatives falling on ρ's and f is ≤10; if all ten fall on one factor, integrate by parts); it is bounded X→Y, continuous in ρ in operator norm. Integrating it along segments shows
that it is the derivative of F. ∎

## 3. Symmetry classes

Let φ be the azimuth. For m∈{0,4,8,…} let 𝓜_m be the space of functions g(t)cos mφ, g even. For n∈4ℕ={4,8,12,…} let X_n⊂X be the closed subspace of even functions invariant under the rotation by 2π/n about the
axis and under φ→−φ; X_n is the closure of ⊕_{j≥0}(X∩𝓜_{jn}). Define Y_n⊂Y likewise. F maps U∩X_n into Y_n. For ρ rotation invariant
(with the reflection symmetries of (1.1)), DF(ρ) maps 𝓜_m to 𝓜_m. Write L_θ=DF(ρ_θ); by (1.2) L_θ[ρ_θg]=T_{B_θ}g.

By Lemma 2.2, L_θ:X→Y is Fredholm of index 0, and so is each block L_θ^{(m)}: L_θ is diagonal, so all but finitely many blocks are invertible, and the index of each block
is constant along the homotopy of weights to B≡1, where all blocks are invertible. If θ₀ is fixed, the restriction of L_{θ₀} to the closed sum of its invertible blocks is an
isomorphism, and this persists for θ near θ₀. By compactness of [0,1] there is M=M(a) such that **all L_θ^{(m)}, m>M, θ∈[0,1], are invertible.**

## 4. Parity and bifurcation

For a continuous path Λ_θ, θ∈[α,β], of Fredholm operators of index 0 between Banach spaces, invertible at the ends, choose a finite-dimensional V⊂Y with Im Λ_θ+V=Y for all θ. The spaces
E_θ=Λ_θ^{-1}(V) form a vector bundle over [α,β] with dim E_θ=dim V. Trivialise it and define the *parity* p(Λ)=sign det(Λ_α|E_α→V)·sign det(Λ_β|E_β→V)∈{±1}.
This is independent of choices, multiplicative for direct sums, unchanged when Λ is multiplied by paths of isomorphisms, invariant under homotopies with invertible ends, and equal to 1 if all Λ_θ are invertible
(Fitzpatrick–Pejsachowicz, Trans. AMS 326 (1991)).

**Proposition 4.1.** Let ρ̃_θ, θ∈[α,β], be a continuous path in U∩X_n such that Λ_θ=DF(ρ̃_θ):X_n→Y_n is a path of index-0 Fredholm operators, invertible at the ends, with p(Λ)=−1. Then for every δ>0 there are θ and
f∈X_n, 0<‖f‖<δ, with F(ρ̃_θ+f)=F(ρ̃_θ−f).

*Proof.* Let G(θ,f)=½[F(ρ̃_θ+f)−F(ρ̃_θ−f)]=Λ_θf+N(θ,f). By Proposition 2.3 and compactness, N(θ,·) has on the δ-ball a Lipschitz constant ε(δ)→0, uniformly in θ. Take V,E_θ as
above, closed complements Z_θ of E_θ depending continuously on θ, and Π:Y_n→Y_n/V. ΠΛ_θ:Z_θ→Y_n/V is an isomorphism with inverse bounded uniformly in θ. By contraction, for small e∈E_θ the equation ΠG(θ,e+z)=0 has a unique
small solution z=z(θ,e)∈Z_θ, it is continuous, and ‖z‖=o(‖e‖) uniformly. Put γ_θ(e)=G(θ,e+z(θ,e))∈V; γ_θ(e)=Λ_θe+o(‖e‖) uniformly. If the statement failed for some δ, then for some r>0 no γ_θ would have a zero
with 0<‖e‖≤r (note e≠0 implies e+z≠0). Then the Brouwer degree of γ_θ on the r-ball of E_θ (in the trivialisation) would be independent of θ. At the ends it is
sign det(Λ_θ|E_θ), as Λ_θ is invertible there. So p(Λ)=1, a contradiction. ∎

**Proposition 4.2 (what has to be shown).** Suppose that for some a and some interval [0,θ₁]⊂[0,1] the operators L_0, L_{θ₁} are invertible in every 𝓜_m, m∈4ℕ∪{0}, and the block of mode 4 has parity p₄=−1 on [0,θ₁]. Then Theorem 1 holds.

*Proof.* Let p_m be the parity of the mode-m block; p_m=1 for m>M. The parity of L on X_n is σ_n=p₀∏_{j≥1}p_{jn}. Suppose σ_n=1 for all n∈4ℕ. Taking n>M gives p₀=1. Then
p_n=∏_{j≥2}p_{jn} for all n∈4ℕ, and descending induction from n>M gives p_n=1 for all n∈4ℕ, contradicting p₄=−1. So σ_n=−1 for some n∈4ℕ. Proposition 4.1 with ρ̃_θ=ρ_θ gives θ and f≠0, arbitrarily small in H^{10}⊂C⁸, with
F(ρ_θ+f)=F(ρ_θ−f). For small f the functions ρ_θ±f are C⁸ and C²-close to ρ_θ, so K[ρ_θ±f] are convex with positive curvature. K_±=A K[ρ_θ±f] are two different origin-symmetric convex bodies with equal
section perimeters. ∎

(The product argument is needed because other modes might become singular at the same time as mode 4.)

## 5. Reduction to a statement about mode 4

**Proposition 5.1.** Let D_θ=D_θ(c) be the 2×2 determinant defined in (6.4). There is a₀ such that for a≥a₀: D_θ<0 for θ=0 and D_θ>0 for all θ∈[3/4,1].

This is proved in Section 7. *Deduction of the hypothesis of Proposition 4.2.* The weight B depends real-analytically on θ and on a, so in each mode T_B is a norm-analytic family of Fredholm operators
of index 0, and its singular parameters are isolated unless the family is singular throughout (on a connected parameter interval). At a=1, θ=0 the operator is R, invertible in every mode. So for all a>1 outside a countable set, L_0 is invertible
in all modes. Take such an a≥a₀. Then for each of the finitely many m≤M(a) the block L_θ^{(m)} is invertible at θ=0, hence for all but finitely many θ∈[0,1]. Choose θ₁∈[3/4,1] such that L_{θ₁} is invertible in all modes. By Proposition 6.1 below,
p₄=sign(D_0D_{θ₁})=−1. ∎

## 6. Mode 4: the 2×2 determinant

For g(t)cos4φ, g even, and ν with azimuth φ_ν: from ν·w=0, cos(φ_w−φ_ν)=−st/√((1−s²)(1−t²)). So T_{B_θ}(g cos4φ)=J²·(𝒯_θg)(s)cos4φ_ν, with

 𝒯_θg(s)=4∫_0^{√(1−s²)}k_θ(s,t)g(t)dt, s∈(0,1),  k_θ=J^{-2}B_θ·T₄(C)/√(1−s²−t²),  C²=s²t²/((1−s²)(1−t²)),  (6.1)

T₄(C)=1−8C²(1−C²) (dθ=dt/√(1−s²−t²); four arcs contribute equally). J depends on s only; multiplying by J^{-2} does not change parities, and neither does replacing f=ρ_θg by g. The parity is also the same for the realisation
𝒯_θ:𝖷→𝖸, 𝖷=L²(S²)∩𝓜_4, 𝖸=H^{1/2}(S²)∩𝓜_4: choose the finite-dimensional V of smooth functions with Im 𝒯_θ+V=𝖸 for all θ; by Lemma 2.2 the spaces 𝒯_θ^{-1}(V)
consist of smooth functions, are the same for both realisations, and Im+V is the whole space in both. We identify elements of 𝓜_4 with functions of t (or s) in (0,1).

*Steps (i)–(iv) below hold for any smooth positive weight B depending only on (s²,t²).* Let τ=1/√2, 𝖷_e={g=0 on (τ,1)}, 𝖷_p={g=0 on (0,τ)}, 𝖸_e={h∈𝖸: h=0 on (τ,1)}.
If g∈𝖷_p and s>τ, then √(1−s²)<τ and 𝒯g(s)=0: so 𝒯𝖷_p⊂𝖸_e. Let 𝒯_ep:𝖷_p→𝖸_e be the restriction and 𝒯_pe:𝖷_e→𝖸/𝖸_e the induced map.

(i) *𝒯_ep is injective with closed range.* If g∈𝖷_p, 𝒯g=0, then ∫_τ^{√z}k(√(1−z),t)g(t)dt=0 for z∈(1/2,1). In the variables z,Y=t² this is an Abel equation with
kernel (z−Y)^{-1/2}b̃(z,Y), b̃ smooth on 1/2≤Y≤z<1, b̃(z,z)>0 (as T₄=1 when s²+t²=1). Such an equation has only the zero solution (compose with the Abel integral and differentiate; a second-kind Volterra equation with locally bounded kernel results). The range is closed because
𝒯 is Fredholm.

(ii) *𝒯_pe is surjective.* Its range is the image of 𝒯𝖷 in 𝖸/𝖸_e, hence closed of finite codimension. Let λ∈𝖸′ vanish on 𝖸_e and on 𝒯𝖷_e. Then λ is a distribution supported in {|s|≥τ}. 𝒯^tλ∈L² vanishes on |t|<τ
because λ𝒯𝖷_e=0, and on |t|>τ because then the circle S(w) lies in {|s|<τ}. So 𝒯^tλ=0, λ is smooth by Lemma 2.2, and the argument of (i) for the transposed kernel gives λ=0.

(iii) *N=ker 𝒯_pe has dimension 2.* 𝒯_pe is surjective along the path of weights from B to 1, so dim N is constant along the path. For B≡1 substitute v=Y/(1−Y), ζ=z/(1−z): then C²=v/ζ, and with H(v)=g/(√Y(1+v)^{3/2}) the equation of N becomes, up to nonvanishing factors,
∫_0^ζH(v)(ζ−v)^{-1/2}(ζ²−8vζ+8v²)dv=0, 0<ζ<1. Let 𝐈 be integration from 0, κ(u)=u^{-1/2}. From uκ=½ 1*κ we get ζ(b*κ)=(Ξb)*κ with Ξb=vb+½𝐈b. By injectivity of the Abel transform the equation is Ξ²H−8Ξ(vH)+8v²H=0. As 𝐈(vH)=v𝐈H−𝐈²H,
this reads v²H−3v𝐈H+(15/4)𝐈²H=0, i.e. v²u″−3vu′+(15/4)u=0 for u=𝐈²H. The solutions are spanned by v^{3/2},v^{5/2}, so H∈span(v^{-1/2},v^{1/2}), i.e. g∈span(1/(1−Y), Y/(1−Y)²); both are admissible. (Here H∈L¹ near 0 since g∈L².) So dim N=2.

(iv) *dim 𝖸_e/𝒯𝖷_p=2.* Consider δ:N→𝖸_e/𝒯𝖷_p, g↦𝒯g. By (i), ker 𝒯→ker δ, g↦g|_{(0,τ)}, is bijective. By (ii), 𝖸=𝖸_e+𝒯𝖷, and 𝖸_e∩𝒯𝖷=𝒯(N+𝖷_p), so coker 𝒯≅coker δ. Hence index δ=index 𝒯=0. 

Now return to B_θ. For t>τ we have |ω|>π/4>δ₀, so q_θ=1 and

 **k_θ(s,t)=k_0(s,t) for t>τ,  k_0(s,t)=(1+c(1−s²−t²))^{-3/2}T₄(C)(1−s²−t²)^{-1/2}=k_0(t,s).** (6.2)

So 𝖶:=𝒯_θ𝖷_p does not depend on θ. Let N_θ be the space N for 𝒯_θ, and ψ_1^θ,ψ_2^θ a basis of N_θ depending continuously on θ. Let ψ*_i=ψ_i^0 restricted to (0,τ). For g∈𝖷_p, by symmetry of k_0 and Fubini,

 ∫_0^τψ*_i 𝒯_θg ds=4∫_τ^1g(t)∫_0^{√(1−t²)}k_0(s,t)ψ*_i(s)ds dt=0, (6.3)

because ψ_i^0∈N_0 and √(1−t²)<τ. The two functionals ℓ_i(h)=∫_0^τψ*_ih ds are independent on 𝖸_e (which is dense in L²(0,τ)) and vanish on 𝖶; by (iv) they give an isomorphism ℓ:𝖸_e/𝖶→R². Define

 Δ_{ij}(θ)=∫_0^τ∫_0^τψ*_i(s)k_θ(s,t)ψ_j^θ(t)dt ds,  D_θ=det Δ(θ). (6.4)

(k_θ=0 is understood where s²+t²>1, which does not occur here.)

**Proposition 6.1.** 𝒯_θ is invertible iff D_θ≠0, and p₄=sign(D_αD_β) on an interval [α,β] with D_α,D_β≠0.

*Proof.* Let 𝖢 be a complement of 𝖶 in 𝖸_e, dim 𝖢=2, independent of θ. By (ii), Im𝒯_θ+𝖢=𝖸. E_θ=𝒯_θ^{-1}(𝖢) consists of the g=g_e+g_p with g_e∈N_θ and 𝒯g_p equal to minus the 𝖶-component of 𝒯g_e; so
g↦g_e is a bundle isomorphism E_θ→N_θ, and ℓ(𝒯_θg)=ℓ(𝒯_θg_e). So in fixed coordinates on 𝖢 (via ℓ) and in the basis ψ_j^θ the matrix of 𝒯_θ|E_θ is 4Δ(θ). ∎

The sign of D_θ depends on the orientation of the chosen basis of N_θ. For Proposition 5.1 the basis is the one fixed in 7.6, continuous in θ, with ψ*_i=ψ_i^0 (this makes the sign unambiguous).

## 7. The limit a→∞

Put ε=1/c. All constants C are uniform in θ∈[0,1] and 0<ε≤ε₀. X=s², Y=t²; z=1−s².

### 7.1 Normal form of the equation of N_θ

ψ∈N_θ means ∫_0^{√z}k_θ(√(1−z),t)ψ(t)dt=0 for 0<z<1/2. Let u=z−Y=e. Here x=u/(1−Y), and with (1.2)

 k_θ=(λ/q²)(1+Nu)(1+Λu)^{-3/2}u^{-1/2}T₄, N(Y)=(μ/λ−1)/(1−Y), Λ(Y)=c g(Y), g=λ²/q²+εp²/(q²(1−Y)),

C²=(1−z)Y/(z(1−Y)), 1−C²=(z−Y)/(z(1−Y)). The functions q,λ,μ,p²,g,N are smooth in Y∈[0,1/2] (and ε), g>0, g(0)=1. Define new variables

 y=c∫_0^Yg, ζ=c∫_0^zg, w=ζ−y, 0<y<ζ<Z:=c∫_0^{1/2}g≍1/ε, h(y)=ψ(√Y)·λq^{-2}g^{-1/2}/(2√Y). (7.1)

Y is a smooth function of εy with Y=εy(1+O(εy)). Let k(u)=u^{-1/2}(1+u)^{-3/2}. Then the equation becomes

 ∫_0^ζh(y)k(ζ−y)R(ζ,y)dy=0 (0<ζ<Z), R=r₂·(1+Nu)·T₄, (7.2)

with the factor 1+Nu from the line above (N here is the function N(Y), not the space N_θ), r₁=Λu/w=g(Y)(z−Y)/∫_Y^zg, r₂=r₁^{-1/2}((1+w)/(1+wr₁))^{3/2}. Let T^∞(ζ,y)=1−8v(1−v), v=y/ζ. We have C²=v r₃ with r₃=S(Y)/S(z), S=Y/(εy(1−Y)), a smooth positive function of εy. Now r₁,r₃ are smooth
functions of (εy,εζ), equal to 1 for y=ζ, so r₁−1,r₃−1=O(εw), and u=O(εw). Using εζ≤C, 0≤v≤1, |∂_ζv|,|∂_yv|≤1/ζ, (1+wr₁)/(1+w)=1+(r₁−1)w/(1+w), one gets for ρ:=R−T^∞

 |ρ|≤Cεw, |∂_ζρ|≤Cε; and for y≤ζ/2, ζ≥1: |∂_yρ|≤Cε, |∂_y∂_ζρ|≤Cε/ζ. (7.3)

(For instance T₄−T^∞=−8v(r₃−1)(1−v(r₃+1)); its ζ-derivative consists of terms O(ε) and terms O(εζ)·O(1/ζ).) Also R=1 on y=ζ.

For ε=0 we call (7.2), with R=T^∞ and Z=∞, the *model equation*; it does not depend on θ. Note |∂_r T^∞(y+r,y)|=8y|y−r|/(y+r)³≤8y/(y+r)².

### 7.2 The resolvent of k

**Lemma 7.1.** There is a decreasing positive ℓ on (0,∞) with ∫_0^wℓ(w−r)k(r)dr=1 for all w>0, ℓ(w)≤C(1+w^{-1/2}), 0≤−ℓ′(w)≤C min(w^{-3/2},w^{-2}).

*Proof.* k is the Laplace transform of m(s)=(2/π)∫_0^s(s−σ)^{-1/2}σ^{1/2}e^{-σ}dσ>0, and m≤C min(s,s^{-1/2}). So k̂(P)=∫_0^∞e^{-Pu}k(u)du=∫_0^∞m(s)/(s+P)ds extends to C∖(−∞,0], with Im k̂≠0 off the real axis, k̂>0 on (0,∞), and boundary
values k̂(−s±i0) with imaginary part ∓πm(s)≠0. Moreover k̂=√π U(½,0,P) (Tricomi function), so uniformly up to the cut k̂(P)~√(π/P) as |P|→∞ and k̂(P)→k̂(0)=∫k=2 as P→0 (DLMF 13.7.3 and §13.2(iii)). Thus 1/(Pk̂(P)) is
holomorphic in the cut plane, O(|P|^{-1/2}) at ∞ and ~1/(2P) at 0, and Cauchy's formula gives 1/(Pk̂(P))=1/(2P)+∫_0^∞n(s)/(s+P)ds, n(s)=m(s)/(s|k̂(−s+i0)|²), 0<n≤C min(1,s^{-1/2}).
Hence ℓ(w)=½+∫_0^∞e^{-sw}n(s)ds has Laplace transform 1/(Pk̂), so ℓ*k=1; and −ℓ′=∫s n e^{-sw}ds satisfies the bound. ∎

For 0<r<w put m(w,r)=∫_r^wℓ(w−r′)k(r′)dr′=1−∫_0^rℓ(w−r′)k(r′)dr′ and j(w,r)=∂_wm(w,r)=∫_0^r(−ℓ′)(w−r′)k(r′)dr′≥0; m(w,w)=0.

**Lemma 7.2.** (a) For w≤1: j≤(C/w)√(r/(w−r)). (b) For w≥1: j≤Cw^{-2} if r≤w/2, and j≤Cw^{-2}(1+(w−r)^{-1/2}) if w/2<r<w. (c) J(w):=∫_0^wj(w,r)dr≤C/(1+w).

*Proof.* (a) ∫_0^r(w−r′)^{-3/2}r′^{-1/2}dr′=(2/w)√(r/(w−r)). (b) For r≤w/2 use −ℓ′≤Cw^{-2} and ∫k=2. For r>w/2 the additional part is ≤∫_{w/2}^r(−ℓ′)(w−r′)4w^{-2}dr′≤Cw^{-2}∫_{w−r}^∞(−ℓ′)≤Cw^{-2}(1+(w−r)^{-1/2}). (c) follows. ∎

### 7.3 Equation of the second kind

Let P(ζ,y)=∫_0^{ζ−y}(∂_ζR)(y+r,y)j(ζ−y,r)dr, and P_∞ the same with T^∞; |P−P_∞|≤CεJ(w)≤Cε/(1+w).

**Lemma 7.3.** Let h be measurable on (0,Z) with ∫_0^{Z′}|h|(1+|log y|)dy<∞ for Z′<Z. Then (7.2) is equivalent to h(ζ)+∫_0^ζP(ζ,y)h(y)dy=0 for a.e. ζ. More generally if 𝐄(ζ) is the left side of (7.2), then d/dζ(ℓ*𝐄)=h+∫_0^ζPh.
Moreover, for ζ<Z, w=ζ−y:

 |P_∞|≤C/ζ if w≤1; |P_∞|≤Cw^{-2} if w≥1; |P_∞|≤C/(y(1+w)) always. (7.4)

*Proof.* ℓ*𝐄(ζ)=∫_0^ζh(y)M(ζ,y)dy, M=∫_0^wℓ(w−r)k(r)R(y+r,y)dr=1+∫_0^w(∂_ζR)(y+r,y)m(w,r)dr, so M(y,y)=1, ∂_ζM=P. By (7.4), (7.3), ∫_y^{ζ}|P(ζ′,y)|dζ′≤C(1+log(1+ζ)+|log y|), so Fubini gives ℓ*𝐄(ζ)=∫_0^ζ(h+∫_0^{ζ′}Ph)dζ′. (Here 0≤m≤1 was used.) If ℓ*𝐄=0, then
1*𝐄=k*ℓ*𝐄=0, so 𝐄=0. For (7.4) use |∂_rT^∞|≤8y/(y+r)². Third bound: y/(y+r)²≤1/y and Lemma 7.2(c). Second: by Lemma 7.2(b), |P_∞|≤Cw^{-2}[∫_0^∞y(y+r)^{-2}dr+sup_{r≥w/2}y(y+r)^{-2}·2√w], the first integral is 1, the sup is ≤1/(2w). First: if y≥w use the third bound and
ζ≤2y. If y<w, split at r=w/2: for r<w/2, j≤C/w and ∫y(y+r)^{-2}dr≤1; for r>w/2, y(y+r)^{-2}≤4y/w²≤4/w and J≤C. So |P_∞|≤C/w≤2C/ζ. ∎

From (7.4) and |P−P_∞|≤Cε/(1+w) we get for ζ≥2

 ∫_{ζ/4}^ζ|P(ζ,y)|dy≤C[(1+log ζ)/ζ+ε log(2+ζ)]. (7.5)

### 7.4 Solutions and their decay

**Lemma 7.4.** If ε₀ is small, then for all θ, all ε∈[0,ε₀] and all (h₀,h₁)∈R² there is a solution h of (7.2) on (0,Z), with h(y)=y^{-1/2}(h₀+h₁y+O(y²)) as y→0, linear in (h₀,h₁), and

 |h(y)|≤C(|h₀|+|h₁|)y^{-1/2}(1+y)^{-3/2}, 0<y<Z. (7.6)

It depends continuously on (θ,ε)∈[0,1]×[0,ε₀], uniformly on (0,Y₂] in the norm sup y^{1/2}|·| for each fixed Y₂. For ε>0 these solutions are, via (7.1), exactly the elements of N_θ.

*Proof.* *Small y.* Fix Y₁≥8 (chosen below, independent of θ,ε). For n≥0 the left side of (7.2) for y^{n−1/2} is ζ^nΨ_n(ζ), Ψ_n(ζ)=∫_0^1v^{n−1/2}(1−v)^{-1/2}(1+ζ(1−v))^{-3/2}R(ζ,ζv)dv, smooth on [0,Y₁], continuous in (θ,ε) with all derivatives.
As R(0,0·)=1−8v+8v²,

 Ψ_n(0)=π((1/2)_n/n!)·[1−8(n+½)/(n+1)+8(n+½)(n+3/2)/((n+1)(n+2))]=π((1/2)_n/n!)·n(n−1)/((n+1)(n+2)). (7.7)

So Ψ_0(0)=Ψ_1(0)=0 and Ψ_n(0)>0 for n≥2. Moreover Ψ_0′(0)=0: for ε>0, y^{-1/2} corresponds by (7.1) to a function ψ that is smooth and even in t near t=0; extend it smoothly; then ψcos4φ is a smooth function near the equator, T_{B_θ}(ψcos4φ) is
smooth near the pole and of the form H(b)cos4φ, b²=z, hence O(b⁴)=O(z²). The left side of (7.2) equals this up to a bounded factor, so Ψ_0=O(ζ²); for ε=0 pass to the limit [or check: Ψ_0′(0)=−(3/2)∫v^{-1/2}(1−v)^{1/2}(1−8v+8v²)dv=0].
Hence for given h₀,h₁ and every N there are unique h₂,…,h_N, linear in (h₀,h₁) and continuous in (θ,ε), such that the left side of (7.2) for h_N=Σ_{n≤N}h_ny^{n−1/2} is ζ^{N+1}·(smooth)=:𝐄_N. Then f_N:=d/dζ(ℓ*𝐄_N)=ℓ*𝐄_N′=O(ζ^{N+1/2}) on (0,Y₁]. We
look for h=h_N+h^♯ with h^♯+∫_0^ζPh^♯=−f_N on (0,Y₁] in the space with norm sup y^{-N-1/2}|·|. By (7.4), |P|≤C(Y₁)/ζ for ζ≤Y₁, so the integral operator has norm ≤C(Y₁)/(N+3/2)≤½ for N large. This gives a unique h^♯, continuous in (θ,ε) (as ∫_0^ζ|P_{θ,ε}−P_{θ′,ε′}| is small in the sense of the operator norm, by dominated convergence in the definition of P). By Lemma 7.3 h solves (7.2) on (0,Y₁],
and |h|≤C(Y₁)(|h₀|+|h₁|)y^{-1/2}. By uniqueness h does not depend on N.

*Large y.* On (Y₁,Z) solve h+∫_{Y₁}^ζPh=−∫_0^{Y₁}Ph by contraction with norm sup y²|·|. The operator norm is at most sup_ζ ζ²∫_{Y₁}^ζ|P|y^{-2}dy. For y>ζ/2, (7.5) gives a contribution ≤C[(1+log Y₁)/Y₁+ε log(1/ε)]. For y<ζ/2, |P|≤Cζ^{-2}+Cε/ζ≤Cζ^{-2} (as εζ≤C), contribution ≤C/Y₁. So
for Y₁ large and then ε₀ small it is ≤½. The right side is ≤C(Y₁)ζ^{-2}(|h₀|+|h₁|) by the same bounds [for ζ≤2Y₁ use |P|≤C(Y₁)/ζ]. This gives (7.6), and continuity as before.

*Last statement.* For ε>0, (7.6) shows ψ∈L²; the two-dimensional family lies in N_θ, and dim N_θ=2 by 6(iii). ∎

**Lemma 7.5.** Let h be a solution as in Lemma 7.4 with |h₀|+|h₁|≤1, and I=∫_0^Zh dy. For 8≤ζ<Z

 |h(ζ)|≤C[ζ^{-2}|I|+ζ^{-3}(1+log ζ)+εζ^{-2}log(2+ζ)]. (7.8)

*Proof.* Let Y₂=ζ/4. For z′>Y₂ we have ∫_{Y₂}^{z′}k(z′−y)R(z′,y)h dy=−∫_0^{Y₂}Q(z′,y)h(y)dy, Q(z′,y)=k(z′−y)R(z′,y). Convolve with ℓ from Y₂ on and differentiate (Lemma 7.3 with starting point Y₂):

 h(ζ)+∫_{Y₂}^ζPh dy=−∫_0^{Y₂}V(ζ,y)h(y)dy, V(ζ,y)=∂_ζ∫_{Y₂}^ζℓ(ζ−z′)Q(z′,y)dz′ (Y₂ held fixed).

For y≤Y₂/2: V=ℓ(ζ−Y₂)Q(Y₂,y)+∫_{Y₂}^ζℓ(ζ−z′)∂_{z′}Q(z′,y)dz′. On z′∈[Y₂,ζ], y≤Y₂/2, by (7.3) and ε≤C/ζ: |Q|≤Cζ^{-2}, |∂_{z′}Q|,|∂_yQ|≤Cζ^{-3}, |∂_y∂_{z′}Q|≤Cζ^{-4}; and ∫_0^ζℓ≤Cζ. So |V|≤Cζ^{-2}, |∂_yV|≤Cζ^{-3}.
For Y₂/2<y<Y₂: put r₀=Y₂−y≤ζ/8, w=ζ−y≥3ζ/4; as in Lemma 7.3, V=R(Y₂,y)j(w,r₀)+∫_{r₀}^w(∂_ζR)(y+r,y)j(w,r)dr, so |V|≤Cw^{-2}+Cw^{-2}+CεJ(w)≤Cζ^{-2} (the middle term is estimated as in the second bound of (7.4)).
In both cases |V(ζ,y)−V(ζ,0)|≤Cζ^{-3}y. Hence |∫_0^{Y₂}Vh|≤Cζ^{-2}|∫_0^{Y₂}h|+Cζ^{-3}∫_0^{Y₂}y|h|≤Cζ^{-2}(|I|+C/ζ)+Cζ^{-3}(1+log ζ), using (7.6). By (7.6), (7.5), ∫_{Y₂}^ζ|P||h|≤Cζ^{-2}[(1+log ζ)/ζ+ε log(2+ζ)]. ∎

For the model equation the same proof (ε=0, Z=∞) gives: if ∫_0^∞h=0 then |h|≤Cζ^{-3}(1+log ζ), so ∫_0^∞y|h|dy<∞.

### 7.5 Nondegeneracy of the model

**Lemma 7.6.** Let h be a solution of the model equation from Lemma 7.4 with ∫_0^∞h dy=0 and ∫_0^∞yh dy=0. Then h=0.

*Proof.* Multiply the model equation by ζ²: ζ²(k*h)−8ζ(k*(yh))+8k*(y²h)=0 on (0,∞). Let ĥ,k̂ be Laplace transforms, for P>0. Then (ĥk̂)″−8(ĥ′k̂)′+8ĥ″k̂=0, that is

 k̂ĥ″−6k̂′ĥ′+k̂″ĥ=0, P>0. (7.9)

Since h, yh are integrable, ĥ∈C¹[0,∞) with ĥ(0)=0, ĥ′(0)=0. On (0,1]: k̂≥c, |k̂′|=∫uk e^{-Pu}du≤C(1+log(1/P)), k̂″=∫u²k e^{-Pu}du≤C/P. Let 𝐦(P)=sup_{(0,P]}|ĥ′|; |ĥ(σ)|≤σ𝐦(σ). By (7.9) |ĥ″(σ)|≤C(1+log(1/σ))𝐦(P) for σ≤P, so
𝐦(P)≤𝐦(P)·C∫_0^P(1+log(1/σ))dσ. So 𝐦=0 near 0, and ĥ≡0 on (0,∞) by uniqueness for the regular linear equation (7.9). So h=0. ∎

So on the 2-dimensional space of model solutions the functional ∫h is not zero [otherwise ∫yh would be defined on the whole space and would have a nonzero kernel], and on its kernel ∫yh is injective. We fix a basis h_1^0,h_2^0 with

 ∫h_1^0=1; ∫h_2^0=0, ∫y h_2^0=1, (7.10)

and let 𝐚_1,𝐚_2∈R² be their coefficient pairs (h₀,h₁).

### 7.6 Proof of Proposition 5.1

For θ∈[0,1], ε∈(0,ε₀] let h_j=h_j^{θ,ε} be the solutions of (7.2) with coefficients 𝐚_j, and ψ_j^θ the functions corresponding by (7.1). This is a basis of N_θ, continuous in θ. For θ=0 (q=1, g=1, y=Y/ε) write h_i^*=h_i^{0,ε}, corresponding to ψ_i^0=ψ_i^*. With ψ_jdt=εχ_θh_jdy, χ_θ=q²/(λ√g) (as a function of Y; χ_θ=1 at Y=0), X=εξ,
and K(X,Y)=c^{3/2}k_θ(√X,√Y),

 Δ_{ij}=c^{-3/2}ε²∫_0^{1/(2ε)}∫_0^Z K(εξ,Y(y))h_i^*(ξ)h_j(y)χ_θ(Y(y))dy dξ. (7.11)

With x=(1−X−Y)/(1−Y), e=1−X−Y: K=q(μx+λ(1−x))(εq²+εp²x+x(1−Y)λ²)^{-3/2}e^{-1/2}T₄(C). On 𝐐₁={X,Y∈[0,½], X+Y≤¾} this is smooth in X,Y and continuous with all derivatives in ε∈[0,ε₀], since x≥¼ there; K(0,0)→1 as ε→0. On 𝐐₂={X,Y∈[0,½], X+Y>¾}, |K|≤Ce^{-1/2}(ε+e)^{-3/2}. Let α(Y)=K(0,Y)/K(0,0), β(X)=K(X,0)/K(0,0). Then

 K=K(0,0)[β(X)α(Y)+XY κ_ε(X,Y)], (7.12)

κ_ε bounded on 𝐐₁, uniformly in ε, θ, and jointly continuous there up to ε=0; |XYκ_ε|≤C(1+e^{-1/2}(ε+e)^{-3/2}) on 𝐐₂. And κ_0(0,0)=∂_X∂_Y log K|_{ε=0,X=Y=0}. For ε=0,

 log K=(function of Y)+log(μx+λ(1−x))−2 log x+log T₄(C), x=1−X/(1−Y), T₄(C)=1−8XY+O(XY(X+Y)).

So ∂_X at X=0 of the second and third term is −(1−Y)^{-1}[(μ−λ)/μ−2]=(1+λ/μ)/(1−Y). By (1.3), near ω=0: λ=1−θω⁴+4θω³tan ω=1+O(Y²), μ=1−12θω²−θω⁴=1−12θY+O(Y²). So λ/μ=1+12θY+O(Y²), and ∂_Y at Y=0 of (1+λ/μ)/(1−Y) is 2+12θ. Therefore

 **κ_0(0,0)=2+12θ−8=12θ−6.** (7.13)

Let 𝐣(h)=∫_0^Zα(Y)χ_θh dy and 𝐣*(h)=∫_0^{1/(2ε)}β(εξ)h dξ. Since αχ_θ=1+O(εy), (7.6) and Lemma 7.4 (dominated convergence) give 𝐣(h_1)→1, 𝐣(h_2)→0, and the same for 𝐣*, as ε→0, uniformly in θ. Let ĥ_2=h_2−(𝐣(h_2)/𝐣(h_1))h_1, so 𝐣(ĥ_2)=0; similarly ĥ_2^* with 𝐣*(ĥ_2^*)=0. These changes do not
change det Δ. From 𝐣(ĥ_2)=0, |∫_0^Zĥ_2|≤Cε∫y|ĥ_2|≤Cε log(1/ε), so by (7.8)

 |ĥ_2(y)|≤C[y^{-3}(1+log y)+ε log(1/ε)y^{-2}], 8≤y<Z. (7.14)

Thus ∫_{y>Y₂}y|ĥ_2|dy≤C[(1+log Y₂)/Y₂+ε log²(1/ε)], and with local convergence ∫_0^Zyĥ_2dy→∫yh_2^0=1. The same holds for ĥ_2^*. By (7.11), (7.12), det Δ is (K(0,0)c^{-3/2}ε²)² times the determinant of

 [𝐣*(h_1^*)𝐣(h_1)+E_11, E_12; E_21, E_22], E_{ij}=∬XYκ_ε χ_θ h_i^*h_j dy dξ (with ĥ_2^*,ĥ_2 for index 2).

*Contribution of 𝐐₁.* X=εξ, Y≤Cεy, κ_ε bounded, ∫y|h_1|dy≤C log(1/ε), ∫y|ĥ_2|dy≤C: so it is O(ε²log²(1/ε)) for E_11, O(ε²log(1/ε)) for E_12,E_21, and for E_22, by dominated convergence with the uniform integrability just shown, ε²(κ_0(0,0)+o(1)).
*Contribution of 𝐐₂.* There ξ,y≥c′/ε, so |h_1|,|h_1^*|≤Cε², |ĥ_2|,|ĥ_2^*|≤Cε³log(1/ε), and ∬_{𝐐₂}(1+e^{-1/2}(ε+e)^{-3/2})dy dξ≤Cε^{-2}∬_{𝐐₂}(…)dXdY≤Cε^{-2}log(1/ε) (the set {e≤η}∩𝐐₂ has measure O(η²)). So the contributions are O(ε²log), O(ε³log²), O(ε⁴log³).

Hence the determinant is (1+o(1))·ε²(12θ−6+o(1))+O(ε⁴log²(1/ε)), uniformly in θ. So for c large D_θ has the sign of 12θ−6 for θ=0 and θ∈[3/4,1]: negative at 0, positive on [3/4,1]. This proves Proposition 5.1, and with Propositions 4.2 and 6.1, **Theorem 1**. ∎

## 8. Non-congruent pairs (Theorem 2)

Take a, θ₁ and n∈4ℕ as in the proof of Proposition 4.2, so the parity of DF(ρ_θ) on X_n, θ∈[0,θ₁], is −1. Let η∈X_n be smooth with a nonzero component in 𝓜_n and so small that ρ̃_θ=ρ_θ+η has the following properties for all θ: DF(ρ̃_θ) is
invertible on X_n for θ=0,θ₁, Fredholm of index 0 for all θ, and the path still has parity −1 (homotopy ρ_θ+ση, 0≤σ≤1); K[ρ̃_θ] is convex with positive curvature. Let G_θ⊂O(3) be the symmetry group of A K[ρ̃_θ]. It contains the group D_{nh} (order 4n) generated by the rotation by 2π/n about the axis,
the reflections φ→−φ and −I. The symmetry group of A K[ρ_θ] is O(2)×{±1}: that body is a body of revolution but not a ball, since a>1 is large and near the poles it is an ellipsoid of revolution with different semi-axes. By the Montgomery–Zippin theorem on neighbouring subgroups and compactness in θ, for η small G_θ is conjugate, by
an element close to I, to a subgroup of O(2)×{±1}. Since it contains the rotations of order n≥4 about the given axis, its elements preserve this axis. G_θ does not contain a rotation about the axis of angle outside (2π/n)Z, since then G_θ would contain D_{n′h} with n′>n, n|n′, or all rotations, and the 𝓜_n-component of ρ̃_θ (that is of η) would vanish. So G_θ=D_{nh}.

Proposition 4.1 gives θ_i, f_i→0, f_i≠0 in X_n, with F(ρ̃_{θ_i}+f_i)=F(ρ̃_{θ_i}−f_i). Let K_±^i=A K[ρ̃_{θ_i}±f_i]; pass to a subsequence with θ_i→θ_*. Suppose K_-^i=O_iK_+^i (up to a translation, which is 0 because both are centred at 0), O_i∈O(3), for infinitely many i. A limit O of O_i lies in G_{θ_*}=D_{nh}, which is contained in the symmetry group of K_+^i; replacing O_i by O_iO^{-1} we may assume O_i→I.
The symmetry groups of K_±^i contain D_{nh} and, for large i, are conjugate to subgroups of G_{θ_*}=D_{nh} (Montgomery–Zippin again), so they are equal to D_{nh}. Hence O_i normalises D_{nh}. The normaliser of D_{nh} (n≥4) in O(3) is finite, so O_i=I for large i and K_+^i=K_-^i, contradicting f_i≠0. So K_±^i are not congruent for large i. ∎

## 9. Checks made

* `check_sign.py` computes D_θ in floating point from (6.1), (6.4), directly in the original variables (cutoff in (1.3) replaced by exp(−(ω/0.25)⁴)). For a=160 the normalised values c²D_θ/Δ_11² at θ=0,¼,½,¾,1 are
 −1.680, −0.844, −0.010, 0.823, 1.655: proportional to 12θ−6 as predicted by (7.13).
* `check_galerkin.py` tests Section 6 against the full operator, without using the 2×2 reduction: for a body of revolution with a flat equatorial zone it compares the sign of D with the sign of the determinant of the truncated matrix of R^{-1}T_B in mode 4 in Legendre functions (size up to 180). Both change sign as a grows,
 D between a=12 and a=14; the converged matrix sign is + at a=10 and − at a=16. The matrices are ill conditioned (smallest singular values 1.3e-8 and 1.5e-10 in double precision), so this is supporting evidence, not a certificate.
* The matrix truncations converge slowly (the bodies are long), and truncations that are too small give wrong signs (e.g. for ellipsoids of revolution, whose mode-4 determinant in fact never changes sign in the computed range). This was an actual error in an early experiment.

Run: `python check_sign.py` (about 1 minute), `python check_galerkin.py` (a few minutes); numpy, scipy.

## 10. Literature

Known and used only as background: Yaskin 2010 (polytopes); Howard–Nazarov–Ryabogin–Zvavitch (bodies of revolution, unpublished); Rusu's thesis 2008 (analytic deformations of the ball); Ryabogin–Yaskin, Proc. AMS 2013 (non-symmetric counterexamples). Searches of the web and arXiv on 22 December 2026 found no
earlier solution for origin-symmetric bodies; Gardner's version-3 update (2026) says the problem is open. The search was not exhaustive.

## Remarks added after the review

An independent AI referee rederived Sections 1–8 by hand and found no gap, only cosmetic remarks
([report](../gardnerperim-review/REPORT.md)). Its independent numerics (its own code, floating point: evidence, not proof)
agree with the proof and produced a concrete pair. A human expert should still read Sections 2, 6 and 7 before any public
claim. Its remarks, which are part of this document:

- **The pair in Theorem 1 may be congruent.** For a perturbation in azimuthal mode 4 the two bodies ρ+f and ρ−f differ by
  a rotation through 45° about the axis. They are still different bodies with equal section perimeters, which answers
  "is K = L?" as posed: the perimeter function is invariant under a rotation that does not preserve the body. Theorem 2
  removes congruence.
- **The key logical step** does not rely on a kernel alone: both end operators are invertible and the reduced
  determinants have opposite signs (parity −1); Lyapunov–Schmidt reduction and Brouwer degree (Krasnoselskii's theorem in
  the Fitzpatrick–Pejsachowicz form) then give solutions with f ≠ 0 and f → 0.
- In Lemma 7.4 the constants are chosen in the order Y₁ first, then ε₀. In Section 7 the second eigenvalue is
  ε²(12θ−6+o(1)) against errors O(ε⁴ log³).
- **A numerical pair** (files `pair.txt`, `verify_pair.py` in the review folder): for the gauge q with q+q″ ∝ 0.02+t²⁸
  and a = 1.60288…, two origin-symmetric bodies whose radial functions differ by up to 0.6%, with all central sections
  convex, have central section perimeters that agree to relative 1.5·10⁻¹² over 200 random planes (the difference is
  about 10⁻⁵ if a is shifted by 0.01). The coordinating session read that script (it computes perimeters directly from
  the section curves, with no formula from this proof) and reran it with the same output. This pair is congruent, so
  it illustrates Theorem 1 only. It would be a natural base for a computer-assisted explicit proof.
- No conflict was found with the known uniqueness theorems (bodies of revolution: Howard–Nazarov–Ryabogin–Zvavitch;
  polytopes: Yaskin; near the ball). No earlier solution was found on the web, arXiv, Zenodo or hexagonmath.org; Gardner's
  2026 update says the problem "in all its versions, is still open". Not checked: Gardner's book itself, the original
  texts of the cited operator-theoretic results, MathSciNet and zbMATH.

## Remarks added after the second review

A second independent AI referee, working slowly and without reading the first report until its own verdict was written,
found **no gap** ([report](../gardner-review2/REPORT.md)): Theorem 1 (equal section perimeters, K₊ ≠ K₋) and Theorem 2
(a non-congruent pair) in ℝ³ are correct. This is not human peer review; all referees so far are AI systems and may
share blind spots. A specialist in Radon-type transforms should read Lemma 2.2 and Proposition 2.3.

1. **No loss of derivatives:** one integration by parts on the circle recovers the derivative.
2. **Mode 0.** The mode-0 equation is of Abel–Volterra type and always invertible, so the perturbation f is never
   rotation invariant. This is why there is no conflict with the uniqueness theorem of Howard, Nazarov, Ryabogin and
   Zvavitch for bodies of revolution; the remark was missing from the text.
3. **The sign change is an analytic limit** (12θ − 6), not a computation. Independent 60-digit evaluation at a = 160
   gives normalised values −1.680, −0.013, 1.649 at θ = 0, ½, 1; the full mode-4 operator at a = 40, without the 2×2
   reduction, changes sign between θ = 0.60 and 0.64, where the reduced determinant vanishes near 0.62.
4. **An explicit non-congruent convex pair** (aspect ratio about 10; `../gardner-review2/pair_n40_J4.npz`, checked by
   `verify3.py`, rerun by the coordinating session): the gauges differ by up to 2.0·10⁻³; over 600 random planes the
   perimeters agree to 3·10⁻¹¹; the discrepancy fell from 4·10⁻⁷ to 3·10⁻¹¹ under refinement; the volumes differ by
   7.05·10⁻⁶. With θ held at wrong values the best linearised discrepancy is still 6·10⁻⁸ to 9·10⁻⁷, so agreement at
   the level 10⁻⁷ alone would prove nothing. This is numerical evidence, not a certificate.
5. **Sources.** Gardner's update 3.0 (14 September 2026, p. 12) and Rusu's thesis are quoted correctly. No earlier
   solution was found. Nearest item: Zenodo 24913750, on *maximal* section perimeters of non-symmetric bodies, a
   different problem (abstract only; the record is reported to have been removed since).
