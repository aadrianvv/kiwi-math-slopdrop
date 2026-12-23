# Different origin-symmetric convex bodies in Rⁿ (n ≥ 4) whose central hyperplane sections all have equal mean width

**AI-generated research draft, 22 December 2026. Not peer reviewed.**

## 0. The question, its versions, and what is settled here

**Source question.** R. J. Gardner, *Geometric Tomography*, Problem 7.6. The book itself was not accessible to us; the text is quoted from
A. Rusu's thesis, [Determining Starlike Bodies By Their Curvature Integrals](https://people.math.sc.edu/howard/Theses/rusu.pdf) (Univ. of South Carolina, 2008):
"*Let K1 and K2 be centered convex bodies in R3 whose sections by any plane through the origin have equal perimeters. Is K1 = K2? If the answer is positive, is the
natural generalization to starlike bodies in Rn true?*", with the comment "*This is not even known when one of the bodies is the Euclidean ball.*"
Gardner's [update, version 3.0 (September 2026), p. 12](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=12): "*The problem as stated, in all its versions, is still open.*"

**Versions found in the literature.**
* (V0) the problem in R³ (perimeters of plane sections);
* (V1) Rusu, Conjecture 1: "*Let K1, K2 ∈ Cⁿ and 1 ≤ i ≤ k−1 ≤ n−2 and assume V_i(K1 ∩ P) = V_i(K2 ∩ P) for all P ∈ Gr_k(Rⁿ). Then K1 = K2.*" (Cⁿ: centred convex bodies, V_i: intrinsic volumes).
  The same generalisation is in Ryabogin–Yaskin ([arXiv:1201.0544](https://arxiv.org/abs/1201.0544)): "*The question can also be generalized to higher dimensions and all intermediate intrinsic volumes V_i, as well as sections of other dimensions.*"
  We write (V1; k, i). Yaskin (2010) proves the case i=k−1 for polytopes;
* (V2) Rusu, Conjecture 2: the case i=k−1 of (V1) with K2 the unit ball;
* (V3) the analogue for projections: known to be true (Alexandrov's projection theorem).

**Verdict.**

| version | status after this file |
|---|---|
| (V0) | disproved in [gardnerperim/PROOF.md](../gardnerperim/PROOF.md) (called [GP] below), not here |
| (V1; k=n−1, i=1), every n ≥ 4 | **DISPROVED here** (Theorems 1, 2) |
| (V1; k=n−1, 2 ≤ i ≤ n−2), in particular surface area for n ≥ 4 | open; obstacle in Section 9 |
| (V1; k ≤ n−2), n ≥ 4 | open; the method does not apply (Section 9) |
| (V2) one body a ball | open; only a local uniqueness statement (Proposition 9.1) |

So Conjecture 1 of Rusu's thesis, as a statement for all i, k, n, is false in every dimension n ≥ 3, but only the cases above are decided.

> **Theorem 1.** Let n ≥ 4 and r ≥ 2. There are two different origin-symmetric convex bodies K₊ ≠ K₋ in Rⁿ, with C^r boundaries of everywhere positive curvature, such that
> V₁(K₊∩H)=V₁(K₋∩H) for every hyperplane H through the origin.
>
> **Theorem 2.** The pair can be chosen so that K₊ and K₋ are not congruent.

V₁ of a convex body in an (n−1)-dimensional space is a constant multiple of its mean width, so equivalently: all central hyperplane sections have equal mean width.

**Not claimed.** No explicit pair is given. Nothing is claimed about V_i with i ≥ 2 (in particular nothing about the surface area of sections when n ≥ 4), about sections of dimension ≤ n−2, or about the case
that one body is a ball. The proof uses no computer calculation; `check_sign.py` is a floating-point sanity check only.

**Relation to [GP].** The scheme is that of [GP]: the derivative of K↦V₁(K∩ν^⊥) at a body of revolution is a weighted Funk transform, it splits into modes, in mode 4 invertibility is a 2×2 determinant D, a sign change of D gives
bifurcation. New here: the regularity statement in Rⁿ (Section 2), the symmetry classes (Section 3), the general form of the reduction (Section 4), and the asymptotics (Sections 5–7), which are organised differently from [GP, Section 7]:
an exact second-kind equation (6.4) replaces the resolvent estimates, and the sign change is produced by a perturbation of the *side* of a long ellipsoid, so that only a leading term is needed.

**Notation.** n ≥ 4, **γ=(n−2)/2 ≥ 1**, κ=3/(n(n−2)). |S^{j}| is the area of the unit sphere. C denotes constants that may change from line to line. H^σ: Sobolev space of even functions on S^{n−1}.

---

## 1. The map and its derivative

For ν∈S^{n−1} let S(ν)=S^{n−1}∩ν^⊥ (a sphere of dimension n−2) with its surface measure dw. For a positive function ρ on S^{n−1} let K[ρ]={rw: 0≤r≤ρ(w)}. Fix an integer k>n+3 (as large as we like) and put

 X=H^k, Y=H^{k+γ}, U={ρ∈X: ρ>0, K[ρ] has a boundary of positive curvature}, F(ρ)(ν)=V₁(K[ρ]∩ν^⊥).

H^k⊂C², so U is open in X. For a convex body L in ν^⊥ with C² boundary of positive curvature, V₁(L)=c_n∫h_L(u)du over the unit sphere of ν^⊥, c_n>0. Substituting the Gauss map, du=G dS (G the Gauss curvature of ∂L, n_x the outer normal, dS the area),
V₁(L)=c_n∫_{∂L}⟨x,n_x⟩G dS. Writing this with the radial function we get

 F(ρ)(ν)=∫_{S(ν)}Φ(ν,w,j²ρ(w))dw, (1.1)

Φ a smooth function of ν, w and the 2-jet of ρ at w (only the 2-jet of ρ|_{S(ν)} enters).

If ρ_η=ρ(1+ηg), the points x of ∂L move with velocity g x, and the derivative of h_L(u) is the normal velocity at the point with normal u. Hence

 DF(ρ)[ρg](ν)=∫_{S(ν)}b_ρ(ν,w)g(w)dw, b_ρ=c_n⟨x,n_x⟩G·(dS/dw)>0, x=ρ(w)w. (1.2)

For smooth ρ∈U the weight b_ρ is smooth and positive on {ν⊥w} and even in ν and in w. F commutes with O(n): F(ρ∘A)=F(ρ)∘A.

## 2. Mapping properties

For b(ν,w) let T_bg(ν)=∫_{S(ν)}b(ν,w)g(w)dw, and R=T_1 the Funk transform on S^{n−1}. Its multiplier on spherical harmonics of even degree ℓ is c(−1)^{ℓ/2}Γ((ℓ+1)/2)/Γ((ℓ+n−1)/2), which is nonzero and ≍(1+ℓ)^{−γ}. So R:H^σ→H^{σ+γ}
is an isomorphism for every σ.

**Lemma 2.1.** There is M₀=M₀(n) such that, if b on S^{n−1}×S^{n−1} has continuous derivatives in ν up to order M₀, then ‖T_bg‖_{H^γ}≤C‖b‖_*‖g‖_{L²}, ‖b‖_*=max_{j≤M₀}sup|∇_ν^jb|.

*Proof.* As [GP, Lemma 2.1]: expand b=Σb_{ℓi}(w)Y_{ℓi}(ν), |b_{ℓi}|≤C(1+ℓ)^{−M₀}‖b‖_*. Multiplication by Y_{ℓi} on H^γ has norm at most polynomial in ℓ, the number of i is polynomial in ℓ, and T_bg=ΣY_{ℓi}R(b_{ℓi}g). ∎

**Lemma 2.2.** Let b>0 be smooth on {ν⊥w}, even in ν and in w. Then T_b:H^σ→H^{σ+γ} is Fredholm of index 0 for all σ, and T_bg∈H^{σ+γ} (g∈H^{σ'} for some σ') implies g∈H^σ. The same holds for T_b^t g(w)=∫_{S(w)}b(ν,w)g(ν)dν.

*Proof.* As [GP, Lemma 2.2]; T_b is an elliptic Fourier integral operator with the canonical relation of R (Guillemin; Quinto, Trans. AMS 257 (1980)), so R^{−1}T_b is a pseudodifferential operator of order 0 with principal symbol b(ξ/|ξ|,w)>0 at (w,ξ), joined to 1 by elliptic operators. ∎

**Proposition 2.3.** F:U→Y is C¹ and DF is given by (1.2).

*Proof.* Let L₁,L₂,… be the derivations of functions on S^{n−1} given by a basis of the Lie algebra of O(n). H^{k+γ} is the space of f with L^αf∈H^γ for all words |α|≤k. Let ρ∈U be smooth. For smooth f₁,…,f_j the function (t₁,…,t_j)↦F(ρ+Σt_if_i)(ν) is smooth near 0;
let D^jF(ρ)[f₁,…,f_j](ν) be its mixed derivative at 0, which is symmetric in the f_i. By equivariance F(ρ∘e^{tL})=F(ρ)∘e^{tL}; differentiating repeatedly, L^αF(ρ) is a finite sum of terms

 D^jF(ρ)[L^{α₁}ρ,…,L^{α_j}ρ], |α_i|≥1, Σ|α_i|=|α|≤k. (2.1)

By (1.2), D¹F(ρ)[f]=T_{b_ρ}(f/ρ), and therefore D^jF(ρ)[f₁,…,f_j]=T_{B}f₁, where B=B(ν,w) is the (j−1)-fold derivative of ρ↦b_ρ/ρ in the directions f₂,…,f_j. Here b_ρ(ν,w) is a smooth function of (ν,w,j²ρ(w)): only the derivatives of ρ|_{S(ν)} enter, i.e. the gradient and Hessian of ρ at w
restricted to ν^⊥∩w^⊥, and they depend smoothly on ν; replacing ν by its normalised projection to w^⊥ and multiplying by a cutoff in ν·w, b_ρ extends to a smooth function of (ν,w,j²ρ(w)) on S^{n−1}×S^{n−1}. So B is a smooth function of ν whose ν-derivatives
are continuous functions of (ν,w), of ρ in C² and of f₂,…,f_j in C², multilinear in the latter.

In (2.1) use the symmetry to take for f₁=L^{α₁}ρ a factor of highest order. Then f₁∈L², and for i≥2 |α_i|≤k/2, so f_i∈H^{k/2}⊂C², because k/2−2>(n−1)/2. By Lemma 2.1 each term (2.1) has H^γ-norm bounded in terms of ‖ρ‖_X, and it extends to a continuous map U→H^γ. Since smooth functions are dense and F is continuous into C⁰,
F maps U continuously to Y.

For smooth ρ, f: L^α(DF(ρ)[f]) is a sum of terms D^{j+1}F(ρ)[L^{α₀}f,L^{α₁}ρ,…,L^{α_j}ρ], Σ|α_i|=|α|≤k. Again put the factor of highest order (which may be L^{α₀}f or one of the others) in the undifferentiated slot f₁. All other factors are in C² with norms bounded by ‖ρ‖_X, resp. ‖f‖_X. So DF(ρ) extends to a bounded operator X→Y that depends continuously on ρ∈U
in the operator norm. Integrating along segments, F(ρ+f)−F(ρ)=∫₀¹DF(ρ+tf)[f]dt for small f, first for smooth ρ,f and then by continuity for all; hence F is C¹ with derivative DF. ∎

(The proof uses about V₁ only (1.1), (1.2). It works for V_i, 1≤i≤n−2, with b_ρ=c⟨x,n_x⟩σ_{n−1−i}(κ₁,…,κ_{n−2})dS/dw, σ_j the elementary symmetric function of the principal curvatures of the section.)

## 3. Symmetry classes and parity

Write w=(√(1−t²)w′,t), ν=(√(1−s²)ν′,s), w′,ν′∈S^{n−2}, s,t∈[−1,1]. Let 𝓗_m be the spherical harmonics of degree m on S^{n−2}. Let ρ be smooth, in U, a function of t² only (K[ρ] is a body of revolution about the x_n-axis, symmetric in x_n). Then DF(ρ) commutes with O(n−1)×{±1}, and for m even maps functions g(t)Y(w′), g even, Y∈𝓗_m, to
functions of the same form with the same Y (Section 4 gives the formula). So DF(ρ) acts on the mode-m space {g(t)}⊗𝓗_m as L^{(m)}⊗id.

For even N≥2 write R^{n−1}=R²×R^{n−3}∋(z,q), z complex, and let G_N=D_N×O(n−3), D_N the dihedral group of order 2N generated by z↦e^{2πi/N}z and z↦z̄. Let Γ_N=G_N×{±1} (the last factor acts by x_n↦−x_n) and let X^{Γ_N}, Y^{Γ_N} be the Γ_N-invariant functions in X,Y. As N is even, −I∈Γ_N. F maps U∩X^{Γ_N} to Y^{Γ_N}.

**Lemma 3.1.** For m even dim 𝓗_m^{G_N}=1+⌊m/N⌋; for m odd it is 0.

*Proof.* The G_N-invariant homogeneous polynomials of degree m have the basis |z|^{2i}|q|^{2l}Re z^{jN}, 2i+2l+jN=m (n−3≥1; for n=4, O(1)-invariance means even in q). For fixed j with jN≤m there are (m−jN)/2+1 of them. The Laplacian maps invariant polynomials of degree m onto those of degree m−2. The dimension of the kernel is Σ_{jN≤m}[(m−jN)/2+1]−Σ_{jN≤m−2}[(m−2−jN)/2+1]=#{j≥0: jN≤m}. For m odd there are no invariants. ∎

The functions of X^{Γ_N} are even in t, so X^{Γ_N} is the closure of the sum over even m of {g even}⊗𝓗_m^{G_N}, and on it DF(ρ) is the direct sum of the blocks L^{(m)}, each with multiplicity 1+⌊m/N⌋.

*Parity.* We use the parity p(Λ)∈{±1} of a path of index-0 Fredholm operators with invertible ends (definition and properties in [GP, Section 4]; Fitzpatrick–Pejsachowicz, Trans. AMS 326 (1991)).

**Proposition 3.2** ([GP, Prop. 4.1], whose proof uses only Proposition 2.3 and applies verbatim). Let ρ̃_θ, θ∈[α,β], be a continuous path in U∩X^{Γ_N} such that Λ_θ=DF(ρ̃_θ):X^{Γ_N}→Y^{Γ_N} are Fredholm of index 0, invertible at the ends, with p(Λ)=−1. Then for every δ>0 there are θ and f∈X^{Γ_N}, 0<‖f‖<δ, with F(ρ̃_θ+f)=F(ρ̃_θ−f).

**Proposition 3.3.** Let ρ_θ, θ∈[α,β], be a C^∞-continuous path of smooth functions of t² in U. Suppose DF(ρ_α),DF(ρ_β) are invertible in every even mode m, and the block of mode 4 has parity −1. Then for some even N the path DF(ρ_θ):X^{Γ_N}→Y^{Γ_N} has parity −1, and Theorem 1 holds.

*Proof.* By (1.2) DF(ρ_θ)f=T_{b_θ}(f/ρ_θ), Fredholm of index 0 by Lemma 2.2; since the operator is block diagonal, all but finitely many blocks are invertible, and each block has index 0 (homotopy of the weight to 1). If θ₀ is fixed, DF(ρ_{θ₀}) is an isomorphism on the closed sum of its invertible blocks, and this persists nearby. By compactness there is an even M≥4 such that
all blocks with m>M are invertible for all θ. Let p_m be the parity of the mode-m block; p_m=1 for m>M. The parity on X^{Γ_N} is σ_N=∏_{m even}p_m^{1+⌊m/N⌋}. Suppose σ_N=1 for all even N. For N>M this gives ∏_mp_m=1. Hence ∏_{m≥N}p_m^{⌊m/N⌋}=1 for all even N≥2. If p_m=1 for all m>N, this reads p_N=1.
By descending induction from M, p_N=1 for all even N≥2, contradicting p₄=−1. So σ_N=−1 for some N. Proposition 3.2 gives θ and f≠0 with arbitrarily small norm in H^k⊂C^r (k large) and F(ρ_θ+f)=F(ρ_θ−f). For small f both K[ρ_θ±f] are convex with positive curvature, and they are different. ∎

(The induction replaces the argument of [GP, Prop. 4.2]; it is needed because other modes could change sign as well.)

---

## 4. Mode 4: reduction to a 2×2 determinant

Let b>0 be a smooth even weight depending only on (s²,t²) (so is b_ρ for ρ a function of t²: since n−1≥3, a pair ν⊥w is determined up to O(n−1) by (s,t)). For ν⊥w we have w′·ν′=−st/√((1−s²)(1−t²))=:−C. The slice {w_n=t} of S(ν) is a sphere of dimension n−3 and radius √((1−s²−t²)/(1−s²)); in polar coordinates
on S(ν) with t=√(1−s²)cos α one has dw=(sin α)^{n−3}dα dσ, dα=dt/(√(1−s²) sin α) up to sign. By the Funk–Hecke formula the mean of Y∈𝓗₄ over {w′: w′·ν′=−C} is P₄(C)Y(ν′), where P₄ is the Gegenbauer polynomial for S^{n−2} with P₄(1)=1:

 P₄(r)=[(n+1)(n+3)r⁴−6(n+1)r²+3]/(n(n−2)). (4.1)

Hence T_b(gY)=(𝒯g)(s)Y(ν′), with 𝒯g(s)=2|S^{n−3}|(1−s²)^{−(n−3)/2}∫_0^{√(1−s²)}k(s,t)g(t)dt,

 k(s,t)=b(s,t)e^{γ−1}P₄(C), e=1−s²−t², C²=s²t²/((1−s²)(1−t²)). (4.2)

Let 𝖷={g: g(t)Y∈L²(S^{n−1})}, 𝖸={h: h(s)Y∈H^γ} (g,h even), regarded as functions on (0,1). 𝒯:𝖷→𝖸 is Fredholm of index 0 (Lemma 2.2). Fix **τ₁,τ₂∈(0,1) with τ₁²+τ₂²=1**, and let

 𝖷_e={g∈𝖷: g=0 on (τ₁,1)}, 𝖷_p={g∈𝖷: g=0 on (0,τ₁)}, 𝖸_e={h∈𝖸: h=0 on (τ₂,1)}.

If g∈𝖷_p and s>τ₂, then √(1−s²)<τ₁, so 𝒯g(s)=0. So 𝒯𝖷_p⊂𝖸_e; let 𝒯_pe:𝖷_e→𝖸/𝖸_e be induced by 𝒯, and

 N=ker 𝒯_pe={g∈𝖷_e: ∫_0^{√(1−s²)}k(s,t)g(t)dt=0 for τ₂<s<1}.

**Lemma 4.1.** (i) 𝒯 is injective on 𝖷_p and 𝒯𝖷_p is closed. (ii) 𝒯_pe is surjective. (iii) dim N=2. (iv) dim 𝖸_e/𝒯𝖷_p=2.

*Proof.* (i) If g∈𝖷_p and 𝒯g=0, then with z=1−s², Y=t²: ∫_{τ₁²}^z(z−Y)^{γ−1}b̃(z,Y)G(Y)dY=0 for τ₁²<z<1, where G=g/√Y, b̃ is smooth for τ₁²≤Y≤z<1 and b̃(z,z)>0, since C=1 and P₄=1 at e=0. Let p be the least integer ≥γ. If p>γ convolve with z^{p−γ−1}; the result is the same equation with
γ replaced by the integer p (smooth kernel, diagonal value multiplied by a Beta function). Differentiating p times gives a Volterra equation of the second kind with locally bounded kernel, so G=0. The range is closed because 𝒯 is Fredholm and 𝖷_p is closed.

(ii) The range of 𝒯_pe is the image of 𝒯𝖷, so it is closed of finite codimension. Let λ∈𝖸′ vanish on 𝖸_e and on 𝒯𝖷_e; λ is a distribution supported in {|s|≥τ₂}. 𝒯^tλ∈L² vanishes for |t|<τ₁ because λ𝒯𝖷_e=0, and for |t|>τ₁ because then S(w)⊂{|s|≤√(1−t²)<τ₂}. So 𝒯^tλ=0, λ is smooth by Lemma 2.2, and the argument of (i) for the transposed kernel gives λ=0.

(iii) Join b to 1 by (1−σ)b+σ. The operators 𝒯_pe form a norm-continuous family of surjections of Hilbert spaces, so dim N is constant along the path. Let b=1 and substitute v=t²/(1−t²), ζ=(1−s²)/s². Then e=(ζ−v)/((1+ζ)(1+v)), C²=v/ζ, and with H dv=(1+v)^{1−γ}g dt the equations of N become ∫_0^ζH(v)(ζ−v)^{γ−1}P₄(√(v/ζ))dv=0
for 0<ζ<ζ₀:=(1−τ₂²)/τ₂²; H is integrable on (0,ζ₀) as g∈L²(0,τ₁). Let k₀(u)=u^{γ−1} and 𝐈=integration from 0. As uk₀=γ(1*k₀), we have ζ(B*k₀)=(ΞB)*k₀ with ΞB=vB+γ𝐈B. Multiply the equation by n(n−2)ζ² and use Titchmarsh's theorem (k₀*f=0 on (0,ζ₀) implies f=0):

 (n+1)(n+3)v²H−6(n+1)Ξ(vH)+3Ξ²H=0.

With u=𝐈²H and 𝐈(vH)=v𝐈H−𝐈²H: Ξ(vH)=v²u″+γ(vu′−u), Ξ²H=v²u″+2γvu′+(γ²−γ)u. The coefficients of v²u″, vu′, u are n(n−2), 6γ−6(n+1)γ=−3n(n−2) and 6(n+1)γ+3γ²−3γ=(15/4)n(n−2). So v²u″−3vu′+(15/4)u=0, u∈span(v^{3/2},v^{5/2}), H∈span(v^{−1/2},v^{1/2}). Conversely these H solve the equation, and
the corresponding g are smooth even functions of t on [0,τ₁]. So dim N=2.

(iv) Consider δ:N→𝖸_e/𝒯𝖷_p, g↦𝒯g. By (i) the map ker 𝒯→ker δ, g↦g|_{(0,τ₁)}, is bijective. By (ii) 𝖸=𝖸_e+𝒯𝖷, and 𝖸_e∩𝒯𝖷=𝒯(N+𝖷_p), so coker 𝒯≅coker δ. Hence index δ=index 𝒯=0. ∎

**The determinant.** Let now b=b_θ, θ∈[α,β], be a path of such weights, continuous in C^∞, with

 **b_θ(s,t)=b_*(s,t) independent of θ for t>τ₁.** (4.3)

Then 𝖶:=𝒯_θ𝖷_p does not depend on θ. Let N*={ψ*∈L²(0,τ₂): ∫_0^{√(1−t²)}k_*(s,t)A(s)ψ*(s)ds=0 for τ₁<t<1}, A(s)=(1−s²)^{−(n−3)/2}. Interchanging the roles of s and t and of τ₁,τ₂ (and absorbing A), Lemma 4.1(iii) shows dim N*=2. For g∈𝖷_p, ψ*∈N*, by Fubini ∫_0^{τ₂}ψ*𝒯_θg ds=0. Let ψ*_1,ψ*_2 be a basis of N*. The functionals
ℓ_i(h)=∫_0^{τ₂}ψ*_ih ds are linearly independent on 𝖸_e⊃C_c^∞((0,τ₂)) and vanish on 𝖶, so by (iv) ℓ:𝖸_e/𝖶→R² is an isomorphism. Let ψ_1^θ,ψ_2^θ be a basis of N_θ depending continuously on θ, and

 D_θ=det(ℓ_i(𝒯_θψ_j^θ))_{i,j}. (4.4)

**Proposition 4.2.** 𝒯_θ is invertible iff D_θ≠0. If D_α,D_β≠0, the parity of mode 4 on [α,β] is p₄=sign(D_αD_β).

*Proof.* Let 𝖢 be a complement of 𝖶 in 𝖸_e (dimension 2, independent of θ). By Lemma 4.1(ii) Im 𝒯_θ+𝖢=𝖸. 𝒯_θ^{−1}(𝖢) consists of g=g_e+g_p with g_e∈N_θ, g_p∈𝖷_p and 𝒯_θg_p equal to minus the 𝖶-component of 𝒯_θg_e. So g↦g_e is a bundle isomorphism onto N_θ, and ℓ(𝒯_θg)=ℓ(𝒯_θg_e). In fixed coordinates on 𝖢 (by ℓ) and in the basis ψ_j^θ
the matrix of 𝒯_θ|𝒯_θ^{−1}(𝖢) is (ℓ_i(𝒯_θψ_j^θ)). This gives the claim for the realisation 𝖷→𝖸. The parity of L^{(4)} between the mode-4 parts of H^k and H^{k+γ} is the same: DF(ρ_θ)f=T_{b_θ}(f/ρ_θ), multiplication by 1/ρ_θ is a path of isomorphisms, and one can choose a finite-dimensional V of smooth functions
with Im 𝒯_θ+V=𝖸 for all θ; by Lemma 2.2 𝒯_θ^{−1}(V) consists of smooth functions and is the same in both realisations. ∎

## 5. The bodies and the normal form

### 5.1 The bodies

Let W∈C_c^∞(R) be even, |W|≤½, ∫_0^∞W dz=0, and let g be the even function with g″=W and compact support (g(z)=∫_z^∞(x−z)W(x)dx for z≥0; the condition ∫_0^∞W=0 gives g′(0)=0, so the even extension is smooth). W is fixed in Section 7. Let supp g⊂[−ℓ,ℓ]. For a>2ℓ and θ∈[−1,1] let K_θ=K_{θ,a} be the body of revolution about the x_n-axis
with the profile

 |x′|=r_θ(z), r_θ(z)=√(1−z²/a²)−θa^{−2}g(z), z=x_n∈[−a,a]. (5.1)

For a large, r_θ>0 on (−a,a), and −a²r_θ″=(1−z²/a²)^{−3/2}+θW(z)≥½. K_θ equals the ellipsoid K₀ for |z|≥ℓ. So K_θ is a smooth origin-symmetric convex body with everywhere positive curvature. Its radial function ρ_θ is a smooth function of t² and depends on θ real-analytically (in C^∞), by the implicit function theorem.

Rays: the ray through w=(√(1−t²)w′,t) meets ∂K_θ at height z with z/r_θ(z)=t/√(1−t²). Put **η=t²/(1−t²)=(z/r)²**. As r−zr′>0 (convexity and 0∈int), η↔z² is a smooth change of variables. Planes: ν^⊥, ν=(√(1−s²)ν′,s), is {x′·ν′=−σz}, σ=s/√(1−s²). Put **ζ_o=1/σ²**. The plane contains points of the ray direction t iff η≤ζ_o. We choose

 τ₁²=a²/(1+a²), τ₂²=1/(1+a²): t<τ₁⇔η<a², s>τ₂⇔ζ_o<a². (5.2)

For t≥τ₁ (indeed for η>η_ℓ:=max_θ(ℓ/r_θ(ℓ))², and η_ℓ<a² for a large) the body near the ray is K₀, and b_{ρ}(ν,w) depends only on the 2-jet of ρ at w; so (4.3) holds.

### 5.2 The kernel

Fix the plane and write r=r_θ(z). In ν^⊥ use the coordinates ẑ=z√(1+σ²) and y″∈R^{n−2} (the component of x′ orthogonal to ν′). The section is the body of revolution |y″|=R, R²=r²−σ²z². It has n−3 principal curvatures κ₂=(R√(1+R_ẑ²))^{−1} and one κ₁=−R_ẑẑ(1+R_ẑ²)^{−3/2}. Let Q=R²(1+R_ẑ²)=R²+(rr′−σ²z)²/(1+σ²) (since RR_z=rr′−σ²z). Then
κ₂=Q^{−1/2}, κ₁=−R³R_zz/((1+σ²)Q^{3/2}), and from R³R_zz=R²(rr″+r′²−σ²)−(rr′−σ²z)² one computes −R³R_zz=σ²(r−zr′)²−rr″R². Moreover

 (1+σ²)Q=(1+σ²)(r²−σ²z²)+(rr′−σ²z)²=r²(1+r′²)+σ²(r²−z²−2rr′z). (5.3)

A variation of the boundary points by g(t)Y(w′)x changes the profile at fixed z by δr=(r−zr′)gY. At fixed z the section radius changes by δR=(r/R)δr, so the normal velocity is (r/R)δr/√(1+R_ẑ²); dS=R^{n−3}√(1+R_ẑ²)dẑ dω, ω∈S^{n−3}; and w′·ν′=−σz/r. So by (1.2) and Funk–Hecke the derivative of V₁ in the plane ν is c|S^{n−3}|Y(ν′) times

 2∫_{z>0}K(σ,z)(r−zr′)g dz, K=rR^{n−4}√(1+σ²)κ₁κ₂^{n−3}P₄(σz/r). (5.4)

With ζ_o=1/σ², ζ_oR²=r²(ζ_o−η), and by (5.3) ζ_o(1+σ²)Q=r²(1+r′²)ζ_o+r²−z²−2rr′z=r²(1+r′²)(u_o+δ), where **u_o=ζ_o−η, δ=(r−zr′)²/(r²(1+r′²))** (at ζ_o=η the middle expression is (r−zr′)²). Also σ²(r−zr′)²−rr″R²=ζ_o^{−1}(r−zr′)²(1+𝖭u_o), **𝖭=−r³r″/(r−zr′)²**. So

 K=[(1+σ²)^{(n−1)/2}ζ_o]·[positive smooth function of η]·u_o^{γ−1}(u_o+δ)^{−γ−1}(1+𝖭u_o)P₄(√(η/ζ_o)). (5.5)

This holds for every such body of revolution, with δ and 𝖭 functions of η.

### 5.3 The coordinates y, ζ

Let c=a²−1, **ε=1/c**, and

 Y=η/(a²+η), y=cY; Z_o=ζ_o/(a²+ζ_o), ζ=cZ_o; X=1−Z_o, ξ=cX. (5.6)

η<a²⇔Y<½, ζ_o<a²⇔Z_o<½. Let u=ζ−y=c(Z_o−Y). We have η=a²Y/(1−Y), ζ_o=a²Z_o/(1−Z_o), so

 u_o=a²(Z_o−Y)/((1−Z_o)(1−Y)), C²=η/ζ_o=Y(1−Z_o)/(Z_o(1−Y)). (5.7)

*The ellipsoid.* r²=1−z²/a² gives r²=1/(1+η/a²), rr′=−z/a², r−zr′=1/r, and one finds δ₀=1/((1−Y)(1−a^{−2}cY)), a²𝖭₀=1−Y. Using a²=c+1,

 u_o+δ₀=[a²(Z_o−Y)(1−a^{−2}cY)+(1−Z_o)]/((1−Z_o)(1−Y)(1−a^{−2}cY))=(1+u)/((1−Z_o)(1−a^{−2}cY)), (5.8)

because the bracket equals (1+c(Z_o−Y))(1−Y).

*General θ.* Let d=(1−a^{−2}cY)(δ_θ−δ₀). As 1−Z_o=1−εy−εu, (5.8) gives u_o+δ_θ=(1+u+(1−Z_o)d)/(…)=(1−εd)(u+**δ̂**)/(…), δ̂=(1+d(1−Y))/(1−εd), with the same denominators as in (5.8). Similarly, as (1−Z_o)(1−Y)=(1−Y)²−(1−Y)(Z_o−Y),

 1+𝖭_θu_o=[(1−Z_o)(1−Y)+a²𝖭_θ(Z_o−Y)]/((1−Z_o)(1−Y))=(1−Y)(1+ε**m**u)/(1−Z_o), m=(a²𝖭_θ−(1−Y))/(1−Y)². (5.9)

Let k_δ(u)=u^{γ−1}(u+δ)^{−γ−1}, k=k₁. The powers of 1−Z_o in (5.5) combine to (1−Z_o)^{−(γ−1)+(γ+1)−1}=1−Z_o=X, and ζ_oX=a²(1−X). Since σ²=X/(a²(1−X)), we obtain: *K=A₁(s)·A₂·δ̂^{γ+1}k_{δ̂}(u)(1+εmu)P₄(C), with A₁>0 smooth in s²∈[0,1), and A₂=A₂(θ,y)>0 smooth in Y∈[0,½]* (for θ=0 or η>η_ℓ: in Y∈[0,1)). So for g∈𝖷_e, if we define

 h(y)dy=A₂·(r−zr′)g dz, i.e. h(y)=y^{−1/2}·(positive smooth function of Y, depending continuously on θ)·g, (5.10)

then, up to a positive constant,

 𝒯_θg(s)=Ã₁(s)∫𝒦_θ(ζ,y)h(y)dy, 𝒦_θ(ζ,y)=δ̂(y)^{γ+1}k_{δ̂(y)}(ζ−y)(1+εm(y)(ζ−y))P₄(C), y<ζ, C²=y(1−εζ)/(ζ(1−εy)), (5.11)

Ã₁>0 on [0,1) smooth. g∈L²(0,τ₁) corresponds to ∫_0^{c/2}h²√y dy<∞; then h∈L¹(0,c/2).

*Size of δ̂−1 and m.* On the support, η≤η_ℓ. z=√η·S(η,ε,θ) with S>0 smooth up to ε=0 (a^{−2}=ε/(1+ε), and at ε=0 r=1, S=1). r_θ−r₀ and its derivatives are O(ε), so δ_θ−δ₀=ε·(smooth in (η,ε,θ), up to ε=0). Hence

 δ̂=1+ε·O(1), m=O(1), both ≡(1,0) for y≥y_ℓ (y_ℓ independent of ε,θ), continuous in (y,θ,ε) up to ε=0, and **m→θW(√y) as ε→0** uniformly, (5.12)

because a²𝖭_θ=−a²r³r″/(r−zr′)²→1+θW(z), z→√y.

*Equations of N_θ and N*.* By (5.11), N_θ is identified by (5.10) with the space 𝒮_θ^ε of all h on (0,c/2) with ∫h²√y<∞ and

 ∫_0^ζ𝒦_θ(ζ,y)h(y)dy=0 for 0<ζ<c/2. (5.13)

For N* the points have t>τ₁, i.e. Y>½, where the body is K₀ and K=A₁(s)A₂k(c(1−X−Y))P₄(C), C²=XY/((1−X)(1−Y)). This is symmetric in X,Y. With h*(ξ)dξ=Ã₁(s)ψ*(s)ds and ζ′=c(1−Y)∈(0,c/2) the equation of N* is ∫_0^{ζ′}k(ζ′−ξ)P₄(C)h*(ξ)dξ=0, C²=ξ(1−εζ′)/(ζ′(1−εξ)): it is (5.13) with θ=0. So **N* is identified with 𝒮_0^ε**, and

 ℓ_i(𝒯_θψ_j)=const·∫_0^{c/2}∫_0^{c/2}h_i^*(ξ)𝒦_θ(c−ξ,y)h_j(y)dy dξ. (5.14)

---

## 6. The equation of N_θ as an equation of the second kind

All constants C are uniform in θ∈[−1,1] and 0<ε≤ε₀; they may depend on n and W. ^ is the Laplace transform, * convolution on (0,∞). k(u)=u^{γ−1}(1+u)^{−γ−1}, so ∫_0^∞k=1/γ.

### 6.1 The function 𝔢

**Lemma 6.1.** There is a function 𝔢∈C^∞[0,∞) with 𝔢̂=E:=−k̂′/k̂ and
 (a) uk=k*𝔢, u²k=k*𝔢₂, u³k=k*𝔢₃, where **𝔢₂=γ−𝔢**, 𝔢₃=𝔢−γ+γ(1*𝔢)+γw;
 (b) (1+w)𝔢+𝔢*𝔢=γ; in particular 𝔢(0)=γ, 𝔢′(0)=−γ(γ+1);
 (c) |𝔢(w)|≤C/(1+w), |𝔢′(w)|≤C(1+log(1+w))/(1+w)²; |E(P)|≤C(1+log(1/P)) for 0<P≤1.
 Consequently |𝔢₂|≤C min(w,1), |𝔢₃|≤C min(w²,w).

*Proof.* k̂(P)=Γ(γ)U(γ,0,P) (DLMF 13.4.4), so Kummer's equation gives

 P k̂″=P k̂′+γk̂. (6.1)

*k̂ has no zero in Re P≥0.* k̂(0)=1/γ. Let P₀≠0, Re P₀≥0, k̂(P₀)=0. v(P)=e^{−P/2}k̂(P) satisfies v″=(¼+γ/P)v. Put v(τ)=v(P₀τ), τ≥1: v_ττ=P₀²(¼+γ/(P₀τ))v, v(1)=0. Multiply by v̄/P₀ and integrate over [1,T]:
 (Re P₀/|P₀|²)∫_1^T|v_τ|²dτ+∫_1^T(¼Re P₀+γ/τ)|v|²dτ=Re[P₀^{−1}v̄v_τ](T). As k̂(P)=O(|P|^{−γ}), k̂′(P)=O(|P|^{−γ−1}) in Re P≥0 (DLMF 13.7.3), the right side tends to 0. So v=0 on the ray and k̂≡0, a contradiction.

*𝔢 is in L².* In Re P≥0: U(α,β,P)=P^{−α}(1+O(1/|P|)) and U′(α,β,·)=−αU(α+1,β+1,·) give E(P)=γ/P+O(|P|^{−2}) as |P|→∞. For |P|≤1, |k̂′(P)|=|∫uke^{−Pu}du|≤C(1+log(1/|P|)) (for u>1/|P| integrate by parts), and k̂ is continuous and nonzero, so |E|≤C(1+log(1/|P|)).
Hence E is holomorphic in Re P>0 with sup_{x>0}∫|E(x+iω)|²dω<∞, and by Paley–Wiener E=𝔢̂ with 𝔢∈L²(0,∞) (real, as E is real on the real axis).

*(a), (b).* uk has transform −k̂′=k̂E. By (6.1) k̂″/k̂=−E+γ/P, the transform of γ−𝔢; differentiating (6.1), −k̂‴/k̂=E−γ/P+γE/P+γ/P². This is (a). Also E′=−k̂″/k̂+E²=E−γ/P+E²; as E′ is the transform of −w𝔢, this is (b), a.e. Since 𝔢∈L², 𝔢*𝔢 is continuous and |𝔢*𝔢|≤‖𝔢‖²_{L²}. So (b) gives |𝔢|≤C/(1+w)
and that 𝔢 is continuous after correction on a null set; if 𝔢∈C^j[0,∞) then 𝔢*𝔢∈C^{j+1}, so 𝔢∈C^∞. The values at 0 follow (differentiate (b): 𝔢′(0)+𝔢(0)+𝔢(0)²=0).

*(c).* Differentiating (b): (1+w)𝔢′=−(1+γ)𝔢−𝔢′*𝔢. The transform of 𝔢′ is PE−γ, which is O(1/|P|) at ∞ and bounded near 0, so 𝔢′∈L², 𝔢′*𝔢 is bounded and |𝔢′|≤C/(1+w). Then |𝔢′*𝔢|≤C∫_0^w dx/((1+x)(1+w−x))≤C(1+log(1+w))/(1+w), which gives the second bound. The bounds for 𝔢₂,𝔢₃ follow from (c) and the values at 0 (𝔢₃(0)=0, 𝔢₃′(0)=−γ(γ+1)+γ²+γ=0). ∎

For δ near 1 recall k_δ(u)=u^{γ−1}(u+δ)^{−γ−1}=δ^{−2}k(u/δ).

**Lemma 6.2.** For |δ−1|≤½: δ^{γ+1}k_δ=k+k*𝔪_δ and u^jk_δ=k_δ*𝔢_j^δ (j=1,2,3; 𝔢₁=𝔢), 𝔢_j^δ(w)=δ^{j−1}𝔢_j(w/δ), where 𝔪_δ is continuous on [0,∞) with ‖𝔪_δ‖_{L¹}+‖𝔪_δ‖_∞≤C|δ−1|, and
 |𝔢₁^δ−𝔢₁|≤C|δ−1|min(w,1), |𝔢₂^δ−𝔢₂|≤C|δ−1|min(w²,1). All depend continuously on δ in the corresponding norms.

*Proof.* k̂_δ(P)=δ^{−1}k̂(δP); the second identity is Lemma 6.1(a) after scaling. The transform of δ^{γ+1}k_δ is δ^γk̂(δP), and d/dδ log(δ^γk̂(δP))=γ/δ−PE(δP)=−δ^{−1}(𝔢′)^(δP)=−δ^{−2}[𝔢′(·/δ)]^(P), because (𝔢′)^(P)=PE(P)−γ. So δ^γk̂(δP)/k̂(P)=exp(−𝔫̂), 𝔫(w)=∫_1^δs^{−2}𝔢′(w/s)ds, and by Lemma 6.1(c) 𝔫 has L¹- and L^∞-norm
≤C|δ−1|. Thus 𝔪_δ=Σ_{j≥1}(−1)^j𝔫^{*j}/j! with |𝔫^{*j}|≤‖𝔫‖_∞‖𝔫‖₁^{j−1}. The derivative of 𝔢(w/δ) in δ is −δ^{−2}w𝔢′(w/δ)=O(min(w,1)); that of δ𝔢₂(w/δ) is φ−xφ′ at x=w/δ, φ=𝔢₂, which is O(min(x²,1)). ∎

### 6.2 The equation

**Proposition 6.3.** Let h∈L¹(0,Z′) for all Z′<c/2. Then (5.13) is equivalent to

 **y²h(y)=∫_0^y𝓛_θ(y,x)h(x)dx, 𝓛_θ(y,x)=𝔢(y−x)[a₁(εx)x+a₂(εx)]−γa₂(εx)+𝒱_θ(y−x,x)** (a.e. y∈(0,c/2)), (6.2)

 a₁(Y)=3/γ+((n+1)/γ)V, a₂(Y)=κ+(6(n+1)/(n(n−2)))V+((n+1)(n+3)/(n(n−2)))V², V=Y/(1−Y)∈[0,1]. (6.3)

𝒱_θ is continuous in (w,x,θ,ε), 𝒱₀=0, 𝒱_θ(w,x)=0 for x≥y_ℓ, |𝒱_θ(w,x)|≤Cε(1+w), and |𝒱_θ(w,x)|≤Cε(x+w)² for w≤1.

*Proof.* Put ζ=x+u. Then (1−εζ)/(1−εx)=1−ε′u with ε′=ε/(1−εx), and (4.1) with C²=x(1−ε′u)/(x+u) gives by expansion the exact identity ζ²P₄(C)=x²−a₁xu+a₂u² with (6.3) (the constant term is x² since P₄(1)=1). Multiply (5.13) by ζ². With δ=δ̂(x), m=m(x) the kernel becomes
δ^{γ+1}k_δ(u)(1+εmu)(x²−a₁xu+a₂u²), which by Lemma 6.2 equals k*{x²·δ_{0}+𝔅(·,x)} evaluated at u, δ_0 the Dirac measure, and

 𝔅=x²𝔪_δ+(−a₁x+εmx²)(𝔢₁^δ+𝔪_δ*𝔢₁^δ)+(a₂−εma₁x)(𝔢₂^δ+𝔪_δ*𝔢₂^δ)+εma₂(𝔢₃^δ+𝔪_δ*𝔢₃^δ).

By Fubini, (5.13) says k*[y²h(y)+∫_0^y𝔅(y−x,x)h(x)dx]=0 on (0,c/2), and by Titchmarsh's theorem the bracket vanishes a.e. Put 𝒱=−𝔅−a₁x𝔢+a₂𝔢₂; this and 𝔢₂=γ−𝔢 give (6.2). By (5.12) δ−1=O(ε), m=O(1), both trivial for x≥y_ℓ; the bounds for 𝒱 follow from Lemmas 6.1 and 6.2 term by term
(e.g. |𝔪_δ*𝔢₂^δ|≤Cε min(w²,1), |εma₂𝔢₃^δ|≤Cε min(w²,w)). ∎

For ε=0 (then c/2=∞, a₁=3/γ, a₂=κ, 𝒱=0) we get the *model equation*, independent of θ:

 y²h(y)=∫_0^y𝔢(y−x)(3x/γ+κ)h(x)dx−γκ∫_0^yh(x)dx, y>0. (6.4)

### 6.3 Solutions and their decay

**Lemma 6.4.** If ε₀ is small, then for each (θ,ε)∈[−1,1]×[0,ε₀] there is a linear injective map 𝐚↦h=h^{θ,ε}[𝐚] from R² to solutions of (6.2) on (0,c/2) with

 |h(y)|≤C|𝐚|y^{−1/2}(1+y)^{−3/2}. (6.5)

For fixed Y₂, h depends continuously on (θ,ε) in the norm sup_{(0,Y₂]}y^{1/2}|·|. For ε>0 its range is 𝒮_θ^ε.

*Proof.* *Small y.* Since γ·a₁(0)=3 and κγ(γ+1)=3/4, Lemma 6.1(b) and Proposition 6.3 give 𝓛_θ(y,x)=3x−¾(y−x)+𝓡(y,x), |𝓡|≤Cy² for 0<x<y≤1, 𝓡/y² continuous in the parameters uniformly in x,y. With u=𝐈²h, (6.2) reads

 y²u″−3yu′+(15/4)u=f, f(y)=∫_0^y𝓡(y,x)h(x)dx (y≤1). (6.6)

The homogeneous solutions are y^{3/2},y^{5/2}. Let y₀∈(0,1]. For f with |f|≤By^{5/2} put (𝒢f)(y)=−y^{5/2}∫_y^{y₀}f(x)x^{−7/2}dx−y^{3/2}∫_0^yf(x)x^{−5/2}dx, a solution of y²u″−3yu′+(15/4)u=f with |𝒢f|+|y(𝒢f)′|≤CBy^{5/2}(1+log(y₀/y)), so |(𝒢f)″|≤CBy^{1/2}(1+log(y₀/y)). Note (𝒢f)(0)=(𝒢f)′(0)=0, so 𝒢f=𝐈²(𝒢f)″.
On the space of h with ‖h‖=sup_{(0,y₀]}y^{1/2}|h|<∞ we have |f|≤Cy²·y^{1/2}‖h‖, and h↦(𝒢f)″ has norm ≤C sup_y y(1+log(y₀/y))≤Cy₀≤½ for y₀ small. So for 𝐚=(𝐚₁,𝐚₂) there is a unique h with h=𝐚₁y^{−1/2}+𝐚₂y^{1/2}+(𝒢f)″; it solves (6.2) on (0,y₀], is linear in 𝐚 and continuous in the parameters, and h=0 implies 𝐚=0.

*Middle.* On [y₀,Y₁] (6.2) is a Volterra equation of the second kind with bounded kernel; h extends uniquely, with the stated continuity.

*Large y.* For x≥y_ℓ, |𝓛_θ(y,x)|≤C(1+x)/(1+y−x)+C. Let Y₁≥max(y_ℓ,1). On (Y₁,c/2) solve h(y)=y^{−2}∫_{Y₁}^y𝓛_θh+y^{−2}∫_0^{Y₁}𝓛_θh by contraction in the norm sup y²|h|. The norm of the operator is at most sup_y C∫_{Y₁}^y[x^{−1}(1+y−x)^{−1}+x^{−2}]dx≤C(1+log Y₁)/Y₁≤½ for Y₁ large
(use x^{−1}(1+y−x)^{−1}=(1+y)^{−1}(x^{−1}+(1+y−x)^{−1})). In the last term |𝓛_θ|≤C(Y₁)+Cε(1+y)≤C(Y₁), as εy≤½; so it is ≤C(Y₁)|𝐚|y^{−2}. This gives (6.5) and, on bounded sets, the continuity.

*Last statement.* By (6.5) ∫h²√y<∞, so the range is a 2-dimensional subspace of 𝒮_θ^ε, and dim 𝒮_θ^ε=dim N_θ=2 by Lemma 4.1. ∎

**Lemma 6.5.** Let θ=0, h as in Lemma 6.4 with |𝐚|≤1 and I=∫_0^{c/2}h dy. For 2≤y<c/2: |h(y)|≤C[y^{−2}|I|+y^{−3}(1+log y)+εy^{−2}log(1+y)].

*Proof.* 𝒱₀=0, so y²h(y)=−γ∫_0^ya₂(εx)h dx+∫_0^y𝔢(y−x)(a₁x+a₂)h dx. By (6.5) the last integral is ≤C∫_0^y(1+y−x)^{−1}x^{−1/2}(1+x)^{−1/2}dx≤C(1+log y)/y. As |a₂(εx)−κ|≤Cεx, the first term is −γκ∫_0^yh dx+O(ε log(1+y)), and ∫_0^yh=I+O(1/y). ∎

In particular, a model solution with ∫_0^∞h=0 satisfies |h|≤Cy^{−3}(1+log y) for y≥2, so yh is integrable.

**Lemma 6.6 (nondegeneracy).** A model solution h (ε=0, from Lemma 6.4) with ∫_0^∞h dy=0 and ∫_0^∞yh dy=0 vanishes.

*Proof.* The Laplace transform of (6.4) is ĥ″=−(3/γ)Eĥ′+κEĥ−γκĥ/P, P>0. As h,yh∈L¹, ĥ∈C¹[0,∞), ĥ(0)=0, ĥ′(0)=0. Let 𝐦(P)=sup_{(0,P]}|ĥ′|, so |ĥ(σ)|≤σ𝐦(P) for σ≤P. By Lemma 6.1(c), |ĥ″(σ)|≤C(1+log(1/σ))𝐦(P) for σ≤P≤1, hence 𝐦(P)≤C𝐦(P)∫_0^P(1+log(1/σ))dσ. So 𝐦=0 near 0, and ĥ≡0 by uniqueness for the linear equation, regular on P>0. ∎

On the 2-dimensional space of model solutions I(h)=∫h is therefore not identically zero (otherwise ∫yh would be defined on the whole space and have a nonzero kernel), and ∫yh≠0 on ker I∖{0}. **Fix the basis h_1,h_2 of model solutions with**

 ∫_0^∞h_1=1; ∫_0^∞h_2=0, ∫_0^∞yh_2=1, (6.7)

and let 𝐚_1,𝐚_2∈R² be their parameters in Lemma 6.4.

---

## 7. The sign change

**Choice of W.** Let G_j=∫_0^∞W(√y)h_j(y)dy. We choose W as in 5.1 with **G₂≠0**. This is possible: G₂=∫_0^∞W(z)·2zh_2(z²)dz; if this vanished for all even W∈C_c^∞ with ∫_0^∞W=0, then zh_2(z²) would be constant on (0,∞), i.e. h_2=const·y^{−1/2}, which contradicts (6.5) unless h_2=0. Scaling gives |W|≤½. (h_2 does not depend on W: (6.4) contains no W.)

**Proposition 7.1.** There is a₀ such that for a≥a₀ and ½≤|θ|≤1 the determinant D_θ (for a basis of N_θ continuous in θ∈[−1,1] and a fixed basis of N*) is nonzero, and D_θ, D_{−θ′} have opposite signs for all θ,θ′∈[½,1].

*Proof.* As basis of 𝒮_θ^ε take h_j^θ=h^{θ,ε}[𝐚_j], j=1,2 (continuous in θ by Lemma 6.4), and as basis of N*≅𝒮_0^ε take h_i^*=h^{0,ε}[𝐚_i]. By (5.14), up to positive factors, D_θ=det Δ_{ij},

 Δ_{ij}=∫_0^{c/2}∫_0^{c/2}h_i^*(ξ)Q_θ(εξ,y)h_j^θ(y)dy dξ, Q_θ(X,y)=c²𝒦_θ(c(1−X),y). (7.1)

With Y=εy, e=1−X−Y, u=ce (Q_θ=0 if e≤0), (5.11) gives

 Q_θ=e^{γ−1}(ε+e)^{−γ−1}Π_θ(1+m_θ(y)e)P₄(C), Π_θ=[δ̂(1+u)/(δ̂+u)]^{γ+1}, C²=XY/((1−X)(1−Y)). (7.2)

Π_θ=1, m_θ=0 for y≥y_ℓ, and Π_θ=1+O(ε). Let 𝐐₁={X,Y∈[0,½], e≥¼}, 𝐐₂={X,Y∈[0,½], 0<e<¼}. On 𝐐₁ also |∂_XΠ_θ|≤C|δ̂−1|c u^{−2}≤Cε². On 𝐐₂, |Q_θ|≤C(ε+e)^{−2} as γ≥1, and X,Y≥¼.

*Decomposition.* Let β(X)=Q₀(X,0)/Q₀(0,0)=(1−X)^{γ−1}(1+ε)^{γ+1}(1+ε−X)^{−γ−1}, bounded with bounded derivative on [0,½], and write on the square

 Q_θ(X,y)=β(X)Q_θ(0,y)+X q_θ(X,y). (7.3)

For ε→0, Q₀(0,0)→P₄(0)=κ and by (5.12)

 Q_θ(0,y)→κ(1+θW(√y)) for fixed y, |Q_θ(0,y)|≤C. (7.4)

On 𝐐₁: if y≥y_ℓ, then Q_θ=Q₀ is smooth in (X,Y) uniformly in ε, and (7.3) vanishes for X=0 and for Y=0, so |q_θ|≤CY. If y≤y_ℓ, then Y=O(ε), Q₀(X,Y)=β(X)Q₀(0,Y)+O(XY), and by (7.2)

 q_θ=β(X)Q₀(0,Y)·[Π_θ(X,y)(1+m(1−X−Y))−Π_θ(0,y)(1+m(1−Y))]/X+O(Y)=−κβ(X)θW(√y)+o(1), (7.5)

uniformly in X≤½, θ. So |q_θ|≤C(Y+1_{y≤y_ℓ}) on 𝐐₁. On 𝐐₂, |Xq_θ|≤C(ε+e)^{−2}. (ε+e<2.)

*Normalisation of the second row.* Let 𝐣(h)=∫_0^{c/2}β(εξ)h(ξ)dξ. By (6.5), Lemma 6.4 and dominated convergence 𝐣(h_1^*)→1, 𝐣(h_2^*)→0. Let ĥ=h_2^*−(𝐣(h_2^*)/𝐣(h_1^*))h_1^*, so 𝐣(ĥ)=0; replacing h_2^* by ĥ does not change det Δ. As β(εξ)=1+O(εξ), |∫_0^{c/2}ĥ|≤Cε∫ξ|ĥ|≤Cε log(1/ε), and Lemma 6.5 gives

 |ĥ(ξ)|≤C[ξ^{−3}(1+log ξ)+ε log(1/ε)ξ^{−2}], 2≤ξ<c/2. (7.6)

So ∫_{ξ>Y₂}ξ|ĥ|dξ≤C[(1+log Y₂)/Y₂+ε log²(1/ε)]; with local uniform convergence ĥ→h_2 this gives ∫_0^{c/2}ξβ(εξ)ĥ dξ→∫_0^∞ξh_2dξ=1, and ∫ξ|ĥ|≤C.

*First row.* By (7.3) and Fubini Δ_{1j}=𝐣(h_1^*)∫_0^{c/2}Q_θ(0,y)h_j^θdy+Err. On 𝐐₁, |Err|≤ε∬ξ|h_1^*|·C(εy+1_{y≤y_ℓ})|h_j^θ|≤Cε log(1/ε). On 𝐐₂, |h_1^*|,|h_j^θ|≤Cε² and dξdy=ε^{−2}dXdY, ∬_{𝐐₂}(ε+e)^{−2}dXdY≤C∫_0^{1/4}e(ε+e)^{−2}de≤C log(1/ε), so the contribution is ≤Cε² log(1/ε). By (7.4), (6.5) and dominated convergence

 Δ_{1j}=κ(I_j+θG_j)+o(1), I_1=1, I_2=0.

*Second row (with ĥ).* The product term in (7.3) gives 𝐣(ĥ)·(…)=0. On 𝐐₁ the rest is ε∬ξĥ(ξ)q_θ(εξ,y)h_j^θ(y)dy dξ; the part y>y_ℓ is ≤Cε·∫ξ|ĥ|·ε∫y|h_j^θ|≤Cε² log(1/ε), and for y≤y_ℓ (then e≥¼ automatically for ε small, because X≤½) (7.5) gives −εκθG_j∫ξβĥ dξ+o(ε)=−εκθG_j+o(ε).
On 𝐐₂, |ĥ|≤Cε³log(1/ε), |h_j^θ|≤Cε², so the contribution is ≤Cε³ log²(1/ε). Hence Δ_{2j}=−εκθG_j+o(ε).

All o(·) are uniform in θ∈[−1,1]. Therefore

 **D_θ=(positive factor)·κ²ε·{(1+θG_1)(−θG_2)−θG_2·(−θG_1)+o(1)}=(positive factor)·κ²ε·{−θG_2+o(1)}.** (7.8)

As G₂≠0, for a large D_θ has the sign of −θG₂ for ½≤|θ|≤1. ∎

**Proof of Theorem 1.** In a fixed even mode m the operators DF(ρ)[ρ·] for the ellipsoids K_{0,a}, a∈[1,∞), have weights depending real-analytically on a, so by Lemma 2.1 they form a norm-analytic family of Fredholm operators of index 0. At a=1 the operator is a positive multiple of R, invertible. So the exceptional a are discrete for each m, and for all a outside a countable
set the ellipsoid operator is invertible in all even modes. Fix such an a≥a₀. The weights b_θ of K_θ=K_{θ,a} depend real-analytically on θ in a neighbourhood of [−1,1]. **[This sentence is false as written; the choice of the end points is repaired in "Remarks added after the review" below, and the repair is to be read as part of this proof.]** As in the proof of Proposition 3.3 there is M such that the blocks m>M are invertible for all θ∈[−1,1]; for each even m≤M the block is invertible at θ=0, so for all but finitely many θ∈[−1,1].
Choose θ₊∈[½,1], θ₋∈[−1,−½] at which all even modes are invertible. By Propositions 4.2 and 7.1 the parity of mode 4 on [θ₋,θ₊] is sign(D_{θ₋}D_{θ₊})=−1. Proposition 3.3 gives Theorem 1. ∎

## 8. Non-congruent pairs (Theorem 2)

Let a,θ_±,N be as above, with parity −1 on X^{Γ_N} along [θ₋,θ₊]. On S^{n−2}∋w′=(z,q) let E(w′)=|z|²+½Re z^N (N even).

*The stabiliser of E in O(n−1) is G_N.* E is G_N-invariant. If N≥4: E≤|z|²+½|z|^N≤3/2 with equality iff |z|=1, z^N=1. So the stabiliser preserves the set of these N points, which spans R²×0 and is a regular N-gon; so it preserves R²×R^{n−3} and acts on R² by an element of D_N. If N=2: E=(3/2)z₁²+½z₂² is a quadratic form on R^{n−1} with eigenvalues 3/2, ½, 0,…,0, and its stabiliser is {±1}²×O(n−3)=G_2.

Let η=τη₀(t)E(w′), η₀∈C_c^∞((−1,1)) even, η₀≢0, τ>0 small, and ρ̃_θ=ρ_θ+η∈X^{Γ_N}. For τ small K[ρ̃_θ] is convex with positive curvature, and by homotopy invariance (ρ_θ+ση, 0≤σ≤1; the end operators stay invertible) DF(ρ̃_θ) is a path of index-0 Fredholm operators on X^{Γ_N}, invertible at the ends, with parity −1.

*The symmetry group of K[ρ̃_θ] is Γ_N for every θ.* For a large and τ small, max ρ̃_θ is attained only at ±e_n: near ±e_n the body is the ellipsoid, and |x|²=r_θ²+z² is elsewhere smaller. So a symmetry A∈O(n) preserves {±e_n}, A=(A′,±1), and since ρ̃_θ is even in t, A′ is a symmetry. As ρ̃_θ(t,w′)=ρ_θ(t)+τη₀(t)E(w′), A′ stabilises E, so A′∈G_N.

Let θ_i, f_i→0, f_i≠0 in X^{Γ_N} be given by Proposition 3.2 for the path ρ̃_θ, K_±^i=K[ρ̃_{θ_i}±f_i], and pass to a subsequence with θ_i→θ_∗. Suppose K_−^i is congruent to K_+^i for infinitely many i. Both are centred at 0, so K_−^i=O_iK_+^i with O_i∈O(n); pass to O_i→O. Then O is a symmetry of K[ρ̃_{θ_∗}], so O∈Γ_N, which is contained in the symmetry group of K_+^i. Replacing O_i by O_iO^{−1} we may assume O_i→I.
The symmetry groups of K_±^i contain Γ_N; for large i they lie in any given neighbourhood of the symmetry group Γ_N of the limit body, hence are conjugate to subgroups of Γ_N (Montgomery–Zippin). A compact group containing Γ_N and conjugate to a subgroup of Γ_N equals Γ_N (same dimension and number of components). So O_i normalises Γ_N. Γ_N acts on Rⁿ=R²⊕R^{n−3}⊕R (for N=2: R⊕R⊕R^{n−3}⊕R) by pairwise inequivalent
irreducible representations. The element O_i, close to I, therefore maps each summand to itself. On the one-dimensional summands it is 1; on R² (N≥4) it lies in the normaliser of D_N in O(2), which is finite, so it is 1; on R^{n−3} it is some element of O(n−3). So O_i∈Γ_N for large i, K_−^i=O_iK_+^i=K_+^i, contradicting f_i≠0. ∎

---

## 9. The other versions

**9.1 One body a ball (V2).** For 1≤i≤n−2 let F_i(ρ)(ν)=V_i(K[ρ]∩ν^⊥).

> **Proposition 9.1.** Let n≥3, 1≤i≤n−2. There is δ>0 such that ρ₁,ρ₂∈X, ‖ρ_j−1‖_X<δ, F_i(ρ₁)=F_i(ρ₂) imply ρ₁=ρ₂. In particular an origin-symmetric body that is H^k-close to the unit ball B and has V_i(K∩H)=V_i(B∩H) for all central hyperplanes H is B.

*Proof.* By the remark after Proposition 2.3 F_i:U→Y is C¹, and DF_i(1)=c·R with c>0 (all principal curvatures of the sections of B are 1). R:X→Y is an isomorphism, so the inverse function theorem applies. ∎

So the method, which needs a singular linearisation, cannot produce a pair near the ball, and it says nothing about convex bodies far from the ball. Known on (V2), i=k−1: the infinitesimal version and rigidity under one-parameter analytic symmetric deformations of the ball (Rusu 2008); uniqueness for bodies of revolution
in R³ with C¹ radial functions (Howard–Nazarov–Ryabogin–Zvavitch, as reported in Gardner's update; we have not seen the text); uniqueness among polytopes (Yaskin 2010), which does not include the ball. The question for a general convex body and the ball remains open, for i=1 too.

**9.2 Hyperplane sections, 2≤i≤n−2.** Sections 1–4 carry over with b_ρ=c⟨x,n⟩σ_{n−1−i}(κ)dS/dw, so a counterexample would follow from *one path of bodies of revolution along which the parity of some even mode is −1*. We did not find one. What changes: with j=n−1−i the kernel (5.5) is, up to positive factors in ζ_o and in η,
u_o^{γ−1}(u_o+δ)^{−(j+2)/2}·[C(n−3,j)·c₁(η)(u_o+δ)+C(n−3,j−1)·c₂(η)(1+𝖭u_o)], c₁,c₂>0. For i≥2 the first binomial coefficient is not 0, and the kernel decays only like u_o^{(i−3)/2}, which is not integrable at ∞ (for i=1 and long bodies: u_o^{−2}). So for long bodies the functional ∫h and the expansion of Section 7 have no analogue. *Heuristic and numerical observations, not proved:*
in the limit a→∞ the mode-m equation tends to a multiplicative convolution that does not depend on the shape, and its determinant has the sign it has for the ball; for ellipsoids of revolution and random bodies of revolution (4≤n≤6, and a few with n=12) no numerically converged sign change was found in modes 3–9. Several apparent sign changes seen on the way were artefacts of truncation or of a wrong orientation of the kernels' bases.
This is no evidence for uniqueness either.

**9.3 Sections of dimension k≤n−2.** The data live on Gr_k(Rⁿ), of dimension k(n−k)>n−1. The linearisation at a smooth body maps functions on S^{n−1} to functions on a manifold of larger dimension; its range has infinite codimension, so it is not a Fredholm operator of index 0 and the Lyapunov–Schmidt/degree argument has no starting point. Theorem 1 gives nothing here: equality of V₁ for all
(n−1)-dimensional central sections does not imply it for the lower-dimensional ones.

**9.4 Lifting from R³.** We found no lifting of a pair from R³. For example, let K±⊂R³ be a pair for (V0) and consider K±×[−1,1]⊂R⁴. The hyperplane with normal (cos β·ν, sin β), 0<β<π/2, meets it in a body whose projection to R³ is the slab section {x∈K±: |⟨x,ν⟩|≤tan β}, and the section is its image under a stretching by 1/cos β in direction ν. Its intrinsic volumes depend on K± near ν^⊥, not
only on K±∩ν^⊥, so (V0) does not give equality. (We do not prove that equality fails.) Theorem 1 is proved directly in Rⁿ instead.

**9.5 Projections (V3).** Alexandrov's projection theorem: V_i of all k-dimensional projections (1≤i≤k≤n−1) determines an origin-symmetric convex body. Nothing is open there.

**9.6 Starlike bodies.** Gardner's second sentence asks for star bodies *if* the answer is positive. The bodies in Theorem 1 are convex, hence star bodies; for i=1 the statement for a class of star bodies containing the C^r convex bodies is therefore false as well.

## 10. Checks, weak points, literature

**Steps most likely to be wrong** (to be read first by a referee).
1. Section 4, Lemma 4.1 and Proposition 4.2 (the reduction and the claim p₄=sign(D_αD_β)), together with the multiplicity argument of Proposition 3.3.
2. The normal form (5.5)–(5.12), in particular that the perturbation of size a^{−2} of the profile changes the kernel by a relative amount of order 1 near the equator for the planes with X≤½ (steep planes) and only by O(ε) for ζ=O(1); this is what makes D_θ of order ε instead of ε².
3. The uniform integrability of ξĥ (7.6), which rests on the exact formula 𝔢₂=γ−𝔢 (Lemma 6.1) and Lemma 6.5.
4. Proposition 2.3 (loss of derivatives), and the standard results quoted: ellipticity and index of T_b (Lemma 2.2), properties of the parity, Montgomery–Zippin.

**What was checked.**
* By computer algebra: the curvature formula and (5.3) symbolically; the identities (5.8), (5.9), the values of δ₀, 𝖭₀ and δ̂ at rational test points; ζ²P₄(C)=x²−a₁xu+a₂u² with (6.3) and κγ(γ+1)=3/4 symbolically in n.
* Kernel (5.4) with P₄ replaced by 1 and g=1 (a dilation) reproduces V₁ of ellipsoid sections numerically (n=4,5,6,8).
* `check_sign.py` (floating point, evidence only): the identities of Lemma 6.1(a) hold numerically for n=4,…,8. The determinant D_θ was computed directly from the principal curvatures of the sections, without Sections 5.3 and 6, for a specific W. With bases normalised by value and first derivative at the equator, a²D_θ is, for a=80:

 | n | θ=−1 | θ=0 | θ=1 | predicted limit of a²D_θ/θ from (7.8) |
 |---|---|---|---|---|
 | 4 | −3.155e−3 | −2.8e−5 | 3.102e−3 | 3.102e−3 |
 | 5 | −3.423e−4 | −3.1e−6 | 3.364e−4 | 3.370e−4 |
 | 6 | −5.958e−5 | −5.8e−7 | 5.850e−5 | 5.871e−5 |
 | 7 | −1.395e−5 | −1.4e−7 | 1.368e−5 | 1.375e−5 |
 | 8 | −4.012e−6 | −4.3e−8 | 3.932e−6 | 3.957e−6 |

 The values at a=20, 40 converge accordingly (a²D₀ decreases like a^{−2}).
* No pair of bodies was computed for n ≥ 4 by the author. (Outdated since the reviews: two independent AI referees have read this file, see the remarks at the end.)

Run: `python check_sign.py` (a few minutes; numpy).

**Literature.** Searched on 22 December 2026 (web, arXiv, Zenodo, hexagonmath.org): no solution of any of the versions (V1), (V2) was found. Nearest items: Rusu (thesis 2008); Yaskin, *On perimeters of sections of convex polytopes* (2010); Ryabogin–Yaskin, arXiv:1201.0544 (non-congruent pairs for all 1≤i≤k≤n−1 when the bodies are *not* symmetric);
arXiv:2612.32832 (comparison problem of Busemann–Petty type for quermassintegrals of sections; it does not treat uniqueness). Not consulted: Gardner's book, the text of Howard–Nazarov–Ryabogin–Zvavitch, MathSciNet, zbMATH. DLMF = NIST Digital Library of Mathematical Functions, Chapter 13.

## Remarks added after the review, including one correction

An independent AI referee rederived Sections 1–8 and 9.1 by hand ([report](../gardnersections-review/REPORT.md)).
Verdict: **Theorem 1 is correct with one fix; Theorem 2 is correct given that fix; Proposition 9.1 is correct.** This is
not human peer review. The correction and the remarks below are part of this document.

**Correction (end of Section 5.1, used at the end of Section 7).** The text says that ρ_θ depends real-analytically on θ.
That is false: g has compact support, so along a fixed ray the dependence on θ is only C^∞, and a C^∞ family of
operators can be singular on an infinite set of parameters. So the choice of θ_± with *all* even modes invertible is not
justified as written. Everything else needs only smooth dependence. **Repair (by the referee, read and found sound by
the coordinating session):** fix a ≥ a₀ with the ellipsoid operator invertible in all even modes (ellipsoids do depend
analytically on a). For the end θ = 1, join the ellipsoid to K₁ by the segment of gauges
1/ρ^σ = (1−σ)/ρ₀ + σ/ρ₁, 0 ≤ σ ≤ 1. These bodies are convex with positive curvature, ρ^σ is a function of t², and it
is real-analytic in σ with values in C^∞; all operators are norm-analytic in σ and invertible at σ = 0, and only
finitely many modes matter, so all even modes are invertible for all but finitely many σ. By Proposition 7.1 mode 4 is
invertible at σ = 1, hence on [σ₊, 1] for some σ₊ < 1, and σ₊ can be chosen there with all modes invertible. Do the
same at θ = −1. Use the path ρ^{σ₋} → ρ₋₁ → (ρ_θ, θ from −1 to 1) → ρ₁ → ρ^{σ₊}. Mode 4 is invertible on the two added
pieces, so its parity on the whole path is still sign(D₋₁D₁) = −1, and all even modes are invertible at both ends, so
Proposition 3.3 applies. Section 8 works with these ends too: the bodies on the added pieces coincide with the ellipsoid
near the poles, and their radial function is maximal only at ±e_n for large a, since ρ^σ ≤ max(ρ₀, ρ₁). (The R³ proof
in `gardnerperim` is not affected: its family is linear in θ.)

**Scope and wording.** The case proved here (first intrinsic volume of central hyperplane sections, n ≥ 4) is a
published open generalisation: Rusu's Conjecture 1; Ryabogin–Yaskin; and Question 1 of the survey of Ryabogin, Yaskin
and Zvavitch, *Harmonic analysis and uniqueness questions in convex geometry* ("The problem is open, except for some
particular cases"), which this document should have cited. Gardner's own Problem 7.6, as quoted in the sources
available here, is about perimeters in R³ and then star bodies in Rⁿ; his book was not seen, so it is not confirmed
that his phrase "in all its versions" includes this case. Read the title claim as: **this disproves the case i = 1,
k = n−1 of the generalisation**, for every n ≥ 4.

**Other remarks.**
- The pair in Theorem 1 may be congruent; Theorem 2 removes congruence. The bodies of Theorem 2 have symmetry group
  exactly D_N × O(n−3) × {±1}; they are not bodies of revolution, so there is no conflict with the uniqueness theorem of
  Howard, Nazarov, Ryabogin and Zvavitch, nor with Yaskin (polytopes), uniqueness near the ball, or Alexandrov
  (projections).
- In Section 3, mode 4 has multiplicity 3 for N = 2, 2 for N = 4 and 1 for N ≥ 6; the induction handles this.
- The "predicted" column of Section 10 is 0.4–1.2% too small (a truncation error in `model()` of `check_sign.py`);
  harmless. The referee's values of the constant G₂ for n = 4,…,8 are −0.1415, −0.1695, −0.1941, −0.2160, −0.2359, all
  nonzero; no closed form was found.
- **A numerical pair in R⁴** (floating point, evidence only; `pair.txt`, `verify_pair.py` in the review folder): two
  non-congruent bodies whose gauges differ by up to 1.6·10⁻³, with the mean widths of their central hyperplane sections
  agreeing to about 10⁻¹¹; the check script computes mean widths from the support function alone. The coordinating
  session read its header and reran it (relative differences 6·10⁻¹³ to 2·10⁻¹¹ on the planes printed). The full
  mode-4 operator, without the 2×2 reduction, changes sign at θ = 0.5329 on the author's family at a = 12, against
  0.5330 from the reduced determinant.
- No earlier or competing solution was found (web, arXiv, Zenodo, hexagonmath.org, Crossref, OpenAlex, zbMATH).
  Not checked: Gardner's book, the Howard–Nazarov–Ryabogin–Zvavitch preprint, MathSciNet, the original texts of the
  cited operator-theory and transformation-group theorems, the heuristic remarks in 9.2–9.4.

## Remarks added after the second review

A second independent AI referee, working slowly and without reading the first report until its own verdict was written,
found **no gap** ([report](../gardner-review2/REPORT.md)): Theorems 1 and 2 for n ≥ 4 are correct with the repair, the
text without the repair leaves the choice of θ_± unjustified (as the first referee said), and **the repair itself is
correct, checked line by line**. This is not human peer review; all referees so far are AI systems and may share blind
spots. A specialist in Radon-type transforms should read Lemma 2.2 and Proposition 2.3.

1. **On the repair.** The mode bound M must be chosen for the whole concatenated path
   ρ^{σ₋} → ρ₋₁ → (ρ_θ) → ρ₁ → ρ^{σ₊}, not only for the middle piece.
2. **No loss of derivatives.** In the equation of the second kind the factor of highest order goes into the
   undifferentiated slot.
3. **Singular linearisation versus two bodies.** The proof does not infer non-injectivity from a kernel alone: it
   applies parity −1, a Lyapunov–Schmidt reduction and Brouwer degree to F(ρ+f) − F(ρ−f); properness and
   transversality are not needed.
4. **Numerics by the second referee (own code; evidence, not certificates).** The full mode-4 operator, without the
   2×2 reduction, changes sign for n = 4, 5, 6 at a = 16; for n = 4, 5 the crossing drifts to θ = 0 roughly like
   a⁻², as predicted (the a = 32 values are not converged). Mode 6 also changes sign on the n = 4 path at a = 16, so
   the induction over symmetry groups is needed in practice. No pair was computed for n ≥ 4.
5. **Not checked:** the original texts of Guillemin, Quinto, Fitzpatrick–Pejsachowicz and Montgomery–Zippin; the
   heuristic remarks 9.2–9.4.
