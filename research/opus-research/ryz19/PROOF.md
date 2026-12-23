# Ryabogin–Yaskin–Zvavitch, Questions 19 and 20: the answer is negative

**AI-generated research draft, 23 December 2026. Not peer reviewed.**

**Verdict. Question 19 (hence Question 20) is answered NEGATIVELY, for every t > 0, in every dimension n with n ≡ 0 (mod 3) or n ≡ 5, 8 (mod 9): n = 3, 5, 6, 8, 9, 12, 14, 15, 17, 18, … In other dimensions (in particular n = 2, 4) nothing is proved here.** The proof is a text proof; the scripts are floating-point sanity checks only.

**Source.** [RYZ survey, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=9): "*Question 19. Let K be convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that A_{K,ξ}(t) = A_{K,ξ}(−t) for every ξ ∈ S^{n−1}. Is K origin symmetric?*" and "*Question 20. Let K be a convex body in Rⁿ containing the Euclidean ball of radius t > 0 in its interior. Suppose that vol_n(K ∩ {x : |⟨x,ξ⟩| ≤ t}) = max_{a∈R} vol_n(K ∩ {x : −t+a ≤ ⟨x,ξ⟩ ≤ t+a}) for all ξ ∈ S^{n−1}. Does this imply that K is origin symmetric?*" Here A_{K,ξ}(s)=vol_{n−1}(K∩{⟨x,ξ⟩=s}).

Notation: λ=(n−2)/2; Z_l(s)=C_l^λ(s)/C_l^λ(1), the normalised Gegenbauer polynomial (n=3: Legendre).

> **Theorem 1.** Let n≥3, let L≥3 be odd and h=cos a, a∈(0,π/2), with
> (R1) Z_L(h)=0; (R2) Z_l(h)≠0 for all l≥0, l≠L; (R3) a/π is irrational.
> Then for all small ε>0 there is a convex body of revolution K_ε⊂Rⁿ with real-analytic boundary of positive curvature, containing the ball hBⁿ in its interior, with A_{K_ε,ξ}(h)=A_{K_ε,ξ}(−h) for all ξ, and not centrally symmetric about any point. Its radial function is 1+ε(Z_L(ξ₁)+even function)+O(ε²).
>
> **Theorem 2.** For L=3 and h²=3/(n+2), (R1)–(R3) hold if n≡0 (mod 3) or n≡5,8 (mod 9). So for these n and every t>0 (scale K_ε by t/h) Questions 19 and 20 have a negative answer.

**Q19 ⇔ Q20.** Let v(s) be the volume of K∩{−t+s≤⟨x,ξ⟩≤t+s}. By Brunn–Minkowski v^{1/n} is concave where v>0. The planes ⟨x,ξ⟩=±t meet int K, so A_{K,ξ} is continuous at ±t and v′(0)=A_{K,ξ}(t)−A_{K,ξ}(−t). So v is maximal at 0 iff v′(0)=0.

**Idea.** It is enough to find a non-symmetric K with A_{K,ξ}(h)=E(ξ), where E is *even* and otherwise free. At the ball the derivative of K↦A_{K,·}(h) has multipliers Z_l(h), so the only kernel is in the odd degree L. Two auxiliary even modes in E are used to freeze the two quantities that govern the small divisors: the rotation number of the chord map, and one constant κ. Hence no parameters have to be excluded during the Newton iteration.

**Conventions.** L, n, h, a are fixed as in Theorem 1. By (R1) h is algebraic. C, P denote constants depending only on n, a, L (and on other quantities when stated); they may change. ν_θ=(cos θ, sin θ).

---

## 1. Two arithmetic lemmas

**Lemma 1.** There are γ₀>0, τ≥1 with |sin(ma)|≥γ₀|m|^{−τ} for all integers m≠0.

*Proof.* α=e^{2ia} is algebraic, not a root of unity. For m≥1 let j be an integer nearest to ma/π. With principal logarithms log α=2ia, log(−1)=iπ, put Λ=m log α−2j log(−1)=2i(ma−jπ)≠0. The Baker–Wüstholz theorem (*J. reine angew. Math.* 442 (1993), 19–62), in the form quoted as Theorem 2 of [Stewart's lecture notes](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/stewart.notes_1_0_0.pdf), says |Λ|>exp(−C(α) log B), B=max(m,2|j|,e). As |j|≤m+1 and |sin(ma)|≥(2/π)|ma−jπ|, the claim follows. ∎

**Lemma 2 (Theorem 2).** Let D=n+2, h²=3/D, n≡0 (mod 3) or n≡5,8 (mod 9). Then Z_l(h)=0 iff l=3, and arccos h∉πQ.

*Proof.* cos 2a=6/D−1=(4−n)/(n+2) is rational. By Niven's theorem a∈πQ only if this is in {0,±1/2,±1}, i.e. n∈{4,2,10} for n≥2; these are excluded.

*Even l=2j.* Up to a nonzero factor Z_l(x) is ₂F₁(−j, j+λ; 1/2; x²). Since 2(r−j)(r+j+λ)=σ_r−σ_j with σ_r=r(2r+n−2), at x=h it equals
S=Σ_{i=0}^{j} [3^i/(D^i i!(2i−1)!!)] Π_{r<i}(σ_r−σ_j). As 3∤D, the 3-adic valuation of the bracket is i−v₃((2i)!)=s₃(2i)/2>0 for i≥1 (s₃: digit sum in base 3; i!(2i−1)!!=(2i)!/2^i). So S≡1 (mod 3) and S≠0.

*Odd l=2j+1.* Up to a nonzero factor Z_l(x) is x·₂F₁(−j, j+λ+1; 3/2; x²). With ρ_r=r(2r+n) we have 2(r−j)(r+j+λ+1)=ρ_r−ρ_j, and at x=h the hypergeometric factor is S(ρ_j), where
S(T)=Σ_{i=0}^{M} c_i Π_{r<i}(ρ_r−T), c_i=3^i/(D^i i!(2i+1)!!), M≥max(j,1).
Here v₃(c_i)=i−v₃((2i+1)!)=(s₃(2i+1)−1)/2≥0, with equality iff 2i+1 is a power of 3 (i=0,1,4,13,…). Also ρ₁=D, c₁=1/D, so S(D)=1+c₁(0−D)=0 (all terms i≥2 contain ρ₁−T). So S(T)=(T−D)q(T), and q has 3-integral coefficients (division by a monic polynomial):
q(T)=−1/D−Σ_{i≥2}c_i Π_{r<i, r≠1}(ρ_r−T).
Since j↦ρ_j is injective on j≥0, it suffices that q(ρ_j)≠0 for all j≥0; then S(ρ_j)=0 iff j=1.

(i) n≡0 (mod 3). Then ρ_r≡2r² takes values 0 (3|r) and 2 (3∤r). Modulo 3 only i=4,13,… count in the sum, and their products contain r=0 and r=2; for T≡0 the first and for T≡2 the second factor vanishes. So q(ρ_j)≡−1/D≢0.

(ii) n≡2 (mod 3). Then D≡1 and ρ_r≡2r(r+1), which is 1 if r≡1 and 0 otherwise. If j≢1 (mod 3), T=ρ_j≡0 and the factor r=0 gives q(ρ_j)≡−1/D≢0. If j≡1 (mod 3), then ρ_j−D=(j−1)(2j+D) is divisible by 9, because 2j+D≡0 (mod 3). Hence q(ρ_j)≡q(D) (mod 9). For i≥5 the product contains ρ₄−D=3(10+n)≡0 (mod 9). So modulo 9 only i≤4 matters; with ρ₀=0, ρ₂−D=D+4, ρ₃−D=2(D+6) [ρ₂=2(D+2), ρ₃=3(D+4)] and c₂=3/(10D²), c₃=3/(70D³), c₄=1/(280D⁴),
−q(D)=1/D−3/(10D)−3(D+4)/(70D²)−(D+4)(D+6)/(140D³), i.e. −140D³q(D)=91D²−34D−24.
For D≡1 (mod 9) this is 33≡6, for D≡7 (mod 9) it is 4197≡3 (mod 9): not 0. These cases are n≡8 and n≡5 (mod 9). ∎

(For n≡2 (mod 9) the last number is ≡0 (mod 9), and for n≡1 (mod 3) 3-adic integrality fails; these n are not treated. For n=13, L=3 the condition (R2) is false: an exact computation gives also Z₉(h)=0.)

**Asymptotics of Z_l(h).** Let k=l+λ and φ_k=ka−πλ/2. There are constants c>0, p, r∈R such that
 Z_l(h)=c k^{−λ}·d*_k, d*_k=e^{iφ_k}P_k+e^{−iφ_k}P̄_k, P_k=1+(p+ir)/k+O(k^{−2}). (1.1)
*Proof (Darboux).* C_l^λ(cos a) is the coefficient of z^l in (1−ze^{ia})^{−λ}(1−ze^{−ia})^{−λ}. Expand the second factor at z=e^{−ia} in powers of 1−ze^{ia}, and symmetrically. Subtracting finitely many terms const·(1−ze^{±ia})^{−λ+i} leaves a function as smooth on |z|=1 as we like, with coefficients O(l^{−J}). The coefficient of z^l in (1−ze^{ia})^{−λ+i} is e^{ila}Γ(l+λ−i)/(Γ(λ−i)l!), which has an expansion in k^{λ−1−i−…}. The leading constant is (1−e^{−2ia})^{−λ}=(2 sin a)^{−λ}e^{iλa}e^{−iπλ/2}. Divide by C_l^λ(1)=(2λ)_l/l!. ∎
For every k∈λ+{0,1,2,…} we *define* P_k so that (1.1) is exact, putting the (real) defect, times ½e^{−iφ_k}, into P_k; its size is O(k^{−2}).

## 2. Chord-parametrised meridians

**Norms.** For a 2π-periodic u(x)=Σu_me^{imx}: ‖u‖_ρ=Σ|u_m|e^{ρ|m|}; for F(x,u)=ΣF_{mm'}e^{i(mx+m'u)}: ‖F‖_ρ=Σ|F_{mm'}|e^{ρ(|m|+|m'|)}; 0<ρ≤2. These are Banach algebra norms. The translations T_{±a}u(x)=u(x±a) are isometries. Restriction F↦F(x,x±a) has norm ≤1. ‖∂u‖_{ρ−δ}≤Cδ^{−1}‖u‖_ρ. "With polynomial loss" means: from ‖·‖_ρ to ‖·‖_{ρ−δ} with constant Cδ^{−P}, 0<δ≤1.

**Lemma 3 (divisions).** (a) If F(x,x±a)≡0, then F/(cos(u−x)−cos a) is bounded with polynomial loss. (b) If u(0)=u(π)=0, so is u/ sin x. (c) (T_a−T_{−a})^{−1} on functions of mean zero (mean-zero solution) is bounded with polynomial loss.
*Proof.* (c) is Lemma 1: the multiplier is 1/(2i sin ma). (a): put v=u−x and F=Σ_kΣ_{m'}F_{k−m',m'}e^{ikx}e^{im'v}. For fixed k the series in ζ=e^{iv} vanishes at ζ=e^{±ia}, and cos v−cos a=(ζ−e^{ia})(ζ−e^{−ia})/(2ζ). Dividing Σc_mζ^m by ζ−ζ₀, |ζ₀|=1, gives the coefficients Σ_{m>j}c_mζ₀^{m−j−1}=−Σ_{m≤j}c_mζ₀^{m−j−1}. The weight w(m')=|k−m'|+|m'| is convex in m'. Use the first form for j≥min(0,k) and the second for j<min(0,k): then the weight at the summation index is at least that at j up to a factor e^{2ρ}, and each c_m is used at most |m|+|k−m|+2 times. (b) is the same in one variable. ∎

**Meridians.** γ=(X,Y), X even and Y odd real-analytic periodic functions, close to γ*(u)=(cos u, sin u). For γ C²-close to γ*, K_γ denotes the body with boundary {(X(u),Y(u)η): η∈S^{n−2}}; it is convex, of positive curvature, with analytic boundary (near the poles X is an analytic function of Y², because Y′≠0). Put
 S=|γ′|, N=(Y′,−X′)/S (outer normal), ℓ e(x)=γ(x+a)−γ(x−a) with ℓ=|γ(x+a)−γ(x−a)|, n(x)=(e₂,−e₁)=:ν_{θ(x)}, q(x)=n(x)·γ(x±a), τ_±=e·γ(x±a).
At γ*: n=ν_x, θ(x)=x, q=h, ℓ=2 sin a, τ_±=±sin a. So the line {z: z·n(x)=q(x)} joins γ(x−a) to γ(x+a). Reflection gives n₁, q, ℓ, θ′ even, n₂ odd, τ_±(−x)=−τ_∓(x).

**The kernel.** Let dμ_x be the rotation invariant probability on {ω∈S^{n−1}: ω·ν_x=h} (ν_x in the plane of the first two coordinates), m₀ the total mass of δ(ω·ν_x−h)dω, and for functions of u with ω₁=cos u
 (Tψ)(x)=∫ψ(u)b(x,u)dμ_x, b(x,u)=(sin x/n₂(x))^{n−3}·S(u)·(Y(u)/ sin u)·(e₀(x,u)e₀(x,−u))^{(n−4)/2},
 e₀(x,u)=(n(x)·γ(u)−q(x))/(cos(u−x)−cos a).
By Lemma 3, b is analytic and near 1. Since n(−x)=(n₁,−n₂)(x) and γ(−u)=(X,−Y)(u), e₀(−x,−u)=e₀(x,u), so b is even in x and even in u, and b=Σ_{p,q≥0}b_{pq}cos(px)cos(qu).

**Lemma 4.** For real γ near γ*: (a) if ∂K_γ moves with normal velocity ψ(u), the derivative of vol_{n−1}(K_γ∩{z·n=q}) for the fixed plane given by n(x),q(x) is m₀Tψ(x). (b) 𝒜(x):=m₀^{−1}vol_{n−1}(K_γ∩{z·n(x)=q(x)}) equals (n−1)^{−1}∫g b dμ_x with
g(x,u)=γ(u)·N(u)−q(x)[n₁(x)N₁(u)+(N₂(u)/Y(u))(q(x)−n₁(x)X(u))], which is even in x and in u.
(c) The derivative 𝒜_q with respect to the height of the plane is 𝒜_q=((n−1)𝒜−T[γ·N])/q.
*Proof.* (a) The derivative is ∫_{∂K}ψ δ(n·z−q)dS. With dS=S Y^{n−2}du dη, u∈[0,π], and ∫_{S^{n−2}}δ(n₂Yη₁−(q−n₁X))dη=|S^{n−3}||n₂|^{−(n−3)}Y^{−(n−3)}(D₀)_+^{(n−4)/2}, D₀=n₂²Y²−(q−n₁X)² (|S⁰|=2), it is |S^{n−3}||n₂|^{−(n−3)}∫₀^πψ S Y (D₀)_+^{(n−4)/2}du. Now D₀=−p(x,u)p(x,−u), p(x,u)=n·γ(u)−q=e₀(x,u)(cos(u−x)−cos a). The same formula for γ* gives the measure m₀dμ_x, and the quotient of the two densities is b. (sin x≠0 is assumed; the rest follows by continuity.)
(b) Let H be the plane and N_H=N−(N·n)n. The divergence theorem in H for the field z−qn gives vol(K∩H)=(n−1)^{−1}∫_{∂K∩H}(z−qn)·N_H/|N_H| dσ. On ∂K∩H, (z−qn)·N_H=z·N−q N·n, and dσ/|N_H| is the measure δ(n·z−q)dS=m₀b dμ_x of (a). At z=(X,Yη): N·n=n₁N₁+n₂N₂η₁ and n₂η₁=(q−n₁X)/Y.
(c) vol(e^sK∩{z·n=q})=e^{(n−1)s}vol(K∩{z·n=e^{−s}q}); differentiate at s=0 and use (a) with ψ=γ·N. ∎

At γ*, b=1, and T=C_h, the spherical mean operator, with C_hZ_l(cos ·)=Z_l(h)Z_l(cos ·) (Funk–Hecke).

**The equations.** Fix two even integers 2i≠2j, both >2L, chosen in Lemma 8. Unknown z=(γ,c,s₁,s₂), E(θ)=c+s₁Z_{2i}(cos θ)+s₂Z_{2j}(cos θ). Let b₀∈[0,1] and ε>0 be parameters, κ*=r+εb₀, and κ(γ) the number defined in (3.4). F(z)=(V,H,k,α):
 V(x)=𝒜(x)−E(θ(x)), H(x)=q(x)−h, k=κ(γ)−κ*, α=[γ·γ*]_L−ε,
where [u]_l is the coefficient of Z_l(cos ·) of an even function u. V and H are even.

If F(z)=0 with real z near z*=(γ*,1̄,0,0) (1̄: the value of 𝒜 at the ball), then for every θ the plane z·ν_θ=h has section volume m₀E(θ) (θ(x) is a homeomorphism of the circle). By rotation invariance A_{K_γ,ξ}(h)=m₀E(arccos ξ₁) for all ξ, which is even in ξ. **So a zero of F gives the hypothesis of Question 19 with t=h.**

**Lemma 5 (variation).** Let δz=(δγ,δc,δs₁,δs₂), δγ=ψN+wγ′, ψ even, w odd; write f_±=f(x±a). Then exactly
 δH=ζψ+c_V(T_a−T_{−a})w+H′(τ_+w_−−τ_−w_+)/ℓ, ζψ=(τ_+(n·N_−)ψ_−−τ_−(n·N_+)ψ_+)/ℓ, c_V=θ′τ_+τ_−/ℓ,
 δV=Tψ−δc−δs₁Z_{2i}(n₁)−δs₂Z_{2j}(n₁)+𝒜_qδH+(V′−𝒜_qH′)δθ/θ′, δθ=−(n·δγ_+−n·δγ_−)/ℓ.
*Proof.* Differentiate q=n·γ_±, with δn=δθ e: δq=δθτ_±+n·δγ_±. Eliminating δθ gives δθ as stated and δq=(τ_+n·δγ_−−τ_−n·δγ_+)/ℓ (τ_+−τ_−=ℓ). Differentiating in x instead, n·γ′_±=q′−θ′τ_±; insert this for the part wγ′. For V regard m₀^{−1}vol as a function 𝒜°(θ,q;K). Then δV=Tψ+𝒜_qδq+(𝒜°_θ−E_θ)δθ−(δE)(θ(x)), and V′=(𝒜°_θ−E_θ)θ′+𝒜_qq′. ∎
All terms are analytic in γ, so the identities also hold for complex γ near γ*. At γ*: ζψ=½cos a(ψ_++ψ_−), c_V=−½sin a.

## 3. Reduction of T to order k^{−2}

Let Λ₊=λ+{0,1,2,…}, k=l+λ. H sends Σψ̂_lZ_l(cos u) to the sequence (ψ̂_l), which we index by k. On sequences ‖ψ̂‖_ρ=Σ|ψ̂_l|e^{ρl}. H and H^{−1} are bounded with polynomial loss: the Fourier coefficients of Z_l(cos u) are ≥0 with sum 1; and the Z_{l}-coefficient of cos(qu) vanishes for l>q and is at most dim H_l≤C(1+l)^{2λ} (H_l: harmonics of degree l), because |Z_l|≤1 and the mean of Z_l² is 1/dim H_l.

For a matrix A=(A_{jk})_{j,k∈Λ₊} let |A|_ρ=sup_kΣ_je^{ρ|j−k|}|A_{jk}|; this is submultiplicative and bounds the operator norm on ‖·‖_ρ. Let D=diag(k), U_±=diag(e^{±ika}).

**The class 𝒮_ρ:** matrices of the form A_{jk}=α_{0,j−k}+α_{1,j−k}k^{−1}+ϱ_{jk}k^{−2}, where α₀,α₁ are the Fourier coefficients of functions α₀(x),α₁(x); norm ‖α₀‖_ρ+‖α₁‖_ρ+|ϱ|_ρ. The pair (α₀,α₁) is called the symbol.

**Lemma 6.** (a) If A,B∈𝒮_ρ have symbols (α₀,α₁),(β₀,β₁), then AB∈𝒮_{ρ−δ} has symbol (α₀β₀, α₀β₁+α₁β₀), with norm at most Cδ^{−P} times the product of the norms. If A and B both have bandwidth ≤p, the same holds with δ=0 and Cδ^{−P} replaced by C(1+p)^P.
(b) U_±AU_±^{−1} has symbol (α₀(x±a),α₁(x±a)) and the same norm. D^{−λ}AD^{λ} has symbol (α₀,α₁+iλα₀′), with polynomial loss (factor C(1+p)^P for bandwidth p).
(c) Let A_p=H M_{cos pu}H^{−1} (M: multiplication). Then A_p∈𝒮_ρ has bandwidth p, symbol (cos px, iλp sin px) and norm ≤C(1+p)^Pe^{ρp}.
*Proof.* (a) (AB)_{jk}=Σ_{i∈Λ₊}A_{ji}B_{ik}. Use 1/i=1/k+(k−i)/(ik) and k/i≤1+2|k−i| (as i≥½): replacing 1/i by 1/k in the first-order term, and all terms with two factors k^{−1}, cost O((1+|i−k|)²)k^{−2}. The full convolution of α₀,β₀ includes indices i∈λ+Z, i<λ, not present in the sum; for them |i−k|≥k−λ+1≥ck, so these terms are also ≤C(1+|i−k|)²k^{−2}|α_{0,j−i}β_{0,i−k}|. The factors (1+|i−k|)² cost δ^{−2}, or p².
(b) The first claim is A_{jk}e^{±i(j−k)a}. For the second, (k/j)^λ=1−λ(j−k)/k+O((1+|j−k|)^Pk^{−2}), and (j−k)α_{0,j−k} are the coefficients of −iα₀′.
(c) From cos u·Z_l=((l+2λ)Z_{l+1}+lZ_{l−1})/(2(l+λ)) the matrix G=A₁ has the entries G_{k+1,k}=(k+λ)/(2k), G_{k−1,k}=(k−λ)/(2k) (zero for k=λ): symbol (cos x, iλ sin x), no remainder. The products Z_pZ_l are combinations of Z_m, |m−l|≤p, with nonnegative coefficients ([DLMF 18.18.22](https://dlmf.nist.gov/18.18.E22), λ>0) of sum 1. With the bound for the Z-coefficients of cos pu, |A_p|_ρ≤C(1+p)^Pe^{ρp}; the same holds for 𝒰_m:=H M_{U_m(cos u)}H^{−1}, U_m the Chebyshev polynomial of the second kind, since U_m(cos u) is a sum of m+1 exponentials e^{i(m−2i)u}. Let A⁰_p∈𝒮 have the claimed symbol and zero remainder. Put F_p=2GA⁰_p−A⁰_{p−1}−A⁰_{p+1}. By (a) its symbol is
(2cos x cos px−cos(p−1)x−cos(p+1)x, iλ[2p cos x sin px+2 sin x cos px−(p−1)sin(p−1)x−(p+1)sin(p+1)x])=(0,0),
so F_p=(ϱ_{jk}k^{−2}) with |ϱ|_ρ≤C(1+p)^Pe^{ρ(p+1)}. As A_{p+1}=2GA_p−A_{p−1}, the errors E_p=A_p−A⁰_p satisfy E_{p+1}=2GE_p−E_{p−1}+F_p, E₀=E₁=0, so E_p=Σ_{i=1}^{p−1}𝒰_{p−1−i}F_i. Left multiplication does not affect the column factor k^{−2}; the claim follows. ∎

**The normalised operator.** T=Σb_{pq}M_{cos px}C_hM_{cos qu}. By (1.1), H C_hH^{−1}=cD^{−λ}(P₊U₊+P₋U₋), where P_±=diag(e^{∓iπλ/2}P_k resp. its conjugate) have symbols c_±(1, p±ir), c_±=e^{∓iπλ/2}. Hence, with Ã_q=D^{−λ}A_qD^λ (symbol (cos qx,0) by Lemma 6),
 𝕃:=c^{−1}HTH^{−1}D^λ=Σb_{pq}A_p(P₊U₊+P₋U₋)Ã_q=𝕃₊U₊+𝕃₋U₋, 𝕃_±=Σb_{pq}A_pP_±(U_±Ã_qU_±^{−1}),
and 𝕃_± has the symbol c_±(β_±, (p±ir)β_±−iλ(∂_xb)(x,x±a)), β_±(x)=b(x,x±a). (3.1)

**The reduction.** Let l_±(x)=(∂_x log b)(x,x±a). Evenness of b in (x,u)→(−x,−u) gives β_−(x)=β_+(−x), l_−(x)=−l_+(−x). Define, all by Lemma 3(c),
 (T_a−T_{−a})log v=log β_−−log β_+ (the right side is odd; log v is even of mean 0), e₁:=β_+v(x+a)=β_−v(x−a); (3.2)
 (T_a−T_{−a})q̂=2(κ−r)+λ(l_+−l_−), q̂ odd; σ:=q̂(x+a)+r−κ−λl_+; (3.3)
 κ=κ(γ):=r−λ⟨l_+⟩ (⟨·⟩: mean). (3.4)
(3.4) is exactly the solvability condition of (3.3), as ⟨l_−⟩=−⟨l_+⟩. Let Q, 𝔼∈𝒮 have the symbols (v, ivq̂), (e₁, ie₁σ) and zero remainder, and
 𝒟(κ)=diag(d*_k−2(κ−r)k^{−1}sin φ_k).

**Proposition 1.** 𝕃Q=𝔼𝒟(κ(γ))+𝓡, 𝓡_{jk}=ϱ_{jk}k^{−2}, where |ϱ|_{ρ'} is bounded by Cδ^{−P} on admissible meridians (see below), and 𝓡=0 at γ*.
*Proof.* 𝒟(κ)=Π₊U₊+Π₋U₋ with Π_±=P_±±i(κ−r)c_±D^{−1}, symbol c_±(1,p±iκ). So 𝓡=Σ_±[𝕃_±(U_±QU_±^{−1})−𝔼Π_±]U_±. By Lemma 6 the bracket has zeroth symbol c_±(β_±v(x±a)−e₁)=0, and first symbol, divided by ic_±e₁,
 −ip±r−λl_±+q̂(x±a)−(−ip±κ+σ).
For the upper sign this vanishes by definition of σ, for the lower sign by (3.3). At γ*: b=v=e₁=1, q̂=σ=0, κ=r, 𝕃_±=P_±=Π_±. ∎

**Admissibility and stability.** All objects above are obtained from γ by finitely many steps, each of which is a linear operation with polynomial loss, a multilinear operation (Lemma 6 for the matrices), or the application of a fixed analytic function (powers, logarithm, exponential, inverse) to a quantity φ_i(γ) that vanishes at γ*: ℓ²/(4sin²a)−1, S²−1, sin x/n₂−1, q/h−1, θ′−1, c_V/(−½sin a)−1, e₀−1, b(x,x±a)−1, log v, |𝔼−1|. Let m be the number of steps. Call γ *(ρ,δ)-admissible* if the quantity at step i has norm ≤1/4 on the strip ρ−iδ. Then all objects exist on the strip ρ−mδ with norms ≤Cδ^{−P}. We use:
 (St) If γ is (ρ,δ)-admissible, ρ₁≤ρ−mδ, δ₁≤δ and ‖η‖_{ρ₁}≤c₀δ₁^P, then on the strips ρ₁−iδ₁ all objects for γ+η differ from those for γ by at most Cδ₁^{−P}‖η‖_{ρ₁}, and they are analytic in η.
This follows step by step: at step i the objects for γ are controlled on ρ−iδ≥ρ₁−iδ₁. For 𝓡 note that the symbols of the brackets vanish for both meridians, so the difference is given by the remainder parts of (tri)linear expressions in differences. In particular F(z) is analytic in z, and ‖F‖, defined as the sum of ‖V‖, ‖H‖, |k|, |α|, obeys (St).

## 4. The effect of even modes at the ball

F is equivariant under the symmetry s: γ(u)↦−γ(u+π) (K↦−K), (c,s₁,s₂) fixed: V,H↦V(·+π),H(·+π), κ↦κ. A direction ψN*+wγ*′ goes to the one with ψ(·+π),w(·+π). For ψ=Z_l(cos ·) this is multiplication by (−1)^l.

For y=(y₀,y₁,y₂)∈R³ let ζ_y be the direction with δc=y₀, δs₁=Z_{2i}(h)y₁, δs₂=Z_{2j}(h)y₂, ψ_y=y₀+y₁Z_{2i}(cos u)+y₂Z_{2j}(cos u), and w_y the odd solution of c_V(T_a−T_{−a})w=−ζψ_y+⟨ζψ_y⟩ at γ*. So C_hψ_y=δE, and DH(z*)ζ_y=cos a·⟨ψ_y⟩. Let z_L be the direction ψ=Z_L(cos u), δc=δs=0, w odd with DH(z*)z_L=0 (possible as ⟨Z_L(cos u)⟩=0). Then DF(z*)z_L=(0,0,0,1): the k-component vanishes by the symmetry s.

**Lemma 7 (critical coefficient).** With 𝒜_q* the (constant) value at the ball, and [·]_L the Z_L-coefficient:
 [ (d/dτ)|₀(Tψ_y−δE∘θ) ]_L=−hZ_L′(h)y₀ along any path γ=γ*+τγ₁+O(τ²) whose first-order part is that of z_L+ζ_{y'} with ⟨ψ_{y'}⟩=0. Moreover Z_L′(h)≠0.
*Proof.* Zeros of orthogonal polynomials are simple. Let 𝒢(R)(ν) be the normalised section volume, at the fixed height h and in direction ν, of the star body with radial function R. For the path γ_τ consider the bodies with meridian γ_τ+σψ_yN_τ, and G(τ,σ)=𝒢(R_{τ,σ}). Since H=O(τ²) on the path, Tψ_y(x)=∂_σG(τ,0)(ν_{θ(x)})+O(τ²), and ∂_σG(0,0)=C_hψ_y=δE. So the τ-derivative of Tψ_y at 0 is ∂_τ∂_σG(0,0)+θ₁∂_xδE, θ₁=dθ/dτ; the last term cancels against that of δE∘θ. Next R_{τ,σ}=1+τf+στg+σψ_y+O(τ²+σ²) with zonal functions f=Z_L+ψ_{y'}, g, so ∂_τ∂_σG=D²𝒢(1)[f,ψ_y]+C_hg, and [C_hg]_L=Z_L(h)[g]_L=0. By the symmetry R↦R(−·), D²𝒢(1)[ψ_{y'},ψ_y] is even, so its degree-L coefficient is 0. It remains to compute [D²𝒢(1)[Z_L,ψ_y]]_L.
*Constant part.* 𝒢 at the ball of radius ϱ has derivative f↦ϱ^{n−2}(m(h/ϱ)/m(h))Z_L(h/ϱ)f on degree L, where m(h) is the mass of δ(ω·ν−h)dω. Since Z_L(h)=0, the derivative in ϱ at 1 is −hZ_L′(h).
*Part Z_{2i} (same for 2j).* The coefficient is a multiple of ∫D²𝒢(1)[f₁,f₂]f₃dω with f₁=f₃=Z_L(ω₁), f₂=Z_{2i}(ω₁). This is an O(n)-invariant trilinear form on H_L×H_{2i}×H_L, i.e. an equivariant map H_{2i}→(H_L⊗H_L)*. It is zero or injective, as H_{2i} is irreducible. But for the rotations of the (x₁,x₂)-plane, H_{2i}∋(x₁+ix₂)^{2i} has the weight 2i, while the weights on (H_L⊗H_L)* are between −2L and 2L. As 2i>2L, the form is 0. ∎

**Lemma 8.** For f(u)=Σ_{m≥2 even}f_m cos(mu) (finite sum) and w odd with DH(z*)=0 for the direction fN*+wγ*′,
 Dκ(γ*)[fN*+wγ*′]=−¼λ(n−4)cot a·Σ_m m f_m.
Consequently even integers 2i,2j>2L can be chosen such that y↦(⟨ψ_y⟩, Dκ(γ*)[ζ_y], y₀) is an isomorphism of R³.
*Proof.* Let γ₁(u)=f(u)ν_u+w(u)ν_u′ and N(x,u)=γ₁(u)·ν_x+θ₁(x)sin(u−x), the first variation of n·γ(u)−q (q=h is unchanged). With v=u−x, N=f(u)cos v−(w(u)−θ₁(x))sin v, and N=0 for v=±a. So the first variation of log e₀ is N/D₀, D₀=cos v−cos a. In log b the factors depending on u only do not contribute to l_+, and log(sin x/n₂(x)) contributes a derivative, with mean 0. By (3.4)
 Dκ=−½λ(n−4)(J₁+J₂), J₁=⟨∂_x(N/D₀)(x,x+a)⟩, J₂=⟨∂_x(N/D₀)(x,−x−a)⟩.
*J₁=0.* Taylor expansion at v=a with u fixed gives J₁=(2 sin a)^{−1}⟨∂_x²N+cot a ∂_xN⟩ at u=x+a. There γ₁(x+a)·ν_x=f(x+a)cos a−w(x+a)sin a and γ₁(x+a)·ν_x′=f(x+a)sin a+w(x+a)cos a have mean 0, and so do θ₁,θ₁′,θ₁″ (θ₁ is odd). Hence both means vanish.
*J₂.* By linearity let f=cos(mu), m=2j' ≥2. N=0 at v=±a gives θ₁(x)=w(x+a)−cot a f(x+a)=w(x−a)+cot a f(x−a), so w=B sin(mu), B=cot a cot(ma). Put X=x+a, y=2X−a, s=sin a. At u=−X we have v=−y, f(u)=f(X), w(u)=−w(X), and
 N=f sin(2X)/s−2w sin y, ∂_xN=f cos(2X)/s−2w cos y−(w′−cot a f′)sin y, ∂_xD₀=−sin y, D₀=cos y−cos a
(functions at X; ∂_x at fixed u). So I(X)=∂_x(N/D₀)=∂_xN/D₀+N sin y/D₀². As N/D₀ is a trigonometric polynomial, so is I, and J₂ is its constant coefficient. Expand in powers of 𝔮=e^{iX}, |𝔮|<1. The parts of f,w with e^{imX} give only positive powers, since cos y/D₀, sin y/D₀, cos 2X/D₀, sin 2X sin y/D₀² are bounded as 𝔮→0. For the parts f→½𝔮^{−m}, w→½iB𝔮^{−m} (so w′−cot a f′→½m(B+i cot a)𝔮^{−m}) use cos 2X=cos a cos y−s sin y, sin 2X=cos a sin y+s cos y, and
 cos y/D₀+sin²y/D₀²=(d/dy)(sin y/D₀), cos y sin y/D₀²=sin y/D₀+cos a·(d/dy)(1/D₀).
They give 𝔮^{−m} times
 (½cot a−iB)(d/dy)(sin y/D₀)−½m(B+i cot a)sin y/D₀+½cos a(d/dy)(1/D₀).
With 𝔭=e^{iy}=𝔮²e^{−ia}: 1/D₀=(2/s)Σ_{j≥1}sin(ja)𝔭^j and sin y/D₀=i(1+2Σ_{j≥1}cos(ja)𝔭^j). So the coefficient of 𝔭^{j'} is
 −2j'(½cot a−iB)cos(j'a)−2ij'(B+i cot a)cos(j'a)+ij'cot a sin(j'a)=j'cot a e^{ij'a}.
Since 𝔭^{j'}=𝔮^me^{−ij'a}, J₂=j'cot a=½m cot a. This proves the formula.
*Choice of 2i,2j.* Z_{2j}(cos u)=const·Σ_{i=0}^{2j}w_iw_{2j−i}cos((2j−2i)u), w_i=(λ)_i/i!>0. So μ_j=⟨Z_{2j}(cos u)⟩>0. Let Σ_j be the sum Σm f_m for Z_{2j}(cos u). Then Σ_j/μ_j=2Σ_{m even}m w_{j−m/2}w_{j+m/2}/w_j². For |m|≤j each quotient is bounded below by a positive constant depending on λ only (w_i behaves like i^{λ−1}), so Σ_j/μ_j≥cj²→∞ and it is not constant for 2j>2L. Choose 2i,2j with different values. If y₀=0 and ⟨ψ_y⟩=0, then ψ_y=const·(Z_{2i}/μ_i−Z_{2j}/μ_j), and Dκ[ζ_y]=const·(−¼λ(n−4)cot a)(Σ_i/μ_i−Σ_j/μ_j). This is nonzero unless const=0, because n≠4: for n=4, Z_L(cos a)=sin((L+1)a)/((L+1)sin a) contradicts (R1),(R3). ∎

## 5. Approximate solutions

**Lemma 9.** For every N there are z₁,…,z_N, whose entries are trigonometric polynomials with coefficients polynomial in b₀, such that z^{(N)}=z*+Σε^iz_i satisfies ‖F(z^{(N)})‖₂≤C_Nε^{N+1} for b₀∈[0,1] and small ε. Here z₁=z_L+ζ_{y'} with y'₀=0 and ⟨ψ_{y'}⟩=0.
*Proof.* On trigonometric polynomials all Taylor coefficients of F at z* are trigonometric polynomials (the divisions in b are exact). Let Φ=[V−𝒜_q*H]_L. By Lemma 5, DF(z*)[ψ,w,δc,δs] has the V-component C_hψ−δE+𝒜_q*δH. So DF(z*)ζ=G is solvable iff Φ(G)=0, the solutions being obtained by using only the finitely many divisors Z_l(h) (l≠L) and sin(ma) that occur; ψ_L is given by the α-row, and y∈R³ is free subject to the two linear conditions ⟨ψ_y⟩=known (solvability of the H-row) and Dκ[ζ_y]=known.
Inductively assume F(z^{(j)})=O(ε^{j+1}) and Φ(F(z^{(j)}))=O(ε^{j+2}). This holds for j=0, F(z*)=(0,0,−εb₀,−ε). Take z_{j+1}=ζ to cancel the order ε^{j+1}. The coefficient of ε^{j+2} in Φ(F(z^{(j)}+ε^{j+1}ζ)) is known+Φ D²F(z*)[z₁,ζ] for j≥1 (the term quadratic in ζ has order 2j+2≥j+3 for j≥1), and ½ΦD²F(z*)[ζ,ζ] for j=0, where ζ=z₁=z_L+ζ_{y'}; by the symmetry s the latter is ΦD²F(z*)[z_L,ζ_{y'}].
*Claim:* ΦD²F(z*)[z_L+ζ_{y'},ζ_y]=−hZ_L′(h)y₀+const·⟨ψ_y⟩ if ⟨ψ_{y'}⟩=0. Differentiate DF(z)ζ_y at z* along z_L+ζ_{y'} with Lemma 5. Along this path V,H=O(τ²): so the term with V′−𝒜_qH′ is O(τ²). The terms 𝒜_qδH−𝒜_q*δH contribute [𝒜_q]₁·DH(z*)ζ_y, where DH(z*)ζ_y=cos a⟨ψ_y⟩. The rest is Lemma 7. (The path of Lemma 7 also changes c,s, which does not enter Tψ−δE∘θ.)
So y has to satisfy three linear conditions with the invertible matrix of Lemma 8 (and Z_L′(h)≠0). For j=0 the right sides are 0 (mean), b₀, 0, which gives y'₀=0. F(z^{(N)}) is analytic in ε, uniformly in b₀, and vanishes to order N+1. ∎

**Choice of constants.** By Proposition 1 and (St), applied on the strip 2 with δ fixed, there is C₀ depending only on sup_{b₀}‖z₁‖₂ (not on N) with: for ε<ε(N), 𝓡 for z^{(N)} and 𝔼^{−1}𝓡 have remainder norms |ϱ|_1≤C₀ε. Put M=8C₀.

**Lemma 10 (choice of b₀).** For ε small there is b₀∈[0,1] such that d_k:=d*_k−2εb₀k^{−1}sin φ_k satisfies |d_k|≥2Mεk^{−2} for all k∈Λ₊, k≠k_L:=L+λ.
*Proof.* Let |d*_k−2cos φ_k|≤C/k and C₁=C+3. If |cos φ_k|≥C₁/k, then |d_k|≥1/k≥2Mε/k². Call the other k bad. If k<k' are bad, |sin((k'−k)a)|≤|cos φ_k|+|cos φ_{k'}|≤2C₁/k, so k'−k≥ck^{1/τ} by Lemma 1. Hence a dyadic block [2^i,2^{i+1}) contains at most 1+C2^{i(1−1/τ)} bad k, and Σ_{bad}1/k<∞. For bad k≥k₀, |sin φ_k|≥½, and the set of b₀ violating the bound has length ≤4M/k. Choose k₀ with Σ_{bad k≥k₀}4M/k<1. For the finitely many k<k₀, k≠k_L, d*_k≠0 by (R2), so the bound holds for all b₀ if ε is small. ∎
From now on b₀=b₀(ε) is this value. Thus d_k are the entries of 𝒟(κ*). Also d_{k_L}=O(ε), and for fixed k≠k_L, d_k→d*_k≠0 as ε→0.

## 6. The approximate inverse

**Proposition 2.** There are P and, for each N, ε_N>0 such that the following holds for ε<ε_N. Let z be real, (ρ,δ)-admissible with ½≤ρ−mδ, ρ≤1, 0<δ≤δ_*, with 𝔼^{−1}𝓡 having remainder norm ≤2C₀ε on the strip ρ−mδ, and ‖z−z^{(N)}‖_{1/2}≤ε². Then there is a real linear operator η(z) with
 ‖η(z)g‖_{ρ−2mδ}≤Kε^{−P}δ^{−P}‖g‖_{ρ−mδ}, ‖F′(z)η(z)g−g‖_{ρ−2mδ}≤Kε^{−P}δ^{−P}‖F(z)‖_{ρ−mδ}‖g‖_{ρ−mδ}.
(m is enlarged if necessary to allow finitely many further losses. K does not depend on ε, δ, z.)

*Proof.* Given g=(g_V,g_H,g_k,g_α), we seek δz with δγ=ψN+wγ′, Hψ=D^λQχ, and
 (i) c𝔼(𝒟(κ*)+𝓡̃)χ=H[g_V−𝒜_qg_H+δE_x], δE_x=δc+δs₁Z_{2i}(n₁)+δs₂Z_{2j}(n₁), 𝓡̃=𝔼^{−1}𝓡;
 (ii) ζψ+c_V(T_a−T_{−a})w=g_H; (iii) Dκ(γ)[δγ]=g_k; (iv) [δγ·γ*]_L=g_α.
*Error.* By Proposition 1, H Tψ=c𝕃Qχ=c𝔼(𝒟(κ*)+𝓡̃)χ+c(κ(γ)−κ*)𝔼 diag(−2k^{−1}sin φ_k)χ, and κ(γ)−κ*=k is a component of F(z). By Lemma 5, δH=g_H+H′(…), and δV−g_V is a sum of terms each containing k, H′ or V′ as a factor. So the error has the stated form once δz is bounded.

*Solution.* Split χ=χ_Le_{k_L}+χ_⊥. Let ⊥ also denote the restriction of matrices to k≠k_L. Rows k≠k_L of c^{−1}𝔼^{−1}(i) read (𝒟_⊥+𝓡̃_⊥)χ_⊥=(rhs)_⊥−𝓡̃_{⊥L}χ_L. By Lemma 10 |𝓡̃_⊥𝒟_⊥^{−1}|_ρ≤2C₀ε/(2Mε)≤1/8. So χ_⊥=𝒟_⊥^{−1}(1+𝓡̃_⊥𝒟_⊥^{−1})^{−1}(…) exists; the Neumann series costs no strip, and |d_k^{−1}|≤k²/(2Mε) costs Cε^{−1}δ^{−2}. The solution on a strip is also the solution on every smaller strip. There remain four scalar unknowns Y=(χ_L,δc,δs₁,δs₂) and four scalar equations: the row k_L of c^{−1}𝔼^{−1}(i), the solvability condition ⟨c_V^{−1}(g_H−ζψ)⟩=0 of (ii), (iii) and (iv). (In general w denotes the odd solution of (ii) after its mean has been removed; c_V^{−1}(g_H−ζψ) is even, so w is odd.) Let 𝓜 be the 4×4 matrix of this system.

*Claim:* ‖𝓜^{−1}‖≤C/ε for small ε. All entries can be computed on a fixed small strip, so fixed losses count as constants. Let g=0, |Y|≤1. First,
 ψ→ψ⁰:=χ_Lk_L^λZ_L(cos u)+ψ_y, with y₀=δc, y₁=δs₁/Z_{2i}(h), y₂=δs₂/Z_{2j}(h), as ε→0, (6.1)
in norm on a fixed strip, uniformly in Y and z. Indeed the right side of the ⊥-system is y₀̂+O(ε) in norm, where y₀̂ is supported on the degrees 0,2i,2j. The part χ⁰=𝒟_⊥^{−1}y₀̂ converges to (𝒟*_⊥)^{−1}y₀̂, which gives ψ_y because cd*_kk^{−λ}=Z_l(h). The rest χ¹ solves (𝒟_⊥+𝓡̃_⊥)χ¹=εW with ‖W‖≤C (here 𝓡̃=O(ε) is used), so ‖χ¹‖_{ρ−δ}≤C sup_ke^{−δk}ε/|d_k| with fixed δ. Since ε/|d_k|≤k²/(2M) and ε/|d_k|→0 for each fixed k, this tends to 0.
Second, let ϖ be the residual (left minus right side) of row k_L. The other rows hold exactly, so the residual of (i) is cϖ𝔼e_{k_L}, hence cϖ𝔼_{LL}=[Tψ−δE_x]_L+O(ε²) (the last term because |κ(γ)−κ*|=O(ε²)), 𝔼_{LL}=1+O(ε). Write T=C_h+εT₁+O(ε²) as operators with fixed loss, where T₁ is the derivative along γ*+εγ₁, z₁=(γ₁,…). As [C_hψ]_L=0 for *every* ψ, and δE_x=δE(x)+ε(δE_x)₁+O(ε²) with [δE]_L=0, (6.1) gives cϖ/ε→[T₁ψ⁰−(δE_x)₁]_L. By Lemma 7 this is O(1)·χ_L−hZ_L′(h)y₀.
Third, by (6.1) the other three rows converge to: 2cot a⟨ψ⁰⟩ (from ζ and c_V at γ*); Dκ(γ*) of the limit direction; and k_L^λχ_L, because N*·γ*=1, γ*′·γ*=0, [ψ_y]_L=0.
So after division of the first row by ε, 𝓜 converges to a matrix in which the last row is (k_L^λ,0,0,0) and the 3×3 block for y is invertible by Lemma 8 (removal of the mean in (ii) changes the third row only by multiples of the mean row). The convergence is uniform, which proves the claim.

Thus all unknowns are bounded by Cε^{−P}δ^{−P}‖g‖. Finally replace η(z)g (for real g) by its real part: F′(z) commutes with complex conjugation, so both estimates persist. ψ is even automatically (it is H^{−1} of a sequence) and w is odd. ∎

## 7. Newton iteration and end of the proof

Let δ_j=δ_*(j+1)^{−2}, R₀=1, R_{j+1}=R_j−4mδ_j, δ_* so small that all R_j≥¾, and also R_j−4mδ_j≥½. Put z₀=z^{(N)}, which for small ε is (1,δ_*)-admissible with all quantities O(ε), and
 v_j=−η(z_j)F(z_j), z_{j+1}=z_j+v_j, ε_j=‖F(z_j)‖_{R_j−mδ_j}.
As long as Proposition 2 applies, ‖v_j‖_{R_{j+1}}≤Kε^{−P}δ_j^{−P}ε_j. For complex |t|≤c₀δ_{j+1}^P/‖v_j‖_{R_{j+1}}, F(z_j+tv_j) is analytic and bounded by Cδ_{j+1}^{−P} (by (St)). Cauchy's estimate for the second-order Taylor remainder at t=1 and the second estimate of Proposition 2 give, with new K,P, ε_{j+1}≤Kε^{−P}2^{Pj}ε_j². Put η_j=K2^{P(j+1)}ε^{−P}ε_j (K,P large enough that also ‖v_j‖_{R_{j+1}}≤η_j). Then η_{j+1}≤η_j², and η₀≤C'_Nε^{N+1−P}. **Fix N≥3P+10** (P does not depend on N). For small ε, η_j≤ε^{(2P+8)2^j}.

The hypotheses persist: Σ‖v_j‖≤ε³. By (St) the admissibility quantities and the remainder of 𝔼^{−1}𝓡 change at step j by at most Cδ_{j+1}^{−P}‖v_j‖_{R_{j+1}}, and the sum over j is ≤ε² for small ε. So the bounds 1/4 and 2C₀ε are never exceeded (they start at O(ε) and C₀ε). Also ‖v_j‖≤c₀δ_{j+1}^P holds.

Hence z_j converges on the strip ½ to a real z_∞ with F(z_∞)=0 and ‖z_∞−z*−εz₁‖_{1/2}≤C_Nε². Let K_ε be the body of its meridian. For small ε it is C²-close to the unit ball: it is convex, of positive curvature, with analytic boundary, and contains hBⁿ in its interior since h<1. By Section 2, A_{K_ε,ξ}(h)=m₀E(arccos ξ₁) is even in ξ, i.e. A_{K_ε,ξ}(h)=A_{K_ε,ξ}(−h).

*Asymmetry.* Tangential displacements change the radial function only at second order, so R_{K_ε}(ξ)=1+ε(Z_L(ξ₁)+ψ_{y'}(ξ₁))+O(ε²) uniformly, with ψ_{y'} even and bounded. The odd part is εZ_L+O(ε²)≠0, so K_ε is not origin symmetric. If K_ε were symmetric about a point p, then p would be on the axis, p=(p₁,0), and |p₁|=O(ε). The body K_ε−p has the radial function 1+ε(Z_L+ψ_{y'})−p₁ξ₁+O(ε²), which would have to be even: εZ_L(ξ₁)−p₁ξ₁=O(ε²). This is impossible, since Z_L and Z₁ are linearly independent (L≥3). This proves Theorem 1; Theorem 2 is Theorem 1 with Lemma 2. ∎

---

## Not claimed

* Nothing for n=2, n=4, n≡1 (mod 3) or n≡2 (mod 9), except the conditional Theorem 1. For n=4 (R1) and (R3) are incompatible. For n=2 every resonance of the disc is at a rational angle.
* For a given n the ratio of t to the size of K is close to √(3/(n+2)); for t scaled the statement holds for every t>0, but no counterexample is claimed for t/size away from this resonance.
* The sections A_{K,ξ}(t) of our bodies are not claimed to be constant in ξ: nothing is claimed about the Barker–Larman problem.
* No explicit body and no explicit ε. The numerical bodies in `solve_body.py` are illustrations.

## Numerical checks (not part of the proof)

| script | what it tests |
|---|---|
| `check_operator.py` | multiplier Z_l(h) of the linearised section volume at the ball, n=3,5,6 |
| `check_kernel.py` | Lemma 4(a) for a generic non-symmetric body, n=3,5,6,7 |
| `check_variation.py` | Lemma 5 (δH and δV) at a generic non-symmetric body, n=3,5 |
| `check_reduction.py` | Proposition 1: k²·(column norm of 𝓡) stays bounded for l≤120; formula of Lemma 8 |
| `check_critical.py` | Lemma 7: value −hZ₃′(h), and zeros for modes 8, 10 |
| `val3.py`, `check_isolation.py` | Lemma 2, exact arithmetic for l≤300 (selected n) |
| `solve_body.py` | truncated Newton solution for n=3,5, ε=0.03: a non-symmetric convex body with |A(t)−A(−t)|<10^{−9} by independent quadrature |

Outputs are in the `.txt` files. Run each with a Python that has numpy and scipy.

## Credits

* The question: D. Ryabogin, V. Yaskin, A. Zvavitch (survey cited above).
* The idea to bifurcate from the ball at an isolated Legendre resonance and to correct by a Newton iteration on analytic strips is that of T. de Groot and L. Price, [*Analytic symmetric floating bodies*](https://hexagonmath.org/2610.00629v1) (AI-assisted preprint, unrefereed). We took from it: the parametrisation of the meridian by chords of constant parameter difference, the passage from Z_l(cos x) to e^{ikx}, the diagonal reduction by inverting T_a−T_{−a}, and the Neumann series against the diagonal. No statement of that paper is used as a black box. Different here: an odd resonance; the even target function E; the kernel of Lemma 4; the freezing of κ instead of excluding parameters during the iteration; Lemmas 2, 7, 8.
* J. Haddad's a posteriori scheme for the Barker–Larman problem in dimension 4 ([arXiv:2612.32525](https://arxiv.org/abs/2612.32525)) is related but not used.
* The lead (resonance of degree 3 at t=√(3/5)) is from the scouting list `scout5/TARGETS.md` in this repository.

## Remarks added after the first review

An independent AI referee rederived the arithmetic in full and the identities and estimates of Sections 2–7 by hand,
and found **no gap** ([report](../ryz19-review/REPORT.md)): Theorem 2 correct; Theorem 1 "correct as far as I can
determine". This is one reader's check of a small-divisor proof, not a formal verification and not human peer review.
A second referee on the analytic core was started afterwards.

1. **Repairs (one line each; not carried out in the text above).**
   - *Lemma 9, the Claim.* The direction ζ_y is a fixed vector, whereas Lemma 7 uses the displacement ψ_yN_τ along
     the path; at γ_τ the fixed vector has normal component ψ_y + τψ₁ + O(τ²), which gives an extra term τC_hψ₁. Its
     degree-L coefficient is Z_L(h)[ψ₁]_L = 0 by (R1), so the Claim holds; this sentence should be added.
   - *Lemma 2(ii).* q depends on the truncation M: fix one M ≥ max(j, 4) when q(ρ_j) and q(D) are compared mod 9.
     Also q(ρ_j) ≠ 0 is needed only for j ≠ 1.
2. **Weakest step.** The stability statement (St) and the "admissibility" paragraph of Section 3 assert uniform
   constants and strip losses for a finite chain of operations without listing it. The referee went through the
   chain and believes the statement, but it is a sketch: an expert should read it and Proposition 2 before any
   announcement.
3. **Points pressed.** The remainder of the linearised operator is O(εk⁻²) (the referee's quadrature: k²‖𝓡‖/η
   bounded for degrees up to 320, n = 3 and 5; without the q̂ correction it grows like k). The formula for Dκ and
   the critical coefficient −hZ₃′(h) match independent numerics. b₀ is fixed once: every iterate inverts the same
   diagonal 𝒟(κ*), and κ(γ) − κ* is a component of F. The measure argument and the Newton exponents are correct,
   and P does not depend on N. Even degrees are needed in Theorem 2 because E has only three free modes.
4. **Numerics by the referee** (80-bit floating point; evidence only). n = 3: max|A(h) − A(−h)| falls to 5·10⁻¹⁸ at
   ε = 0.01 and 2·10⁻¹⁶ at ε = 0.02, with no plateau; n = 5: about 10⁻¹⁵ at ε = 0.01 and 0.03. The odd part of the
   radial function is about ε. **The author's n = 3, ε = 0.03 example above is poor evidence** (its residual stalls
   near 2·10⁻¹⁰) and should be replaced by ε = 0.01; at ε = 0.1 the iteration does not converge, which does not
   conflict with a theorem for small ε. The coordinating session reran the referee's exact arithmetic check and its
   ε = 0.02 computation.
5. **An addition.** K_ε and −K_ε are different and A_{−K,ξ}(t) = A_{K,ξ}(−t), so the pair also answers negatively
   the two-body uniqueness problem (Problem 1.1 of arXiv:2610.10229) in these dimensions. The one-body problem
   (constant sections imply a ball) is untouched.
6. **Priority.** No earlier answer to Question 19 was found. Unresolved: a deleted Zenodo record
   (10.5281/zenodo.24800429, "A simple three-dimensional counterexample to the section-distance question"), removed
   by the repository; its content is unknown.
7. **Not checked:** explicit constants or any explicit admissible ε; a numerical solution of the full system with
   a and κ both prescribed; the original Baker–Wüstholz paper; the preprint the method is adapted from (so the credit
   statement is unverified); zbMATH; Makai–Martini–Ódor.

## Remarks added after the second review

A second independent AI referee examined the analytic core (Sections 2–7) without seeing the first report, taking
Theorem 2 as given, and found **no gap: correct with minor expository repairs**
([report](../ryz19-review2/REPORT.md)). Its verdict was written before it opened the first referee's folder. This is
still an AI review of an AI draft, not human peer review.

1. **(St) and admissibility.** The text only asserts (St). The referee lists the chain of operations and proves it
   (its report, part A.2); that proof should be inserted. The only compositions are the real shifts x ± a, which are
   isometries; θ(x) enters only as a polynomial in n₁, so there is no near-identity change of variable and no domain
   loss from one. The divisions are linear with fixed loss, because the numerators vanish by the definition of n and
   q, not only at solutions. T_a − T_{−a} is inverted three times per step (log v, q̂, w), each with loss δ^{−τ}. P
   does not depend on j, ε or N.
2. **Divisors of size εk⁻² against a remainder of size εk⁻².** 𝓡 is genuinely of size Cεk⁻², even at the solution.
   𝔼⁻¹𝓡 stays ≤ 2C₀ε with no factor δ^{−P}: it is C₀ε on a fixed strip at the seed, and the Newton increments sum to
   at most ε². Since 𝒟 is diagonal and the column index carries k⁻², the Neumann ratio is C₀/M = 1/8 with no strip
   loss. A large M is harmless in Lemma 10 (the sum of 1/k over bad k converges, so k₀(M) can be chosen for any M).
   The order of choice is not circular: P, z₁, C₀, M = 8C₀, k₀, N, ε, b₀(ε). The Jacobian of (rotation number, κ) is
   O(1) with O(1) inverse; only the degree-L row of the 4×4 matrix is O(ε), so ‖𝓜⁻¹‖ ≤ C/ε as claimed.
3. **The iteration.** The referee's count gives ‖η(z)‖ ≤ Cε⁻³δ^{−P} and e_{j+1} ≤ Aε⁻⁶B^j e_j²; the normalised
   starting error is O(C_N ε^{N−5}), so N = 20 is enough. Persistence of admissibility, reality, the exact limit,
   convexity, hB ⊂ int K and asymmetry about every point were checked.
4. **Repairs (none changes the argument; not carried out in the text above).** (i) Add Y/sin u and n₂/sin x to the
   list of inverted quantities in Section 3. (ii) Insert the proof of (St). (iii) Say that δ_j^{−P} ≤ K·2^{Pj} for
   δ_j = δ_*(j+1)⁻², where K may depend on fixed data but P does not depend on N. (iv) In Proposition 2 say that the
   O(ε²) constant depends on N, which is harmless because ε is chosen after N. (v) Justify |p₁| = O(ε) by support
   functions. (vi) The repair to the Claim of Lemma 9 found by the first referee, which the second confirms.
5. **Numerics by the second referee** (own code, floating point, illustration only). Truncated Newton for n = 3 in
   180-bit arithmetic with separate quadrature: max|A(h) − A(−h)| is 3.9·10⁻⁶, 5.2·10⁻¹², 3.9·10⁻²⁰ at truncations
   7, 19, 43 for ε = 0.01, and 4.9·10⁻⁷, 4.0·10⁻¹⁴, 6.4·10⁻²⁵ for ε = 0.005. The full system with rotation number
   and κ both prescribed converges to about 10⁻¹⁴ for n = 3 and 5. At the solution (n = 3, b₀ = 0, degrees below
   300) the smallest k²|d_k|/ε is 35 at ε = 0.01 and 70 at ε = 0.005. Caveat: for b₀ ≥ 0.5 at these ε the truncation
   is too coarse to measure C₀, and the admissible ε is probably far below 0.01 for such b₀; this does not affect a
   theorem for small ε. The coordinating session's rerun of one of these scripts was stopped at its seven-minute
   limit, so it did not reproduce these numbers.
6. **Not checked by the second referee:** Theorem 2; the quoted form of the Baker–Wüstholz theorem; literature and
   priority; explicit values of P, C₀ or an admissible ε; any interval-arithmetic computation.
