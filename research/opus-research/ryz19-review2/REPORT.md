# Second referee report on `ryz19/PROOF.md` (analytic core: Sections 2–7)

**Verdict: CORRECT, with minor expository repairs (listed in §0). No gap found in the analytic core.**
The suspected failure (remainder of size ε k⁻² against divisors of size ε k⁻²) does not occur. The remainder of 𝔼⁻¹𝓡 is ≤ 2C₀ε *without* any δ^{−P}, M = 8C₀ is fixed before b₀, and Σ_{bad k}1/k < ∞ gives a good b₀ for every M.
Theorem 2 (arithmetic) and the Baker–Wüstholz input of Lemma 1 were taken as given.

AI-generated review, not peer reviewed. This verdict was written before opening the first referee's folder.

## 0. Repairs (none changes the argument)

1. *List of inverted quantities* (Section 3, "Admissibility"). The list omits Y(u)/sin u − 1, whose inverse is needed in N₂/Y = (N₂/sin u)/(Y/sin u) (Lemma 4(b)), and lists sin x/n₂ − 1 where the quantity to be inverted is n₂/sin x − 1. Add both. They are linear images of γ − γ* and of n₂ − sin x by Lemma 3(b), so nothing else changes.
2. *(St)* is asserted "step by step". A full proof is in A.2.
3. *Constants.* Section 7 uses δ_j^{−P} ≤ K2^{Pj} for δ_j = δ_*(j+1)^{−2}. This holds since (j+1)² ≤ (9/4)2^j. The constant K may depend on 2i, 2j, δ_*, but P depends only on the length and types of the chain. Hence fixing N ≥ 3P+10 is not circular.
4. *Prop. 2, second part of the claim.* The O(ε²) in T = C_h+εT₁+O(ε²) has a constant depending on N (through z₂). This is harmless because ε < ε_N is chosen after N. The limit matrix depends on b₀(ε) only through bounded entries in the χ_L column and has determinant ±k_L^λ·det(3×3 block), independent of b₀. So the inverse is uniform.
5. *Asymmetry.* The bound |p₁| = O(ε) needs one line: if K = 2p−K, then 2p₁ = h_K(e₁)−h_K(−e₁) = O(ε).

## A. (St), admissibility, and the strip losses

### A.1 The chain
Norms as in the text (Wiener-type, Banach algebras). "Loss p" means a factor Cδ^{−p} from strip ρ to ρ−δ. Elementary fact: sup_m |m|^p e^{−δ|m|} ≤ (p/(eδ))^p.

| step | operation | estimate |
|---|---|---|
| 1 | shifts x→x±a | isometry: \|e^{±ima}\|=1. The shifts are real, so there is no domain loss |
| 2 | ℓ²=\|γ₊−γ₋\|², ℓ^{±1}, e, n, q=n·γ_±, τ_± | products; the function (1+φ)^{±1/2} of φ=ℓ²/(4sin²a)−1 |
| 3 | θ′=e·n′, S², S^{±1}, N, 1/θ′, 1/q, c_V^{±1} | one derivative (loss 1), products, powers |
| 4 | n₂/sin x, Y/sin u, N₂/sin u and inverses | Lemma 3(b), loss 1; then (1+φ)^{−1} |
| 5 | e₀=(n(x)·γ(u)−q(x))/(cos(u−x)−cos a) | Lemma 3(a), loss ≤ 2 |
| 6 | b, g (two variables), log b, ∂ₓ log b | powers and logarithm of 1+φ; loss 1 for ∂ₓ |
| 7 | restriction F→F(x,x±a) | norm ≤ 1, since \|m+m′\| ≤ \|m\|+\|m′\| |
| 8 | log v, q̂ (inverse of T_a−T_{−a}); v=exp, e₁, σ, κ | loss τ each, see (iii) |
| 9 | matrices A_p, Ã_q, 𝕃_±, Q, 𝔼, Π_±, 𝔼⁻¹, 𝓡 | Lemma 6, see (iv) |
| 10 | H, H⁻¹, T, 𝒜, 𝒜_q; E(θ(x)) = c+s₁Z_{2i}(n₁)+s₂Z_{2j}(n₁) | ‖H⁻¹‖≤1; H has loss ≤ n; E∘θ is a **polynomial in n₁** |

**(i) Divisions.** I re-proved Lemma 3(a). For fixed k put c_m=F_{k−m,m}. Then Σc_mζ^m vanishes at ζ₀=e^{±ia}, and the quotient by ζ−ζ₀ has coefficients d_j=Σ_{m>j}c_mζ₀^{m−j−1}=−Σ_{m≤j}c_mζ₀^{m−j−1}. The weight w(m)=|k−m|+|m| is constant on the interval between 0 and k and monotone outside it. So w(m)≥w(j) for m>j≥min(0,k), and also for m≤j<min(0,k). With the first formula for j≥min(0,k) and the second otherwise, each c_m is used at most |m−min(0,k)| ≤ |m|+|k−m| times. Hence Σ_j|d_j|e^{(ρ−δ)w(j)} ≤ Σ_m|c_m|w(m)e^{(ρ−δ)w(m)} ≤ (eδ)^{−1}Σ|c_m|e^{ρw(m)}. The second root still divides, because e^{ia}≠e^{−ia}. The estimate is *linear* in F, with no condition on the meridian, so it is uniform near the ball. The numerators vanish identically at u=x±a by the definition of n and q, not only when F(z)=0. n₂, Y, N₂ are odd and 2π-periodic, so they vanish at 0 and π.

**(ii) Compositions.** The only compositions are the real shifts x±a. There is *no* composition with a near-identity change of variable anywhere: chords are parametrised by the parameter, θ(x) enters only through n=(cos θ, sin θ), and E is a polynomial in cos θ=n₁. Thus the usual domain loss from conjugations is absent. The conjugation by Q is multiplication by symbols, not a change of variable.

**(iii) Diophantine inversions.** |2 sin(ma)|⁻¹ ≤ |m|^τ/(2γ₀), so the loss is δ^{−τ} (better than δ^{−τ−1}). It is used three times per Newton step: for log v, for q̂, and for w. Right sides: log β_−−log β_+ is odd, so has mean 0. The mean of 2(κ−r)+λ(l_+−l_−) vanishes exactly by the definition of κ. The mean in the w equation is removed by the scalar equation. Total loss per step is a fixed power, independent of j, ε, N.

**(iv) The class 𝒮_ρ, Lemma 6.** Rederived.
(a) (AB)_{jk}=Σ_i(α_{0,j−i}+α_{1,j−i}i^{−1}+ϱ^A_{ji}i^{−2})(β_{0,i−k}+β_{1,i−k}k^{−1}+ϱ^B_{ik}k^{−2}). For i,k≥½, k/i≤1+2|k−i|. Therefore |i^{−1}−k^{−1}| ≤ |k−i|(1+2|k−i|)k^{−2} and i^{−2}≤(1+2|k−i|)²k^{−2}. The indices i≤λ−1 absent from Λ₊ satisfy |i−k|≥ck, so they cost (1+|i−k|)²k^{−2}. All extra factors are polynomials in |i−k| of degree ≤2, costing δ^{−2}. The symbol is (α₀β₀, α₀β₁+α₁β₀).
(b) D^{−λ}AD^λ: (k/j)^λ=1−λ(j−k)/k+O((1+|j−k|)^P k^{−2}) uniformly on Λ₊², and mα_{0,m} are the coefficients of −iα₀′. So α₁→α₁+iλα₀′.
(c) Checked: G_{k±1,k}=(k±λ)/(2k); F_p has zero symbol, since p[sin(p+1)x+sin(p−1)x]+[sin(p+1)x−sin(p−1)x]=2p sin px cos x+2cos px sin x; E_p=Σ𝒰_{p−1−i}F_i. Left multiplication preserves the column factor k^{−2}. So |A_p|_{𝒮_ρ}≤C(1+p)^Pe^{ρp} and Σ|b_{pq}|(1+p+q)^Pe^{ρ(p+q)}≤Cδ^{−P}‖b‖_{ρ+δ}.

### A.2 Proof of (St), and (v)
Let o₁,…,o_m be the objects in order. Each o_i is one of:
(L) L(o_{i′}) with L linear of loss p_i; (M) a multilinear expression of degree ≤r_i with loss p_i; (A) f(φ), φ=o_{i′}, with f analytic on |t|<1 and f fixed.
Let γ be (ρ,δ)-admissible, ρ₁≤ρ−mδ, δ₁≤δ. By induction ‖o_i(γ)‖_{ρ−iδ}≤Cδ^{−P_i}. Hence ‖o_i(γ)‖_{ρ₁}≤Cδ₁^{−P_i}, because ρ₁≤ρ−iδ and δ₁≤δ.
Put Δ_i=o_i(γ+η)−o_i(γ). *Claim:* ‖Δ_i‖_{ρ₁−iδ₁}≤Cδ₁^{−P′_i}‖η‖_{ρ₁}.
- (L): add p_i to the exponent.
- (M): telescoping gives ≤ Cδ₁^{−p_i}(max‖o‖+‖Δ‖)^{r_i−1}max‖Δ‖. The exponents are finite sums of earlier ones.
- (A): ‖φ(γ)‖≤¼ by admissibility and ‖Δφ‖≤¼ if ‖η‖_{ρ₁}≤c₀δ₁^P with P≥max P′_i. So ‖f(φ+Δφ)−f(φ)‖≤‖Δφ‖Σn|f_n|2^{1−n}.

All objects are convergent series in η, so they are analytic. Since m, the r_i and the p_i are fixed by the formulas, P is a fixed number. *Remainder of 𝓡:* 𝓡 is the sum over ± of 𝕃_±(U_±QU_±^{−1})−𝔼Π_±, times U_±. The 𝒮-norm of the difference at γ+η and γ is bounded as above. Both symbols vanish identically, so this 𝒮-norm *is* |ϱ(γ+η)−ϱ(γ)|. For 𝔼⁻¹𝓡 use the Neumann series for 𝔼⁻¹. ∎

*Persistence (v).* Let z_j be (R_j,δ_j)-admissible, R_{j+1}=R_j−4mδ_j, δ_{j+1}≤δ_j. Step i for z_{j+1} is read on the strip R_{j+1}−iδ_{j+1} ≤ R_j−iδ_j, where z_j is controlled. The norms increase by at most Cδ_{j+1}^{−P}‖v_j‖. At z₀ all φ_i are ≤C_Nε. The sum of the increments is ≤ε² (see C). So the same constants ¼ and 2C₀ε hold for all j.

## B. Propositions 1 and 2

### B.1 Proposition 1
Rederived without use of F(z)=0; it is an *identity plus remainder* at every admissible meridian.
With H C_hH^{−1}=cD^{−λ}(P₊U₊+P₋U₋), 𝕃_± has symbol c_±(β_±,(p±ir)β_±−iλ(∂ₓb)(x,x±a)): the iλp sin px in A_p gives −iλ∂ₓ, and the first-order symbol of Ã_q is 0. Conjugating Q=(v,ivq̂) by U_± gives (v(x±a), iv(x±a)q̂(x±a)). The symbol of 𝕃_±Q_±−𝔼Π_±, Π_±=c_±(1,p±iκ), 𝔼=(e₁,ie₁σ), is
 zeroth: c_±(β_±v(x±a)−e₁)=0 by (3.2);
 first/(ic_±e₁): q̂(x±a)±r−λl_±∓κ−σ, which is 0 for + by the definition of σ and 0 for − iff (3.3).
Taking the mean of (3.3), with ⟨l_−⟩=−⟨l_+⟩ from the evenness of b in (x,u)→(−x,−u), gives κ=r−λ⟨l_+⟩.
The diagonal: c_+e^{ika}−c_−e^{−ika}=2i sin φ_k, so Π₊U₊+Π₋U₋=diag(d*_k−2(κ−r)k^{−1}sin φ_k). The phase φ_k=ka−πλ/2 is that of the Gegenbauer asymptotics. A Liouville–Green computation gives p=0, r=−½λ(1−λ)cot a. My code confirms |d*_k−2cos φ_k+2r sin φ_k/k|≤Ck^{−2}.
The angle a in φ_k is *exact* because chords are parametrised by the constant shift 2a (H=0 with q=h fixes the rotation number). The k^{−1} term is the one number κ.
**Size.** 𝓡=0 at γ* and (St) with η=γ−γ* give |ϱ|≤C·dist(γ,γ*) on a fixed strip. So 𝓡 is O(ε)k^{−2}, *not small to higher order at the solution*. It is Cε with a fixed constant.

### B.2 Freezing (Lemmas 7, 8)
At the ball the relevant matrix is that of y↦(⟨ψ_y⟩, Dκ[ζ_y], y₀). It is an O(1) matrix with O(1) inverse:
if y₀=0 and ⟨ψ_y⟩=0 then ψ_y=t(Z_{2i}/μ_i−Z_{2j}/μ_j) and Dκ=−¼λ(n−4)cot a·t(Σ_i/μ_i−Σ_j/μ_j)≠0.
The mean ⟨ψ_y⟩ plays the role of the rotation number (solvability of the H-equation). Only the third condition, the L-th row, degenerates: it equals ε(−hZ_L′(h)y₀+O(1)χ_L)/c. So the full 4×4 matrix is diag(ε,1,1,1)·𝓜′ with 𝓜′ uniformly invertible, and ‖𝓜^{−1}‖≤C/ε. This is what the text claims.
I checked the weight argument of Lemma 7 (H_{2i} does not occur in H_L⊗H_L for 2i>2L), the constant −hZ_L′(h) from the scaling identity ϱ^{n−2}m(h/ϱ)Z_L(h/ϱ)/m(h), the cancellation of θ₁∂ₓδE, and the vanishing of [C_hg]_L. Lemmas 7 and 8 also agree with finite differences for n=3,5,6,9 to 5–6 digits.

### B.3 Proposition 2: the critical balance
𝓡̃=𝔼⁻¹𝓡, 𝓡̃_{jk}=ϱ̃_{jk}k^{−2}. The point is that the *column* index carries k^{−2} and 𝒟 is diagonal, so
 |𝓡̃_⊥𝒟_⊥^{−1}|_ρ ≤ sup_kΣ_j e^{ρ|j−k|}|ϱ̃_{jk}| · sup_{k≠k_L}k^{−2}/|d_k| ≤ 2C₀ε/(2Mε)=C₀/M=1/8.
No δ^{−P} occurs, for two reasons.
(1) The bound 2C₀ε is not obtained from (St) at strip loss δ_j. It is the bound C₀ε for z^{(N)} on the *fixed* strip 1, plus increments Cδ_{j+1}^{−P}‖v_j‖ whose sum is ≤ε².
(2) A diagonal matrix acts without loss in |·|_ρ, so the Neumann series converges on the full strip. Loss enters only once, through ‖𝒟_⊥^{−1}‖_{ρ→ρ−δ}≤sup_k k²e^{−δk}/(2Mε)≤Cε^{−1}δ^{−2}.
So 𝒟^{-1}𝓡 is not "small to high order"; it is a fixed contraction 1/8 because M is large. No second reduction is needed.

**Is large M compatible with Lemma 10?** Yes. For bad k (|cos φ_k|<C₁/k) the forbidden set of b₀ has length ≤ 2·(2Mε/k²)/(2ε|sin φ_k|/k) ≤ 4M/k. Two bad k<k′ satisfy |sin((k′−k)a)|≤2C₁/k, so k′−k≥ck^{1/τ}. A dyadic block has ≤1+C2^{i(1−1/τ)} of them, and Σ_{bad}1/k<∞. For *any* M choose k₀(M) with Σ_{bad,k≥k₀}4M/k<1. The finitely many k<k₀, k≠k_L have |d*_k|≥c(k₀)>0 by (R2), which beats 2Mε/k²+2ε/k for ε<ε(M). The estimate does not degenerate as ε→0 because divisor shift and threshold both scale with ε.

**Order of choice** (consistent, no circularity):
2i,2j → γ₀,τ, chain length m, P → z₁(b₀), b₀∈[0,1] → C₀ (from sup_{b₀}‖z₁‖ and the first-order dependence of 𝔼⁻¹𝓡; higher z_i enter only as ε²C_N) → M=8C₀ → k₀(M) → N≥3P+10 → ε<ε_N → b₀(ε) → iteration with κ*=r+εb₀ fixed.
𝒟(κ*) is the *same* diagonal at every step. The deviation κ(γ_j)−κ* is a component of F(z_j), so it goes to the quadratic error.

**Exponents of ε**, ‖g‖=1, suppressing δ^{−P}. With Y=0: χ_⊥=O(ε^{−1}). The four residuals are O(ε^{−1}) (in row L, 𝓡̃_{L⊥}χ_⊥=O(1)). Then Y=𝓜^{−1}(…)=O(ε^{−2}), and χ_⊥ due to Y is crudely O(ε^{−1}|Y|)=O(ε^{−3}). So ‖η(z)g‖≤Cε^{−3}δ^{−P}‖g‖.
*Error.* δk=g_k and δα=g_α exactly; δH−g_H=H′(τ₊w₋−τ₋w₊)/ℓ; δV−g_V=𝒜_q(δH−g_H)+(V′−𝒜_qH′)δθ/θ′+cH^{−1}[k𝔼 diag(−2k^{−1}sin φ_k)χ]. Every term contains H′, V′ or k. So ‖F′ηg−g‖≤Cε^{−3}δ^{−P}‖F(z)‖‖g‖, i.e. the error is quadratic, as stated.

**The claim ‖𝓜^{−1}‖≤C/ε** is the most delicate point, and it holds. The danger is χ¹=(𝒟_⊥+𝓡̃_⊥)^{−1}εW, where ε cancels against ε^{−1}k². It is resolved by ‖χ¹‖_{ρ−δ}≤C sup_k e^{−δk}ε/|d_k| with δ fixed. For k>K this is ≤Ce^{−δK/2}/M; for k≤K, k≠k_L, it is O_K(ε). So it tends to 0 (without a rate, and none is needed). Then row L: cϖ𝔼_{LL}=[Tψ−δE_x]_L+O(ε²), [C_hψ]_L=0 for every ψ, and T₁ is bounded on a fixed strip. So ϖ/ε converges. Entries of 𝓜 do not depend on the strip on which they are computed, so fixed losses are allowed.

## C. The iteration, with explicit inequalities
Take δ_j=δ₀2^{−j}, ρ₀=1, ρ_{j+1}=ρ_j−4mδ_j, 8mδ₀≤1/8, so ρ_j−mδ_j≥3/4. Let e_j=‖F(z_j)‖_{ρ_j−mδ_j}, v_j=−η(z_j)F(z_j). While Prop. 2 applies:
1. ‖v_j‖_{ρ_{j+1}}≤Kε^{−3}δ_j^{−P}e_j.
2. F(z_j)+F′(z_j)v_j=−(F′η−1)F(z_j), of norm ≤Kε^{−3}δ_j^{−P}e_j².
3. t↦F(z_j+tv_j) is analytic and ≤Cδ_{j+1}^{−P} for |t|≤T=c₀δ_{j+1}^P/‖v_j‖. By Cauchy the second-order remainder at t=1 is ≤Cδ_{j+1}^{−P}·2T^{−2}≤C′δ_{j+1}^{−3P}‖v_j‖² (T≥2).
4. So e_{j+1}≤Aε^{−6}B^je_j² with A,B depending on K,P,δ₀ only. With E_j=Aε^{−6}B^{j+1}e_j this gives E_{j+1}≤E_j², hence E_j≤E₀^{2^j}.
5. e₀≤C_Nε^{N+1} gives E₀≤ABC_Nε^{N−5}. Fix N=20 (any N with N−5≥10 suffices in this count; the text's N≥3P+10 is a cruder sufficient choice). Then take ε≤ε_N with E₀≤ε^{14}. C_N enters only through ε_N.
6. ‖v_j‖≤Kδ_j^{−P}ε^{3}E_j/A, and Σ_jδ_{j+1}^{−P}‖v_j‖≤C Σ_j2^{Pj}ε^{14·2^j}≤ε³. So admissibility (≤¼), the remainder bound (≤2C₀ε), ‖z_j−z^{(N)}‖_{1/2}≤ε² and T≥2 persist. The induction closes.
7. Reality: η(z) is replaced by its real part. F′(z) is real for real z and the norm is conjugation invariant. Parity: ψ=H^{−1}(sequence) is even, w is odd.

*Limit.* z_j converges on the strip ¾ (≥½), and F is continuous there with fixed loss, so F(z_∞)=0 exactly. V=0 and H=0 say that the plane {z·ν_{θ(x)}=h} cuts K_γ in volume m₀E(θ(x)). θ is a circle homeomorphism (θ′=1+O(ε)), so this holds for all θ. For ξ∈S^{n−1}, rotation invariance reduces to ξ=(cos θ, sin θ,0,…). E is a polynomial in cos θ of even degree parts, so E(π−θ)=E(θ), and A_{K,ξ}(−h)=A_{K,−ξ}(h)=A_{K,ξ}(h). K is C²-close to the ball (X is an analytic function of Y² near the poles), so it is convex. Its radial function is ≥1−Cε>h, so hB⊂int K.

*Asymmetry.* Let R=1+ε(Z_L+ψ_{y′})+O(ε²) uniformly (tangential terms are second order), ψ_{y′} even. Suppose K=2p−K. The centre is unique, so rotation invariance puts it on the axis, p=p₁e₁, and 2p₁=h_K(e₁)−h_K(−e₁)=O(ε). A boundary point of K−p in direction ξ has R_{K−p}(ξ)=R(ξ)−p₁ξ₁+O(ε²) (R is C¹-close to 1 with error O(ε), |p₁|=O(ε)). The odd part must vanish: εZ_L(ξ₁)−p₁ξ₁=O(ε²) uniformly. Projection onto H_L, L≥3 (orthogonal to ξ₁) gives ε‖Z_L‖²=O(ε²), false for small ε. ∎

## D. Numerics (own code; floating point, not part of any proof)
* **Truncated Newton, n=3, 180-bit arithmetic** (`d1.py`). Unknown radial function 1+r₀+εP₃+Σ_{odd l≤Λ,l≠3}r_lP_l; the odd Legendre coefficients of A_{K,θ}(h) up to Λ are set to zero. The residual max|A(h)−A(−h)| over 5 angles uses a different quadrature (slices).

| Λ | ε=0.01 | ε=0.005 |
|---|---|---|
| 7 | 3.9e−6 | 4.9e−7 |
| 13 | 5.6e−9 | 1.7e−10 |
| 19 | 5.2e−12 | 4.0e−14 |
| 25 | 7.2e−14 | 1.4e−16 |
| 31 | 5.7e−16 | 2.5e−19 |
| 43 | 3.9e−20 | 6.4e−25 |

 The decay is spectral, and faster for smaller ε. The coefficients are stable in Λ (r₀=1.686140e−5, r₅=1.7118e−6 at ε=0.01).
* **The proof's own system F(z)=0** (`d2.py`, double precision, 26 modes, n=3,5). It converges quadratically to 1e−14 from the first-order solution z₁. Direct slicing of the resulting solid (n=3, b₀=0): |A(h)−A(−h)|≤1.0e−10 (ε=0.01), 6.8e−13 (ε=0.005), against 9.4e−6 and 1.2e−6 for the first-order body.
* **Divisors at the solution** (n=3, b₀=0, l<300, l≠3): min k²|d_k|/ε=35.2 (ε=0.01) and 70.5 (ε=0.005), both at l=0. The next ones are 425/851 (l=1), 788/1576 (l=2), 1265/2531 (l=58). They scale like 1/ε, i.e. in this range the divisors are far above εk^{−2}. With the diagonal alone, l<3·10⁶ and 2M=352, all 41 sampled b₀∈[0,1] satisfy Lemma 10 for ε≤0.01 (degrees l>5).
* **Prop. 1** (`p1.py`, n=3,5,6, a generic perturbation of size ε): k²·(column sum of 𝔼⁻¹𝓡)/ε tends to a constant as ε→0 and is flat in k up to 270 (e.g. n=3: 6.773, 6.715, 6.686, 6.672 in 200≤k<270 for ε=0.02, 0.01, 0.005, 0.0025). This is the claimed O(ε)k^{−2}. At the solution with b₀=0 the measured sup_k|ϱ̃_k|/(k²|d_k|), the Neumann ratio at ρ=0, is 0.020 and 0.008.
* *Caveat.* For b₀≥0.5 the auxiliary modes 8, 10 have large high harmonics. At ε=0.01, 0.005 the 26-mode truncation is then too coarse to measure C₀: the values printed in `d2_3.txt`, `d2_5.txt` for these b₀ are truncation-dominated and some Neumann ratios exceed 1. This says that the admissible ε is much smaller than 0.01 for such b₀. It does not contradict the theorem, which is asymptotic in ε.

## What was not checked
* Theorem 2 / Lemma 2 (arithmetic), and the quoted form of Baker–Wüstholz in Lemma 1.
* Literature and novelty; the cited preprint of de Groot and Price was not consulted.
* No explicit value of P, C₀ or ε_N was computed. No rigorous (interval) numerics.
* The truncations in D do not prove existence; they illustrate it.

Scripts: `p1.py`, `p2.py`, `d1.py`, `d2.py`, `d3.py`; outputs `d1.txt`, `d2_3.txt`, `d2_5.txt`, `d3.txt`.

---

## Comparison with the first referee's report (added after the verdict above was written)
* **Same verdict.** Both reports find Theorem 1 correct up to one-line additions, and both resolve the balance 𝓡 against 𝒟^{−1} in the same way (fixed bound 2C₀ε, M=8C₀, no strip loss in the Neumann series, k₀(M) then ε then b₀). They also agree on (6.1) and on the order of constants.
* **One point I missed.** In the Claim of Lemma 9, ζ_y is a *fixed* vector, while Lemma 7 displaces by ψ_yN_τ along the path. At γ_τ the normal component of the fixed vector is ψ_y+τψ₁+O(τ²). This adds τC_hψ₁ to δV, whose degree-L coefficient is Z_L(h)[ψ₁]_L=0. I checked this and agree. The sentence should be added as **repair 6**. It affects neither Proposition 2 (which uses ψN with the current N) nor the conclusion.
* **What this report adds.** The explicit chain with loss of each step and a proof of (St) (A.1, A.2), which the first referee called the weakest step and left as an inspection; explicit ε exponents (‖η‖≤Cε^{−3}, E₀~ε^{N−5}); and a numerical solution of the complete system F(z)=0 with rotation number and κ both prescribed, listed there as not done.
* **Numerics agree** at ε=0.01, n=3 (spectral decay of the residual). I did not test ε=0.03; the first referee's caveat about that example stands on their data.
* Not rechecked by me: the arithmetic, the source quotation and the priority search in that report.
