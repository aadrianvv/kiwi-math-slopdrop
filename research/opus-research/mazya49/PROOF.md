# Maz'ya's Problem 49 (§6.3): the gradient bound fails for indefinite forms; two-slope solutions; classification under bounded dyadic oscillation

**AI-generated research draft. It has not been peer reviewed.**

## 0. Question, verdict, theorems

**Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral Equations
Operator Theory 90 (2018), §6.3, p. 26 of the [author PDF](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=26):

> Let the planar domain Ω have an angle with vertex O. The Neumann problem
> Δu + a(x) u²_{x₁} + 2b(x) u_{x₁}u_{x₂} + c(x) u²_{x₂} = 0 in Ω, ∂u/∂n = 0 on ∂Ω near O, (6.3)
> is considered in [28], where an asymptotic formula for an unbounded solution is given under the assumption of the positivity of the
> quadratic form a(x)ξ² + 2b(x)ξη + c(x)η². (6.4)
> Roughly speaking, the solution has a log log r⁻¹ singularity. This asymptotic behaviour fails without positivity of the quadratic form.
> Indeed, the function u(x) = log r⁻¹ + cos θ satisfies Δu + (cos θ/(1+sin²θ))|∇u|² = 0 on ℝ²₊ as well as zero Neumann condition. This example
> suggests the following problem.
> **Problem.** *Describe the asymptotic behaviour of solutions to (6.3) without assumption of positivity of the quadratic form (6.4).*

(This is the 49th problem in the order of the survey; p. 27 of the Springer version. The regularity of a,b,c and the class of solutions are not stated there; in the printed example the coefficient is discontinuous at O.)

**Verdict: PARTIAL.** The hoped-for automatic bound r|Du| ≤ C is **false** for indefinite constant forms, and a new type of
asymptotic behaviour occurs (Theorem A). Under a bounded-oscillation condition the behaviour is completely classified, for variable
coefficients (Theorem B). A description of *all* solutions, i.e. of all those with unbounded dyadic oscillation, is **not** given.

**Notation.** Sector 0<θ<ω, 0<r<r₀, 0<ω≤2π, straight sides. Q(x) is a real symmetric 2×2 matrix; equation Δu+Du·Q Du=0. A *solution* is
u∈W^{2,q}_loc, q>2, up to the open sides, with zero Neumann data (H²_loc suffices: then Du∈L^p for all p, so Δu∈L^p). Put t=log(1/r), e=e_θ, e^⊥=e_{θ+π/2}. Since rDu=−u_t e+u_θ e^⊥,

  u_tt+u_θθ + A u_t²+2B u_t u_θ+C u_θ² = 0, u_θ=0 at θ=0,ω, A=e·Qe, B=−e·Qe^⊥, C=e^⊥·Qe^⊥. (0.1)

For constant Q: B=−A'/2, C(θ)=A(θ+π/2), C'=2B. From now on Δ and D are in the variables (t,θ), 𝒬(p)=A p₁²+2B p₁p₂+C p₂², Λ=sup|Q|. Let
K(t)=osc of u on [t−1,t+1]×[0,ω], i.e. on a dyadic-type annulus. The bound r|Du|≤C is the bound |Du|≤C in (t,θ).

**Slopes at a null ray.** Q constant, θ₀∈(0,ω) with C(θ₀)=0 and κ:=C'(θ₀)>0; that is, e^⊥_{θ₀} is a null vector of Q. (κ<0 is reduced to κ>0 by (u,Q)→(−u,−Q).) For s∈ℝ let
h=h_s solve h'=−As²−2Bsh−Ch² near θ₀ with h=1/p, p(θ₀)=0 (p'=C+2Bsp+As²p², a regular ODE, p≈κ(θ−θ₀)²/2, so h→+∞ on both sides of θ₀).
 *s is a right slope* if h_s exists on (θ₀,ω], h_s(ω)=0 and ∂_s h_s(ω)≠0. *s is a left slope* if h_s exists on [0,θ₀), h_s(0)=0, ∂_s h_s(0)≠0.
Then v₂=s₂t+φ₂(θ) (φ₂'=h, right slope) is an exact solution for θ>θ₀, φ₂→−∞ at θ₀; and v₁=s₁t+φ₁(θ) (left slope) is an exact solution for θ<θ₀, φ₁→+∞ at θ₀.

**Theorem A (two-slope solutions; the gradient bound fails).** Let Q be constant and let s₁ be a left slope and s₂ a right slope at θ₀, κ>0, with
s₁<s₂. Then there is a solution u near O such that for each small δ>0
  u = s₁t+O_δ(1) for 0≤θ≤θ₀−δ, u = s₂t+O_δ(1) for θ₀+δ≤θ≤ω, t=log(1/r)→∞.
There is c>0 with max_θ r|Du| ≥ c log²(1/r) for all small r. In particular sup r|Du|=∞.

**Proposition 1.** For every ω∈(π/2,2π] there is a nonempty open set of (indefinite) matrices Q satisfying the hypotheses of Theorem A. This includes ω=π, a
smooth boundary point. For ω≤π/2 no Q satisfies them (nor their mirror version κ<0).
 (Example, numerical: ω=π, A=0.55+cos2(θ−ψ), θ₀=2.551, ψ=2.0566: s₁≈1.7385, s₂≈4.2358.)

**Theorem B.** (i) *Let Q be bounded and measurable. Then sup r|Du|<∞ near O if and only if sup_t K(t)<∞.* In particular this holds for every bounded solution. If Q is continuous at O and Q(O) is definite, it holds for every solution.
(ii) *Let |Q(x)−Q₀|≤C₀r^α, α>0, and sup K<∞.* Let A, Ā=ω⁻¹∫₀^ωA refer to Q₀. For s≠0 let φ_s denote the solution, if any, of φ'=h, h'=−As²−2Bsh−Ch² on [0,ω], h(0)=h(ω)=0.
If Q₀≠0 there is at most one such s≠0, called s*. Exactly one of the following holds, uniformly in θ, for some δ>0, c∈ℝ:
 • u=c+O(r^δ);
 • u=Ā⁻¹log t+c+O(log t/t) (only if Ā≠0);
 • u=s*t+φ_{s*}(θ)+c+O(r^δ) (only if s* exists).
Each type allowed by the parentheses does occur for the given Q(x). If Q₀=0, then u=st+c+O(r^δ) for some s∈ℝ.
The explicit criterion for s* is: 1+s*A>0 on [0,ω], ∫₀^ω dy/(1+s*A)=ω and max_y|∫₀^y dy'/(1+s*A)−y|<π/2.

**What is new relative to the repository's note** `major-open-problems-2026-12-16/analysis/mazya-neumann-riccati-radial-gradient-classification.md`:
Theorem A, Proposition 1, Theorem B(i), the variable coefficients in B(ii), the rate O(r^δ) in the fast case. For constant Q, B(ii) is that note's theorem. Its arguments were rechecked and are rewritten below (§§5–7); no error was found in them. The note's existence proof by contraction is replaced by barriers. Theorem A shows that the assumption (1) of that note cannot be dropped.

**Not claimed.** No classification when sup K=∞: not whether every such solution is of the type of Theorem A, or of a version with several layers; no set of (Q,ω) is identified, beyond definite Q, on which sup K<∞ is automatic (for semidefinite Q≠0, and for indefinite Q with ω≤π/2, this is open here). No upper bound for r|Du| in Theorem A. Theorem A is proved for constant Q near O only.

## 1. Two compactness lemmas

**Lemma 1.** Let u solve (0.1) on [−1,1]×[0,ω], |𝒬(p)|≤Λ|p|², osc u≤K. Then |Du|≤Γ(Λ,ω,K) for |t|≤1/2.
*Proof.* If not, there are u_n with osc≤K and sup_{|t|≤1/2}|Du_n|→∞. By shrinking slightly assume u_n∈C¹ on the closed window. Let z_n maximise (1−|t|)|Du_n|, N_n=|Du_n(z_n)|, d_n=1−|t_n|; then d_nN_n→∞ and |Du_n|≤2N_n
for |t−t_n|≤d_n/2. Put w_n(z)=u_n(z_n+z/N_n)−u_n(z_n), so |Dw_n(0)|=1, |Dw_n|≤2, |Δw_n|≤Λ|Dw_n|²≤4Λ on domains which exhaust ℝ² or a half-plane {θ>−a}; in the latter case w_n has zero Neumann data on the edge and we reflect it evenly
(the reflected function has bounded Laplacian because the normal derivative vanishes, and |Δw_n|≤Λ|Dw_n|² persists). By W^{2,q} estimates w_n→w in C¹_loc(ℝ²), |Dw(0)|=1, osc w≤K. Now Δe^{Λw_n}=Λe^{Λw_n}(Δw_n+Λ|Dw_n|²)≥0, so e^{Λw} is a bounded subharmonic function on ℝ²,
hence constant. Contradiction. ∎

**Lemma 1'.** Let u solve Δu+λ𝒬(θ,Du)=0, λ∈[0,1], on [t₀,T]×[0,ω], with zero Neumann data on the sides and u=g at t=t₀,T, g smooth with g_θ=0 at θ=0,ω. Then |u|≤max|g| and |Du|≤Γ with Γ independent of λ.
*Proof.* The first claim is the maximum principle. For the second repeat the proof with z_n a maximum point of |Du_n|. Reflect in θ, so that there are no corners. If the limit domain is a half-plane {±t>−a}, a∈[0,∞), then w is C¹ up to the edge (W^{2,q} estimates up to the boundary) and equals a constant k there, because
Dg/N_n→0. The bounded functions e^{Λw}, e^{−Λw} are both subharmonic, so by Phragmén–Lindelöf e^{Λw}≤e^{Λk}, e^{−Λw}≤e^{−Λk}: w≡k, contradicting |Dw(0)|=1. ∎

**Proof of Theorem B(i).** Lemma 1 on windows gives "⇐"; "⇒" is trivial. Now let Q(O) be definite, |p·Q(O)p|≥μ|p|², and suppose |Du| is unbounded. Choose windows [t_n−1,t_n+1], t_n→∞, with sup_{|t−t_n|≤1/2}|Du|→∞. The proof of Lemma 1 (without osc bound) gives a
nonconstant w on ℝ² or on a half-plane with zero Neumann data, |Dw|≤2, |Dw(0)|=1, Δw+Dw·Q*Dw=0, where Q* is constant, a rotation of Q(O) in the frame (−e,e^⊥). So w is smooth. P=|Dw|² satisfies ΔP+2Q*Dw·DP=2|D²w|²≥(Δw)²≥μ²P², and ∂_nP=0 on the straight edge. Let P₀=sup P>0.
P−ε√(1+|z|²) (z measured from an edge point in the half-plane case) has a maximum point z_ε, P(z_ε)→P₀, and there |DP|≤ε, ΔP≤Cε. So μ²P(z_ε)²≤Cε, a contradiction as ε→0. ∎

## 2. Existence between barriers

**Lemma 2.** Let Q be bounded measurable, t₀>0, and let U₋<U₊ be continuous on [t₀,∞)×[0,ω] such that near every point U₊ is the minimum of finitely many W^{2,q}, q>2, functions Ψ ("pieces", those defined near the point) with zero Neumann data and ΔΨ+𝒬(DΨ)≤0; and U₋ is similarly a maximum of pieces with ≥0.
Then there is a solution u for t>t₀ with U₋≤u≤U₊.
*Proof.* For T>t₀+1 choose g smooth with g_θ=0 at the sides and U₋<g<U₊ at t=t₀,T. *Dirichlet problem.* On [t₀,T]×(ℝ/2ωℤ) extend everything evenly in θ (so B is odd). For v∈C¹ even let 𝒯_λ(v)=w solve Δw=−λ𝒬(θ,Dv), w=g at t=t₀,T. 𝒯_λ is compact in C¹, w is even, so w_θ=0 at the sides, and fixed points are bounded in C¹
by Lemma 1'. Leray–Schauder gives a solution u_T. *Comparison.* Suppose W=max(u_T−U₊)>0. It is attained only for t₀<t<T. At a point z₀ of the set M={u_T−U₊=W} choose an active piece Ψ. Near z₀, u_T−Ψ≤u_T−U₊≤W with equality at z₀, and u_T−Ψ satisfies a linear differential inequality Δg+b·Dg≥0
with b bounded near z₀. By the strong maximum principle (for W^{2,q}; at a side after even reflection) u_T−Ψ=W near z₀, so u_T−U₊=W near z₀. Hence M is open and closed in (t₀,T)×[0,ω], so M is everything, contradicting the end data. Thus u_T≤U₊ and likewise u_T≥U₋.
*Limit.* On compact sets the u_T are bounded uniformly in T, hence by Lemma 1 bounded in C¹ and in W^{2,q}; a subsequence converges in C¹_loc to a solution. ∎

## 3. Proof of Theorem A

Q constant, θ₀, κ>0, s₁<s₂ as stated. Write x=θ−θ₀. C denotes constants independent of t; ε(t)=t^{−3/2}, so ε'<0, |ε'|=3ε/(2t), ε''≤Cε/t².

**3.1 The profile.** For small ε>0 consider H=1/p with
  p'=C(θ)+2Bσp+(Aσ²+ε)p², p(θ₀)=ε, equivalently H'=−Aσ²−2BσH−CH²−ε, H(θ₀)=1/ε. (3.1)
At (σ,ε)=(s₂,0) this is the right profile h, finite on (θ₀,ω] with value 0 at ω, and ∂_σH(ω)≠0. H(ω) is a smooth function of (σ,ε) near (s₂,0) (solve for p on [θ₀,θ₀+δ], then for H on [θ₀+δ,ω]). By the implicit function theorem there is a smooth σ(ε), σ(0)=s₂, with H(ω)=0. Fix it.
There is δ₀>0 such that for |x|≤δ≤δ₀ and small ε, with derivatives in ε total (through σ(ε) too):
  ½(ε+κx²/2)≤p≤2(ε+κx²/2), ½≤p_ε≤2, |p_εε|≤C. (3.2)
Indeed p=ε+κx²/2+O(ε|x|+|x|³), and p_ε, p_εε solve linear ODEs with bounded coefficients and values 1, 0 at θ₀. For θ₀+δ≤θ≤ω, H, H_ε, H_εε are bounded. We fix δ so small that also B≥κ/4 on |x|≤δ and, for all small ε,
  BH ≥ 2|A|(|s₂|+1)+2|A| on |x|≤δ. (3.3)
Let Φ(θ;ε)=−∫_θ^ωH, and I(θ)=∫_θ^{θ₀+δ}p⁻² for |x|≤δ, I=0 for x≥δ. As H_ε=−p_ε/p² and H_εε=2p_ε²/p³−p_εε/p², p≥ε/2, we get for x≥−δ
  Φ_ε ≥ I/2−C₁, |Φ_ε|≤2I+C₁, |Φ_εε|≤C(1+I/ε), I≤Cε^{−3/2}. (3.4)

**3.2 The barrier Ψ₂.** Let S(t)=∫σ(ε(t'))dt' and Ψ₂(t,θ)=S(t)+Φ(θ;ε(t)), x≥−δ. Because σ(ε)−s₂=O(ε) and ∫ε dt<∞, S=s₂t+O(1).
*Claim: Ψ₂ has residual R:=ΔΨ₂+𝒬(DΨ₂)<0 for x≥−δ, t≥t₀; and ∂_θΨ₂=0 at θ=ω.* Put E=ε'Φ_ε=∂_tΨ₂−σ. By (3.1),
  R=−ε+σ'(ε)ε'+E_t+E(2Aσ+AE+2BH), E_t=ε''Φ_ε+ε'²Φ_εε. (3.5)
By (3.4) |E|≤C|ε'|(1+I)≤Ct^{−1/4}, |E_t|≤Ct⁻¹|ε'|(1+I). Let K₀=4C₁.
 (a) If I≥K₀, then |x|≤δ and E≤−|ε'|I/4<0. By (3.3), for large t, 2Aσ+AE+2BH≥BH≥c>0, so the last term of (3.5) is ≤−c|ε'|I/4, which dominates |E_t|. So R≤−ε+C|ε'|<0 for large t, as |ε'|=3ε/(2t).
 (b) If I<K₀, then |E|≤C|ε'|. Also H is bounded: for x≥δ by 3.1; for |x|≤δ, x is not ≤0 when ε is small (I would be large), and for x>0 a small value p(x)=η would by (3.2) give p≤Cη on an interval of length ~√η to the right of x (within x≤δ, once η≪δ²), so I≥cη^{−3/2}. Hence |R+ε|≤C|ε'| and R<0 for large t. ∎(Claim)

**3.3 Comparison of Ψ₂ with v₁, v₂.** For −δ≤x≤δ, |Φ|≤∫H≤C ε^{−1/2}+C=C t^{3/4}+C, so
  Ψ₂ ≥ s₂t−Ct^{3/4}−C for x≥−δ. (3.6)
For x>0: p_ε>0 gives H<h_{s₂} on (0,δ], and |H−h_{s₂}|≤Cε for x≥δ. Hence Φ≥φ₂−C (normalise φ₂(ω)=0), and
  v₂ ≤ Ψ₂+C for θ>θ₀; |Ψ₂−s₂t|≤C_{δ'} for x≥δ'. (3.7)

**3.4 The mirror barrier Ψ₁.** If u solves (0.1) then ũ(t,θ)=−u(t,ω−θ) solves (0.1) with Ã(θ)=−A(ω−θ), B̃(θ)=B(ω−θ), C̃(θ)=−C(ω−θ), the coefficients of −RQR, R the reflection exchanging the sides. Then C̃'(ω−θ₀)=κ>0, slopes change sign, left and right slopes are exchanged, subsolutions become supersolutions, and the condition s₁<s₂ is preserved.
So §3.1–3.3 give Ψ₁, defined for x≤δ, with residual >0, zero Neumann data at θ=0, and
  Ψ₁≤s₁t+Ct^{3/4}+C (x≤δ); Ψ₁≤v₁+C (θ<θ₀); |Ψ₁−s₁t|≤C_{δ'} (x≤−δ'). (3.8)

**3.5 End of the proof.** With a constant c to be chosen let
 U₊ = v₁+c for x≤−δ; min(v₁,Ψ₂)+c for −δ<x<0; Ψ₂+c for x≥0;
 U₋ = Ψ₁−c for x≤0; max(v₂,Ψ₁)−c for 0<x<δ; v₂−c for x≥δ.
At x=−δ we have Ψ₂>v₁ for t≥t₀ by (3.6) and s₁<s₂; at x→0⁻, v₁→+∞ locally uniformly in t. So U₊ is continuous and locally a minimum of admissible pieces (v₁ is an exact solution). Similarly for U₋. U₋<U₊ for t≥t₀ (t₀ independent of c≥0) if c is large: for x≤0 use Ψ₁≤v₁+C and, for −δ<x≤0, Ψ₁≤s₁t+Ct^{3/4}+C≤s₂t−Ct^{3/4}−C≤Ψ₂;
for x>0 use v₂≤Ψ₂+C and again Ψ₁≤Ψ₂. Lemma 2 gives a solution u, U₋≤u≤U₊. By (3.7), (3.8) and the definition of v₁, v₂, u=s₁t+O_δ'(1) for x≤−δ' and u=s₂t+O_δ'(1) for x≥δ', for each δ'>0.
*Gradient.* Since φ₁≤C+C/|x|, φ₂≥−C−C/x near θ₀, for x>0 small u(t,θ₀+x)−u(t,θ₀−x)≥(s₂−s₁)t−C−C/x. With x=L/t, L large, this is ≥(s₂−s₁)t/2 for large t. So max_θ|u_θ(t,·)|≥(s₂−s₁)t²/(4L). ∎

## 4. Proof of Proposition 1

**4.1 The slopes as integrals.** For s≠0 put ζ=arctan(h/s), y=θ−ζ. As −se_θ+he_θ^⊥=−(s/cosζ)e_y, the ODE for h becomes y'=1+sA(y). For s>0, h=+∞ at θ₀ means ζ=π/2, y(θ₀)=θ₀−π/2; for s<0 it means y(θ₀)=θ₀+π/2; both are zeros of A, since A(θ₀±π/2)=C(θ₀)=0, and there A'=κ>0.
So s>0 is a left slope iff θ₀>π/2, 1+sA>0 on [0,θ₀−π/2], J₁(s):=∫₀^{θ₀−π/2}dy/(1+sA)=θ₀, J₁'(s)≠0, and |ζ|<π/2 for 0≤θ<θ₀. (The derivative condition: ∂_sh=s cos⁻²ζ ∂_sζ+… at h=0 equals −s∂_sy, a nonzero multiple of J₁'.) s>0 is a right slope iff 1+sA>0 on [θ₀−π/2,ω], J₂(s):=∫_{θ₀−π/2}^ωdy/(1+sA)=ω−θ₀, J₂'(s)≠0, and |ζ|<π/2 for θ₀<θ≤ω.
After scaling, an indefinite Q with κ≠0 has A(y)=m+cos2(y−ψ), |m|<1. For m≥0 the set {A<0} consists of arcs of length ℓ=arccos m≤π/2, each followed by an arc {A>0} of length π−ℓ; κ>0 says that one negative arc ends at y=θ₀−π/2 (mod π).

**4.2 Left slopes, m=0.** Let m=0, L=θ₀−π/2∈(0,3π/2]. A(y)=sin2(y−L). J₁(0)=L<θ₀=L+π/2, J₁ is strictly convex and J₁→∞ at the right end of {s>0:1+sA>0 on [0,L]}, since A<0 just to the left of L. So there is exactly one s₁>0 with J₁(s₁)=θ₀, and J₁'(s₁)>0. We check |ζ|<π/2 for θ<θ₀; ζ=θ−y goes from 0 to π/2 (total: θ₀−L), increasing in negative arcs, decreasing in positive ones.
 • L≤π/2: ζ increases. 
 • π/2<L≤π: first a positive arc of length L−π/2, over which ζ=∫(1/(1+sA)−1)dy>−(L−π/2)≥−π/2; then ζ increases to π/2, reached only at θ₀.
 • π<L≤3π/2: a negative part of length L−π, a positive arc, a negative arc. With s₁=sinβ, 0<β<π/2, the times over full arcs are f₋=(π/2+β)/cosβ, f₊=(π/2−β)/cosβ, f₋+f₊=π/cosβ. The total time L+π/2 is at least π/cosβ+(L−π), so cosβ≥2/3 and β<0.842. On the last arc ζ gains a=f₋−π/2, so before it ζ=π/2−a=π−(π/2+β)/cosβ. The function (π/2+β)/cosβ increases in β and at cosβ=2/3 it is <3.62<3π/2; so ζ>π−3π/2=−π/2 there, which is the minimum of ζ on the last two arcs.
 At the end of the first part ζ is ≥0 and equals π/2−(π/cosβ−π)<π/2. 
So s₁ is a left slope. By 4.1 this is stable: for (m,L) near (0,L₀), L₀∈(0,3π/2], there is a left slope s₁(m,L) near s₁(0,L₀). (The condition |ζ|<π/2 is strict away from θ₀, and near θ₀, ζ'=−s₁A(y)>0 for θ<θ₀.)

**4.3 Right slopes, m>0.** Let 0<m<1 and 0<d:=ω−θ₀<arccos(−m)−π/2. Then A>0 on (θ₀−π/2,ω], J₂ decreases strictly from d+π/2 at s=0 to 0 at s=∞, so J₂(s₂)=d has exactly one solution s₂>0, J₂'(s₂)<0, and ζ decreases from π/2 to 0. So s₂ is a right slope. As A≤2, d≥(π/2)/(1+2s₂), so s₂→∞ as d→0.

**4.4 Conclusion.** Let ω∈(π/2,2π], L₀=ω−π/2∈(0,3π/2]. Fix a small m>0 so that left slopes s₁(m,L) exist and are bounded for L near L₀. Take θ₀=ω−d, L=L₀−d, and ψ determined by θ₀. For small d, s₂>s₁. All conditions are open in Q (θ₀, s₁, s₂ depend continuously on Q by the implicit function theorem).

**4.5 ω≤π/2.** Let κ>0, trace Q≥0, i.e. m≥0. A left slope s>0 requires y(θ₀)=θ₀−π/2>y(0)=0, impossible for θ₀<ω≤π/2. For s=0 the ODE is h'=−Ch², and h(0)=0 gives h≡0, impossible. A left slope s=−a<0 requires ∫₀^{θ₀+π/2}dy/(1−aA)=θ₀. The interval has length <π and ends at the end of a negative arc of length ℓ≤π/2, so {A≥0} has measure ≥θ₀ in it; on it the integrand is ≥1, and
the rest contributes a positive amount: the integral is >θ₀. So there is no left slope. If trace Q≤0 the mirror symmetry 3.4 (trace −RQR≥0) shows that there is no right slope. The case κ<0 follows by (u,Q)→(−u,−Q). ∎

## 5. Theorem B(ii): entire solutions of the frozen problem

Now |Q(x)−Q₀|≤C₀r^α and sup K<∞. By Lemma 1 |Du|≤C. A,B,C,𝒬 refer to Q₀, and
  Δu+𝒬(Du)=f, |f|≤Ce^{−αt}|Du|². (5.1)

**5.1 Cylinder lemma.** *Let g, Dg, b be bounded on t≥T, Δg+b·Dg=0, Neumann sides, b measurable. Then g converges to a constant uniformly as t→∞.* By the maximum principle M(t)=max_θg satisfies M(t)≤max(M(t'),M(t'')) for t'<t<t'', so it has a limit M_∞; the same for the minimum. Translates of g converge in C¹_loc along a sequence, those of b weak-*; the limit solves an equation of the same type and has max_θ≡M_∞, so it is
constant by the strong maximum principle. Hence M_∞=m_∞. ∎ (Also for t→−∞.)

**5.2 Profiles.** For s≠0, φ_s exists iff the criterion at the end of Theorem B holds: with y=θ−arctan(h/s) as in 4.1, y'=1+sA(y), y(0)=0, y(ω)=ω, whose inverse function is Θ_s(y)=∫₀^ydy'/(1+sA). If Q₀≠0, J(s)=Θ_s(ω) is strictly convex with J(0)=ω, so there is at most one s*≠0, and s*J'(s*)>0. (If A≡0 on the sector then Q₀=0.) For s=0 the profile is constant.

**5.3 Negative drift at s*.** Let b^∞=(2As+2Bh,2Bs+2Ch), s=s*, h=φ_s', and ρ>0, ρ'=b^∞_θρ, ∫ρ=1. Then m̄:=∫ρb^∞_t<0. Indeed j=∂_sh for the initial value problem h(0)=0 satisfies j'+b^∞_θj=−b^∞_t, j(0)=0, so m̄=−ρ(ω)j(ω). From h=s tan(ω−y_s(ω)), y_{s*}(ω)=ω, and Θ_s(y_s(ω))=ω: j(ω)=−s∂_sy_s(ω)=sJ'(s)/Θ_s'(ω)>0.
Let G''+b^∞_θG'=m̄−b^∞_t, G'(0)=G'(ω)=0 (solvable since the right side has zero ρ-mean) and X=t+G(θ). Then ΔX+b^∞·DX=m̄<0.

**5.4 Lemma 3.** *Let Q₀≠0 and let w be a solution of Δw+𝒬(Dw)=0 on ℝ×[0,ω], Neumann sides, Dw bounded. Then either w=st+φ_s+c with s∈{0,s*}, or s* exists and w_t→s* as t→−∞, w_t→0 as t→+∞. In the second case, if s*>0, P(t)=max_θw_t is strictly decreasing.*
*Proof.* For each τ, w(t+τ,θ)−w(t,θ) satisfies the hypotheses of 5.1, so it converges as t→+∞ to c(τ), additive and Lipschitz, so c(τ)=s₊τ. Hence all limits of translates of w at +∞ have the form s₊t+φ(θ), so φ=φ_{s₊} up to constants, s₊∈{0,s*}, and Dw→(s₊,φ'_{s₊}) uniformly. The same at −∞ with s₋. w is C^{2,β} up to the sides and w_t solves Lw_t=0, L=Δ+D𝒬(Dw)·D, with Neumann sides.
If s₋=s₊=s the strong maximum principle gives w_t≡s. Let s₋≠s₊. Then w_t lies strictly between them. We may assume s*>0 ((w,Q₀)→(−w,−Q₀)). *s₋=0, s₊=s* is impossible:* let g=w−s*t−φ_{s*}. Then g_t<0, g=o(t) at +∞, and Δg+b·Dg=0 with b→b^∞ uniformly. By 5.3 X is strictly superharmonic for Δ+b·D when t≥T. For ε>0 the function g−min_θg(T,·)+ε(X−min_θX(T,·)) is ≥0 at t=T and at t=T' for large T', and is superharmonic,
so ≥0 between; ε→0 gives g≥min_θg(T,·) for t≥T. But at a minimum point θ_T of g(T,·), g(T+1,θ_T)<g(T,θ_T). Contradiction. So s₋=s*, s₊=0. If P(t₁)≤P(t₂) for some t₁<t₂, then, since w_t>0 and w_t→0 at +∞, the maximum of w_t over [t₁,∞)×[0,ω] is attained at some t>t₁, so w_t is constant; contradiction. ∎

**5.5 Convergence of Du.** *If Q₀≠0 then Du→(s,φ_s') uniformly as t→∞ with s∈{0,s*}.* By (5.1) translates u(t_n+·)−u(t_n,0), t_n→∞, have limits in C¹_loc which are functions w as in 5.4. If s* does not exist, all limits are constants. Otherwise let s*>0. P(t)=max_θu_t is bounded and continuous. If liminf P<limsup P choose λ<λ' between them with 0,s*∉[λ,λ']. There are t_n→∞, τ_n>t_n with P(t_n)=λ, P(τ_n)=λ', P≥λ on [t_n,τ_n].
u_t is uniformly Hölder continuous, so τ_n−t_n≥ℓ>0. A limit w of translates by t_n has P_w(0)=λ and P_w≥λ on [0,ℓ]; it is not of the first kind in 5.4 as λ∉{0,s*}, and the second kind is excluded by strict decrease. So P(t)→s, every limit w has P_w≡s, so it is of the first kind with slope s. ∎

**5.6 Q₀=0.** Here |Δu|≤Ce^{−αt}. The mean ū(t) has ū''=O(e^{−αt}), so ū=st+c+O(e^{−αt}); v=u−ū has zero mean and |Δv|≤Ce^{−αt}, and by the kernel estimate (7.1) Dv=O(e^{−δt}). So u=st+c+O(r^δ).

## 6. The fast case s=s*

Let g=u−s*t−φ_{s*}. Then Dg→0, g=o(t), and Δg+b·Dg=f, b→b^∞ uniformly, |f|≤Ce^{−αt}. Let c₁=−m̄/2. For small η∈(0,α/2) and t≥T₀, with L=Δ+b·D: L X≤−c₁ and L(−e^{−ηX})=ηe^{−ηX}(LX−η|DX|²)≤−(ηc₁/2)e^{−ηX}. So for a large constant k and any ε>0, g−εX+ke^{−ηX} is a subsolution (L≥0) for t≥T₀.
Comparing on [T,T'], T'→∞, then ε→0:
  sup_{t≥T}g ≤ max_θg(T,·)+Ce^{−ηT}, and similarly inf_{t≥T}g ≥ min_θg(T,·)−Ce^{−ηT}. (6.1)
So g is bounded. Let D(T)=sup_{t≥T}g−inf_{t≥T}g. Apply the Harnack inequality for W^{2,q} solutions with bounded drift (after reflection) on [T,T+2]×[0,ω] to sup_{t≥T}g−g≥0 and g−inf_{t≥T}g≥0 and add: osc_θg(T+1,·)≤(1−γ)D(T)+Ce^{−αT}, γ∈(0,1) fixed. With (6.1) D(T+1)≤(1−γ)D(T)+Ce^{−ηT}. So D(T)=O(e^{−δT}) and g=c+O(r^δ).

**Existence.** Let g_±=±(1−e^{−ηX}) and Ψ_±=s*t+φ_{s*}+g_±. With L^∞=Δ+b^∞·D, the residual of Ψ₊ (including Q(x)−Q₀) is L^∞g₊+𝒬(Dg₊)+O(e^{−αt})≤−(η|m̄|/2)e^{−ηX}+Cη²e^{−2ηX}+Ce^{−αt}<0 for large t, η small (<α); that of Ψ₋ is >0 in the same way. Ψ₋<Ψ₊. Lemma 2 gives a solution between them. It has sup K<∞, so B(ii) applies, and it is of the fast type.

## 7. The case s=0, Q₀≠0

Du→0 uniformly. Let z(t)=mean of u_t over θ, v=u−ū, g(t)=max_θ|Dv(t,·)|, Π=subtraction of the angular mean. Then
  z'=−mean 𝒬(z+v_t,v_θ)+mean f, Δv=F:=−Π𝒬(z+v_t,v_θ)+Πf, |f|≤Ce^{−αt}(z²+g²).
**Kernel.** With ν_j=jπ/ω, j≥1, the bounded solution of Δv=F on t≥T is v_j(t)=e^{−ν_j(t−T)}v_j(T)−(2ν_j)⁻¹∫_T^∞[e^{−ν_j|t−q|}−e^{−ν_j(t+q−2T)}]F_j(q)dq. After one derivative ν_j⁻¹ cancels, and Cauchy–Schwarz over the modes gives
  g(t)≤Ce^{−c(t−T)}+∫_T^∞k(t−q)‖F(q)‖_∞dq, k(a)=C(1+|a|^{−1/2})e^{−c|a|} (t≥T+1; for T≤t≤T+1 increase C). (7.1)
Let c≤α. **First bound.** On t≥T, |z|+g≤ε₁ with ε₁ small. For η∈(0,c/10] let Z_η(t)=sup_{q≥T}e^{−η|q−t|}|z(q)|, V_η the same with g, E_η=e^{−η(t−T)}. Multiplying (7.1) by weights (∫k(a)e^{η|a|}da<∞), and integrating |z'|≤Cε₁(|z|+g):
 V_η≤CE_η+Cε₁(Z_η+V_η), Z_η≤|z(t)|+Cε₁η⁻¹(Z_η+V_η). So Z_η≤C(|z(t)|+E_η), and likewise at η/2, η/4. Keeping z² in (7.1): V_η≤CE_η+CZ_{η/2}²+Cε₁V_η, so g≤C(z²+E_η).
**Second bound.** Let χ''=−(A−Ā), χ'(0)=χ'(ω)=0, mean χ=0. By the first bound F(q)=z(q)²χ''+O(|z(q)|³+e^{−c'(q−T)}). For fixed t apply (7.1) to v(q)−z(t)²χ as a function of q. Its Laplacian is (z(q)²−z(t)²)χ''+O(|z(q)|³+e^{−c'(q−T)}). As |(z²)'|≤C(|z|³+E) and |z(q)|≤Ce^{(η/4)|q−t|}(|z(t)|+E_{η/4}(t)), this is O((1+|q−t|)e^{η|q−t|}(|z(t)|³+e^{−c'(t−T)})), so
  Dv=(0,z²χ')+O(|z|³+e^{−c't}) (constants depend on T). (7.2)
**Scalar equation.** Insert (7.2): the cubic term in z' is −2 mean(Bχ')z³=mean(A'χ')z³=−mean(Aχ'')z³=Var(A)z³. So
  z'=−Āz²+Var(A)z³+O(z⁴+e^{−c't}). (7.3)
*Ā≠0.* Y=Āz: Y'=−Y²+O(|Y|³+e^{−c't}), Y→0. Let q(t)=e^{−βt}, 0<β<c'/4. For late t, where |Y|≥q, −2Y²≤Y'≤−Y²/2. If Y≤−q at a late time, then Y keeps decreasing while −q increases, so Y stays ≤−q and decreasing, contradicting Y→0. If Y≥q at a late time it stays so (at Y=q, Y'≥−2q²>q'), and (1/Y)'=1+O(Y)+O(e^{−c't}Y^{−2}), so Y~1/t and then Y=1/t+O(log t/t²).
 Then ū=Ā⁻¹log t+c+O(log t/t), v=O(t^{−2}): the slow type. Otherwise |Y|≤q for all late t, and with (7.2) u=c+O(r^δ).
*Ā=0.* Var(A)>0, for A constant on [0,ω] means Q₀ a multiple of the identity, so A=Ā=0, Q₀=0. If |z|≥e^{−βt} (0<β<c'/4) at a late time, then by (7.3) |z|'≥½Var(A)|z|³>0, so |z| keeps increasing: contradiction to z→0. So |z|≤e^{−βt} for late t and u=c+O(r^δ).

**Existence of the slow type, Ā≠0.** Let z_± solve z'=−Āz²∓k|z|³ with small z_±(t₀) of the sign of Ā, k large. Then z_±=1/(Āt)+O(log t/t²). Let Ψ_±=Z_±+z_±²χ, Z_±'=z_±. Using (z²)'=O(|z|³), (z²)''=O(z⁴), the residual is z'+z²χ''+Az²+O(|z|³)+O(e^{−αt}z²)=z'+Āz²+O(|z|³), <0 for Ψ₊ and >0 for Ψ₋ for large t. Z₊−Z₋ is bounded, so after adding constants Ψ₋<Ψ₊.
Lemma 2 gives a solution between them. It has sup K<∞ and is asymptotic to Ā⁻¹log t+O(1), so it is of the slow type. The constants give the bounded type. The three types exclude each other by growth. ∎

## 8. For the referee

**Steps most likely to be wrong.**
1. The barrier claim in 3.2, the only delicate point of Theorem A: the sign of E(2BH) in the layer (it uses κ>0, H>0 and that the peak *grows*, ε'<0), and case (b).
2. Lemma 2 with the minimum of v₁ (infinite at θ₀) and Ψ₂; and U₋<U₊.
3. 4.2, the condition |ζ|<π/2 for 3π/2<ω≤2π.
4. In B(ii): the exclusion of an orbit from slope 0 to slope s* (5.4), and (7.2).

**External results used:** W^{2,q} estimates, strong maximum principle for W^{2,q}, Harnack inequality with bounded drift (Gilbarg–Trudinger, Ch. 9), Leray–Schauder (ibid. Ch. 11), Liouville and Phragmén–Lindelöf for bounded subharmonic functions in the plane and half-plane.

**Numerical evidence (floating point, not used in the proof).** `numeric_layer.py 16` solves the elliptic problem by finite differences and Newton's method for ω=π, A=0.55+cos2(θ−2.0566) (indefinite), 0≤t≤16, with end data from the two-slope ansatz; Newton converges in 5 steps. The left slope is 1.68–1.73 (s₁=1.7385), the right slope increases from 2.2 to 3.6 towards s₂=4.2358,
and max u_θ grows from 7.6 to 55, roughly like (jump)² (`numeric_layer.out`). The end datum at t=16 is imposed, so this illustrates, but does not test, persistence as t→∞. `check_barrier.py` checks Proposition 1 (including |ζ|<π/2) for seven angles 0.65π≤ω≤2π, and evaluates the residual of Ψ₂: max R/ε = −0.27, −0.74, −0.92, −0.97, −0.99 at t=10², 3·10², 10³, 3·10³, 10⁴ (`check_barrier.out`).

**Literature.** See STATUS.md. Kozlov–Maz'ya, Asymptot. Anal. 19 (1999) (the positive definite case) could not be opened in this session; statements about it here come from Maz'ya's survey, its abstract and the earlier note. The definite case of B(i) and the kernel/mean-value method of §7 should be regarded as known from that paper.
