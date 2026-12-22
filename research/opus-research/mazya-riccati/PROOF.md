# Maz'ya's §6.8 ("Problem 54"): classification of the solutions of Riccati's equation with one boundary singularity

**AI-generated research draft. It has not been peer reviewed.**

## 0. Question, verdict, theorem

**Source.** V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral
Equations Operator Theory 90 (2018), §6.8, [author PDF p. 28](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=28):

> Let Ω be a smooth, bounded planar domain and let the origin O be a point of ∂Ω. Consider the equation
> Δu + α u_x² + β u_y² = 0 in Ω, where α and β are smooth positive functions given on Ω̄. We assume that the solution u satisfies
> u = 0 on ∂Ω∖{O}.
> **Problem.** *Prove that either u = 0 on ∂Ω, or u has a logarithmic singularity at O and depends upon an arbitrary constant.*

The overline in Ω̄ is in the printed text (it is lost by text extraction). So α, β are functions of (x,y), bounded below by a positive
constant. The class of solutions is not specified; here it is the natural classical one, with no sign or growth condition.

**Verdict: SOLVED** (subject to refereeing), for all α, β smooth and positive on Ω̄, possibly different and variable.

**Setting.** A = A(x) is a symmetric 2×2 matrix, smooth on Ω̄, with eigenvalues in [μ,Λ], 0<μ≤Λ (Maz'ya: A = diag(α,β),
μ = min(α,β), Λ = max(α,β)). A *solution* is u ∈ C²(Ω)∩C(Ω̄∖{O}), real valued, with

  Δu + A∇u·∇u = 0 in Ω, u = 0 on ∂Ω∖{O}. (0.1)

Let (r,θ) be polar coordinates at O, θ measured from the tangent, 0<θ<π pointing into Ω at O. Let λ₁,λ₂ be the eigenvalues of A(O)
and κ>0 the root of (1+κλ₁)(1+κλ₂) = 4. The function φ:(0,π)→ℝ, φ(π/2)=0, is defined by an explicit ODE in §2; it depends only on A(O).

**Theorem.**
1. Every solution is ≥0. A solution bounded near O is identically 0. (So "u = 0 on ∂Ω" means u ≡ 0.)
2. If u ≢ 0, there is C = C(u) ∈ ℝ with, uniformly on θ₀ ≤ θ ≤ π−θ₀ for each θ₀>0,
   u = κ log(1/r) + φ(θ) + C + o(1), r→0.
3. For each C ∈ ℝ there is exactly one such solution u_C. If C₁<C₂ then u_{C₁}<u_{C₂} in Ω, and with c = C₂−C₁
   μ⁻¹log(1+e^{μc}(e^{μu_{C₁}}−1)) ≤ u_{C₂} ≤ Λ⁻¹log(1+e^{Λc}(e^{Λu_{C₁}}−1)).
4. For fixed p ∈ Ω, C ↦ u_C(p) is an increasing homeomorphism of ℝ onto (0,∞).

So the solutions are exactly 0 and the one-parameter family (u_C), C∈ℝ. For Maz'ya's equation (1+κα(O))(1+κβ(O)) = 4, whatever the direction of the tangent.
*Calibration:* if α=β=λ is constant, w=e^{λu} is positive harmonic, w = 1+cP (c≥0, P the Poisson kernel at O); κ=1/λ, φ=λ⁻¹log sin θ,
and the two bounds in 3 are equalities.

**Not claimed.** Nothing when α or β degenerates at O: there the statement is false (Zeraoulia, Zenodo 10.5281/zenodo.20724555 =
preprints.org 202606.1958: u = V^γ−1, α=β=((1−γ)/γ)V^{−γ}, V=1+cP; that note reads "Ω" for "Ω̄" and states
that the nondegenerate problem is left open). No rate in o(1), and no uniform expansion in the layers θ→0,π, is claimed.

**Relation to earlier notes of this repository** (`major-open-problems-2026-12-16/analysis/mazya-riccati-*.md`). Nothing is quoted from them.
The phase ODE and the formula for κ (§2) and the supersolution (7.1) also occur there and are re-derived here. Their existence theorem and
uniform profile were not refereed and are not needed. The angular ODE and the free constant go back, at the level of a formal
asymptotic solution, to Maz'ya–Slutskiĭ, Asymptot. Anal. 39 (2004).

**Plan.** §1 reduces to a half-strip. §2 homogeneous profiles. §3 gradient bound, Carleson bound, composition identity. §4 sharp edge bounds
for constant coefficients. §5 Liouville theorems. §6 every nonzero solution blows up to the profile. §7 comparison lemma and the constant C.
§8 ordering, existence, end of proof.

Throughout, **C** denotes constants depending only on the data. "Residual" of f for a matrix Q: 𝓡f = Δf+Q∇f·∇f. f is a subsolution
if 𝓡f ≥ 0, a supersolution if 𝓡f ≤ 0. Two facts are used all the time:
 (a) f+const has the same residual as f;
 (b) if 𝓡f ≥ 𝓡g then w=f−g satisfies Δw+b·∇w ≥ 0 with **b = Q(∇f+∇g)**, locally bounded inside the domain. So w obeys the weak and strong
maximum principle: it has no interior positive maximum unless constant; if limsup w ≤ 0 at all boundary points (and ends), then w ≤ 0.

## 1. First facts and reduction to a half-strip

**1.1 (Item 1 of the Theorem).** For γ>0, Δe^{γu} = γe^{γu}(γ|∇u|²−A∇u·∇u). So e^{μu} is superharmonic and e^{Λu} is subharmonic. Let D=diam Ω.
The function min(e^{μu},1)+ε log(D/|x−O|) is superharmonic with lower limit ≥1 at every point of ∂Ω, so it is ≥1; ε→0 gives u ≥ 0.
If u is bounded near O, the subharmonic function e^{Λu}−ε log(D/|x−O|) has upper limit ≤1 on ∂Ω, so u ≤ 0. Hence u ≡ 0. ∎

**1.2 Coordinates.** Take a simply connected smooth G⊂Ω that coincides with Ω near O, and a conformal map F from a half-disc
{|z|<ρ, Im z>0} into G, F(0)=O, mapping the diameter into ∂Ω; it is smooth up to the diameter (Kellogg–Warschawski). By a dilation, |F'(0)|=1.
Since DF = |F'|R with R a rotation, u∘F solves Δv+Ã∇v·∇v=0 with Ã = Rᵀ(A∘F)R: the factor |F'|² cancels. Ã is smooth up to the diameter with
the eigenvalues of A. As |x−O| = |z|(1+O(|z|)) and angles change by O(|z|), statement 2 may be proved in the variable z.
Put z = e^{−s+iθ}. The map (s,θ)↦z is again conformal up to orientation, so in Π = (s₀,∞)×(0,π)

  Δu+Q∇u·∇u = 0, u = 0 on θ=0 and θ=π, Q(s,θ) = O_θᵀÃ(z)O_θ, O_θ = (−e_r, e_θ). (1.1)

Q has eigenvalues in [μ,Λ], is Lipschitz, and |Q−Q₀(θ)| ≤ Ce^{−s}, where Q₀(θ)=O_θᵀA₀O_θ, A₀=Ã(0). Put **b** = (A₀)₂₂ = Q₀(0)_{θθ} = Q₀(π)_{θθ} and
ℓ(t) = b⁻¹log t. The *frozen* equation (Q₀ in place of Q) on ℝ×(0,π) is the constant-coefficient equation ΔV+A₀∇V·∇V=0 in the half-plane ℍ.
Statements at the edge θ=0 are also used at θ=π through θ→π−θ.

## 2. Homogeneous solutions of the frozen equation

**Lemma 2.** Let M ≥ 0 and let V = Ms+φ(θ) solve the frozen equation on ℝ×(0,π) with φ→−∞ at both ends. Then M=κ, and φ is unique up to a constant.
Conversely such φ exists for M=κ; φ' = 1/(bθ)+O(1) at 0, φ' = −1/(b(π−θ))+O(1) at π; so φ = b⁻¹log sin θ+O(1).

*Proof.* The equation is φ''+Q₀(M,φ')·(M,φ')=0. If M=0: φ' is either ≡0 or never 0 (uniqueness for the ODE), so φ is monotone, impossible.
Let M>0, p = arctan(φ'/M)∈(−π/2,π/2), ψ=θ−p, F₀(ω) = A₀e(ω)·e(ω), e(ω)=(cos ω,sin ω). In the frame (−e_r,e_θ) the vector (cos p, sin p) is
−e(θ−p), so p' = −M F₀(ψ) and

  ψ' = 1+M F₀(ψ). (2.1)

p is strictly decreasing. φ→−∞ at 0 forces p(0+)=π/2 (otherwise φ' is bounded near 0) and likewise p(π−)=−π/2. So ψ runs from −π/2 to 3π/2 and
π = ∫_{−π/2}^{3π/2} dω/(1+MF₀(ω)) = 2π/√((1+Mλ₁)(1+Mλ₂)), (2.2)
which is strictly decreasing in M; so M=κ, and ψ, hence φ', is determined. Conversely the solution of (2.1) with M=κ, ψ(0)=−π/2 has p decreasing
from π/2 to −π/2 on [0,π]; φ'=κ tan p. At θ=0, p'(0)=−κF₀(−π/2)=−κb, ψ is analytic, so κ tan p = 1/(bθ)+O(1); same at π. ∎

Normalise φ(π/2)=0 and put **U = κs+φ(θ)**. The same applies to any constant matrix B in place of A₀, in the half-plane with any boundary point as origin.

## 3. General estimates

**3.1 Composition identity.** For γ>0, a>0, z = F(u) = γ⁻¹log(1+a(e^{γu}−1)), u ≥ 0:
F' = ae^{γu}/(1+a(e^{γu}−1)) lies between 1 and a, F'' = γF'(1−F'), and

  𝓡z = F'𝓡u + F'(1−F')(γ|∇u|²−Q∇u·∇u). (3.1)

1−F' has the sign of 1−a. Hence, if 𝓡u=0: z is a **subsolution** if (a≥1, γ=μ) or (a≤1, γ=Λ), a **supersolution** if (a≥1, γ=Λ) or (a≤1, γ=μ). If only 𝓡u≤0, z is
a supersolution in the last two cases. Also z=0 where u=0, and z = u+γ⁻¹log a+o(1) as u→∞.

**3.2 Log-sums.** If 𝓡S_i ≤ 0 and S = μ⁻¹log Σe^{μS_i}, then 𝓡S ≤ 0. *Proof.* With weights p_i ∝ e^{μS_i}, Σp_i=1, and the convex form q(ξ)=Qξ·ξ−μ|ξ|²≥0:
𝓡S = Σp_i𝓡S_i − [Σp_i q(∇S_i) − q(Σp_i∇S_i)] ≤ Σp_i𝓡S_i. Constants are solutions and may be used as S_i.

**3.3 Gradient bound.** If u solves Δu+Q∇u·∇u=0 in a ball B_ρ and ρ·Lip(Q) ≤ C₀, then |∇u| ≤ C(μ,Λ,C₀)/ρ at the centre. (No bound on u is needed.)
*Proof.* u is C³ (if Q is merely Lipschitz, mollify Q or read the inequality weakly; here Q is smooth). Let w=|∇u|². From ∇Δu = −∇(Q∇u·∇u) and 2|D²u|² ≥ (Δu)² ≥ μ²w²,
Δw+2Q∇u·∇w ≥ μ²w²−C Lip(Q) w^{3/2}. At a maximum of P=χ²w, χ a cutoff, multiplying by χ² gives
μ²P² ≤ C(ρ⁻¹P^{3/2}+ρ⁻²P), so P ≤ Cρ⁻². ∎
Consequences: families of solutions, after subtracting constants, are precompact in C²_loc (bounded gradients ⇒ bounded Laplacian ⇒ C^{1,β}, then Schauder).
Limits solve the limit equation.

**3.4 Carleson bound and edge regularity.** Let u be a solution in B_{2R}(X₀)={|X−X₀|<2R, 0<Y<2R}, R·Lip(Q)≤C₀, with upper limit ≤ m at every bottom point, m∈[−∞,∞).
 (i) u ≤ max(m,u(X₀,R))+C for |X−X₀|≤R, 0<Y≤R.
 (ii) Let K be the right side of (i). For |X−X₀|≤R/2, Y≤R: e^{Λ(u−K)} ≤ e^{Λ(m−K)}+CY/R.
 (iii) If moreover u≥0, u=0 on the bottom, then sup|∇u| ≤ C(K)R⁻¹ sup u on |X−X₀|≤R/4, Y≤R/4 (sup u over |X−X₀|≤R, Y≤R).
*Proof.* Let R=1, K₀=max(m,u(X₀,1)). By 3.3, u ≤ K₀+C+C log(1/Y) for |X−X₀|≤3/2, Y≤3/2. The function v=max(e^{Λ(u−K₀)},1)−1, extended by 0 to Y≤0, is
subharmonic, and v ≤ C|Y|^{−N}. For nonnegative subharmonic v and any q>0, v(x)^q ≤ C_q⨍_{B(x,1/4)}v^q (Fefferman–Stein, Acta Math. 129 (1972), §9, Lemma 2). Take qN=1/2: v is bounded.
This is (i). (ii): e^{Λ(u−K)} is subharmonic, ≤1, with bottom values ≤e^{Λ(m−K)}: compare with the harmonic function
with these bottom values and 1 on the rest of the boundary. (iii): e^{Λu}−1 is subharmonic, so u ≤ C(K)Y sup u; on the ball of radius Y/2 at height Y the equation is Δu+(Q∇u)·∇u=0 with drift ≤C/Y by 3.3, so |∇u| ≤ CY⁻¹sup_{ball}u ≤ C(K) sup u. ∎

## 4. Sharp edge bounds for constant coefficients

Let Q be a constant matrix with eigenvalues in [μ,Λ], b=Q₂₂, c₂=Q₁₂/b, ℓ(t)=b⁻¹log t. Note that ℓ(Y+h) solves the equation for each h. Put
L₀W = ΔW+(2/Y)(W_Y+c₂W_X). For W>0, γ>0, h≥0,

  𝓡(ℓ(Y−h)+γ⁻¹log W) = (γW)⁻¹[ΔW+(2/(Y−h))(W_Y+c₂W_X)] + (γW²)⁻¹[γ⁻¹Q∇W·∇W−|∇W|²]. (4.1)

The last bracket is ≥0 for γ=μ, ≤0 for γ=Λ. Fix a=1+2|c₂|, η=1/(2a), **W = ½+aY−X²**. For |X|≤1, 0≤h<Y≤1:
ΔW+(2/(Y−h))(W_Y+c₂W_X) = −2+(2/(Y−h))(a−2c₂X) ≥ −2+2/(Y−h) ≥ 0. On 0<Y≤η: W≤1, W≤0 if |X|=1, W≥¼ if |X|≤½.

**Lemma 4.** Let V solve the constant-coefficient equation in B_{2R}(X₀), and assume
(A) V→−∞ locally uniformly at the bottom, or (B) V≥0 and V=0 on the bottom. Let N=V(X₀,R). Then for |X−X₀|≤R/2, 0<Y≤R
  (A) |V−N−ℓ(Y/R)| ≤ C; (B) N+ℓ(Y/R)−C ≤ V ≤ [N+ℓ(Y/R)]⁺+C. C depends only on Q.

*Proof.* The equation is invariant under x→Rx, so R=1, X₀=0. By 3.4(i) (m=−∞ or 0; in (B) N≥0) V ≤ N+C₁ for |X|≤1, Y≤1. By 3.3, V ≥ N−C for |X|≤1, η≤Y≤1.
*Lower bound.* On E={h<Y<η, |X|<1, W>0} let V₋ = N−C+ℓ(Y−h)+μ⁻¹log W, a subsolution by (4.1). It is −∞ on Y=h and on W=0, and ≤N−C≤V on Y=η.
So V₋≤V in E. Let h→0 and use W≥¼.
*Upper bound.* Let U_± be the profile of Lemma 2 for the matrix Q with origin at the bottom points ξ_±=(±1,0). Let
S = μ⁻¹log(e^{μ(N+C₁+U₊)}+e^{μ(N+C₁+U₋)}+e^{μ(N+C₁+ℓ(Y))}+e^{μm'}), where m'=0 in (B), m'→−∞ is a parameter in (A). By 3.2 it is a supersolution. On X=±1, U_± = κ_Q log(1/Y) ≥ 0 because
φ(π/2)=0, so S≥N+C₁≥V; the same on Y=1 since ℓ(1)=0; at the bottom S≥m'≥limsup V. So V≤S in |X|<1, 0<Y<1. For |X|≤½, Lemma 2 gives U_±≤ℓ(Y)+C.
Let m'→−∞ in (A). ∎

## 5. Liouville theorems in the half-plane (constant matrix Q)

**Lemma 5A.** If V solves the equation in ℍ and V→−∞ locally uniformly at ∂ℍ, then V=ℓ(Y)+const.

*Proof.* Lemma 4(A) for all large R gives |V−V(0,R)−ℓ(Y/R)|≤C for |X|≤R/2,Y≤R, in particular at (0,1); so g=V−ℓ(Y) satisfies |g−g(0,1)|≤C on ℍ.
**Claim:** if g is bounded with osc ω≤C₀ on {|X|<2,0<Y<2} and V=ℓ+g is a solution there, then osc of g on {|X|<½, 0<Y<η} is ≤(1−ε)ω, ε=ε(C₀,Q)>0.
Scaling invariance of the hypothesis and iteration from large scales then show that g is constant.
*Proof of the claim.* Say 0≤g≤ω. g and ω−g solve the linear equation Δf+(2Q∇ℓ+Q∇g)·∇f=0 with drift ≤C/Y (3.3), so the Harnack inequality holds on Y≥η/2.
(1) If g(0,η)≥ω/2, then g≥c₁ω on Y=η, |X|≤1. For ε₁>0 let f=c₁ωW−ε₁Y^{−1/2}. By (4.1)'s computation L₀W≥0, and L₀(Y^{−1/2}) = −¼Y^{−5/2}, so the residual of ℓ+f, which is
L₀f+Q∇f·∇f, is >0. f≤g on the top (W≤1), on |X|=1 (W≤0), and at the bottom (f→−∞, g≥0). So f≤g; ε₁→0: g≥c₁ω/4 for |X|≤½.
(2) If g(0,η)≤ω/2, then ω−g≥c₁ω on Y=η,|X|≤1. Let τ=1−e^{−Λc₁ω}∈(0,1), W̃=1−τW+ε₁Y^{−1/2}>0, f=ω+Λ⁻¹log W̃. Since L₀W̃<0, (4.1) with γ=Λ, h=0 shows that ℓ+f is a supersolution.
On the top f≥ω+Λ⁻¹log(1−τ)=ω−c₁ω≥g; on |X|=1 f≥ω; at the bottom f→∞. So g≤f; ε₁→0: g≤ω+Λ⁻¹log(1−τ/4) for |X|≤½, and τ≥c(C₀)ω. ∎

**Lemma 5B.** If V≥0 solves the equation in ℍ, V∈C(ℍ̄), V=0 on ∂ℍ, then V=b⁻¹log(1+cY) for some c≥0.

*Proof.* Assume V≢0. V is unbounded (otherwise e^{ΛV} is bounded, subharmonic, 1 on ∂ℍ, so ≤1). Let a_R=V(0,R)−ℓ(R). Lemma 4(B) at (0,1) gives V(0,1)≥a_R−C for
R≥1, so a_R is bounded above on [1,∞). It is bounded below: if a_{R_k}→−∞, R_k→∞, then for each fixed point V≤[a_{R_k}+ℓ(Y)]⁺+C→C, so V is bounded. Given (X,Y), apply Lemma 4(B) with R≥2|X|+Y+1, X₀=0:
|V−ℓ(Y)|≤C' for Y≥1 and 0≤V≤C' for Y≤1, with C' independent of X. By 3.3 and 3.4(iii) |∇V|≤C'min(1,1/Y).
Fix t∈ℝ, w=V(X+t,Y)−V(X,Y). Then |w|≤C'|t|min(1,1/Y), |w|≤C'Y, and w solves a linear equation Δw+b̂·∇w=0. If m=sup w>0, a maximising sequence has Y_n in a compact subset of (0,∞);
translating in X and passing to a limit (same class, same C') gives a function w' attaining its maximum m inside, so w'≡m, contradicting w'→0 as Y→0. So w≤0 for each t, and V=V(Y);
V''+bV'²=0, V(0)=0, V≥0 give the formula. ∎

## 6. Blow-up of a nonzero solution

Let u≢0 be a solution, in the coordinates (1.1). g(s)=u(s,π/2), H(s)=max_θu(s,θ).

**6.1.** *H is eventually nondecreasing, H→∞, g→∞, g≤H≤g+C, u≤C(1+s).* If H(s_n)≤K along some s_n→∞, the maximum principle between slices bounds u near O by a constant, so u≡0 by
1.1. So H→∞. By the maximum principle H(s)≤max(H(s₁),H(s₂)) for s₁<s<s₂; a continuous function with this property that tends to ∞ is nondecreasing for large s. 3.3 (middle angles) and 3.4(i) with m=0 (edges; g≥0) give H≤g+C. By 3.3 |g'|≤C.

**6.2 Definition.** 𝒦 is the set of all C²_loc-limits V on Σ=ℝ×(0,π) of u(s_n+s,θ)−g(s_n), s_n→∞. By 3.3 every sequence s_n→∞ has a subsequence with such a limit.
Each V∈𝒦 solves the frozen equation; V(0,π/2)=0; by 3.4(ii) (m=0, g(s_n)→∞) V→−∞ at the edges, locally uniformly in s; 𝒦 is compact, and invariant under V↦V(s+t,θ)−V(t,π/2);
s↦max_θV(s,θ) is nondecreasing by 6.1 (the edges do not contribute to the maximum, by 3.4(ii)).

**6.3 Edge behaviour in 𝒦.** Lemma 4(A), used in ℍ on boxes centred at the boundary points ±|z| with size comparable to |z|, and 3.3 give, uniformly in V∈𝒦 and s,
  |V(s,θ)−V(s,π/2)−b⁻¹log sin θ| ≤ C. (6.1)
Moreover θV_θ→1/b and θV_s→0 as θ→0, uniformly in V∈𝒦, s∈ℝ. Indeed otherwise there are V_n∈𝒦, θ_n→0 violating this at (0,θ_n) (translate in s); then V_n(θ_nX,θ_nY)−V_n(0,θ_n) converges in C²_loc(ℍ) to a solution for the
constant matrix Q₀(0), tending to −∞ at ∂ℍ by (6.1) (or 3.4(ii)); by Lemma 5A it is ℓ(Y), a contradiction.

**6.4 Lemma (wedge barrier).** Let L=Δ+b·∇ on I×(0,δ), with b_θ≥1, |b_s|≤C*b_θ. Put a=2C*+2 and assume aδ≤1. If f(s)>0, |f'|≤f, |f''|≤f, then L[f(s)(1+a(δ−θ))]≤0.
*Proof.* It equals (f''+b_sf')(1+a(δ−θ))−a b_θf ≤ f(2+2C*b_θ−ab_θ) ≤ 0. ∎

**6.5 Proposition.** 𝒦={U}. Hence, locally uniformly in σ∈ℝ, θ∈(0,π), with first derivatives, as s→∞,
  u(s+σ,θ)−g(s) → κσ+φ(θ). (6.2)
*Proof.* Let V∈𝒦, 0<h≤1, D_h=V(s+h,θ)−V(s,θ). D_h is bounded on Σ by (6.1) and 3.3, and LD_h=0 with drift b=Q₀(∇V(s+h,·)+∇V(s,·)). By 6.3 there are δ>0, C*, independent of V and h, such that for
θ<δ: b_θ≥3/(2θ)≥1, |b_s|≤C*b_θ, and aδ≤1. Then Lθ^{−1/2}=θ^{−5/2}(¾−½θb_θ)≤0. For ε>0,
D_h ≤ sup_sD_h(s,δ)+ε[θ^{−1/2}+cosh(s)(1+a(δ−θ))] in ℝ×(0,δ), by the maximum principle (6.4 with f=cosh), since the bracket is infinite at θ=0 and at s=±∞. Let ε→0: sup D_h over the wedge is ≤sup_sD_h(s,δ), and the same for −D_h
and for the other edge. Divide by h, let h→0: V_s is bounded, and its supremum and infimum over Σ are those over ℝ×[δ,π−δ].
Let M be the supremum of V_s over V∈𝒦 and Σ. By invariance and compactness of 𝒦 it is attained by some V*∈𝒦 at a point (0,θ*), δ≤θ*≤π−δ. V*_s solves ΔV*_s+2Q₀∇V*·∇V*_s=0 (differentiate in s), so
V*_s≡M by the strong maximum principle, V*=Ms+φ̃(θ), φ̃→−∞ at both ends. As max_θV* is nondecreasing, M≥0. By Lemma 2, M=κ. The same argument for the infimum m gives m=κ.
So V_s≡κ for each V∈𝒦, and V=U by Lemma 2 and V(0,π/2)=0. ∎

**6.6 Lemma (edges, for u itself).** For all ε>0, N there are δ>0, S such that for s>S, 0<θ<δ: u_θ≥N, |u_s|≤εu_θ. (At θ=π: −u_θ≥N, |u_s|≤−εu_θ.)
*Proof.* Otherwise there are points x_n=(s_n,θ_n), s_n→∞, θ_n→0, at which one inequality fails for fixed ε,N. Let u_n(X,Y)=u(s_n+θ_nX,θ_nY), λ_n=u_n(0,1). u_n solves the equation with matrix Q(s_n+θ_nX,θ_nY)→Q₀(0), on domains exhausting ℍ. Pass to subsequences.
 – λ_n→∞. By 3.3, 3.4(ii) u_n−λ_n converges in C²_loc(ℍ) to a solution tending to −∞ at ∂ℍ, which is ℓ(Y) by Lemma 5A. So θ_nu_θ(x_n)→1/b, θ_nu_s(x_n)→0. Then u_θ(x_n)→∞ and |u_s|≤εu_θ at x_n for large n: contradiction.
 – λ_n→λ∈(0,∞). By 3.4(i),(iii) u_n converges, locally uniformly on ℍ̄, to a solution V≥0 with V=0 on ∂ℍ, V(0,1)=λ, so V=b⁻¹log(1+cY), c>0 by Lemma 5B. So θ_nu_θ(x_n)→c/(b(1+c))>0, θ_nu_s(x_n)→0: same contradiction.
 – λ_n→0. The limit V vanishes at (0,1), so V≡0 by the strong maximum principle; u_n and ∇u_n tend to 0 locally uniformly on ℍ̄ by 3.4(iii). By 3.3 and Harnack for Δf+(Q∇u_n)·∇f=0, u_n≤C_ρY^{−C_ρ}λ_n on |X|,Y≤ρ. The function e^{Λu_n}−1, extended by 0, is
subharmonic and ≤Cu_n there, so the argument of 3.4(i),(ii) gives u_n≤C_ρλ_nY. Hence u_n/λ_n converges (C¹_loc in ℍ, drift →0) to a positive harmonic function in ℍ, vanishing on ∂ℍ, equal to 1 at (0,1): it is Y. So
 θ_nu_θ(x_n)=λ_n(1+o(1)), u_s(x_n)=o(u_θ(x_n)). Finally u(s,θ)≥N_sθ whenever u(s,θ)≤1 and θ≤1, with N_s→∞: the function e^{μu}−1≥0 is superharmonic, and it is ≥e^{μ(g(s)−C)}−1=:k_s on {θ=π/2, |σ−s|≤1}, so it is ≥k_s times the harmonic
measure of the top side of (s−1,s+1)×(0,π/2), which is ≥cθ at (s,θ); and e^{μu}−1≤Cu for u≤1. So u_θ(x_n)=(1+o(1))λ_n/θ_n≥½N_{s_n}→∞: contradiction. ∎

## 7. Comparison near O and the constant C

**Edge fields.** A vector field X on Π near s=∞ is in ℰ if for each ε>0 there are δ,S with X_θ≥0, |X_s|≤εX_θ for s>S, θ<δ, and correspondingly (X_θ replaced by −X_θ) near θ=π; in ℰ_∞ if also for each N, X_θ≥N there (δ,S depending on N).
Then ℰ+ℰ_∞⊂ℰ_∞; ℰ is stable under multiplication by nonnegative functions, ℰ_∞ under multiplication by functions ≥c>0. ∇u∈ℰ_∞ for each nonzero solution (6.6); ∇U∈ℰ_∞ since U_s=κ, U_θ=φ' (Lemma 2).

**Lemma 7 (comparison at O).** Let f be a subsolution and g a supersolution of (1.1) for s>S₀, w=f−g, c(s)=w(s,π/2). Assume: limsup w≤0 at the edges, locally uniformly in s; w≤C(1+s); ∇f+∇g∈ℰ_∞; and for each δ>0
  sup{|w(s+σ,θ)−c(s)| : |σ|≤1, δ≤θ≤π−δ} → 0 as s→∞. (7.0)
Then max_θw(s,·)⁺ ≤ c(s)⁺+o(1) as s→∞.

*Proof.* Lw≥0 with b=Q(∇f+∇g). With X=∇f+∇g and |X_s|≤(μ/2Λ)X_θ near θ=0: b_θ≥(μ−Λ·μ/(2Λ))X_θ=(μ/2)X_θ, |b_s|≤2ΛX_θ. So 6.4 applies for θ<δ, s>S₁ with C*=4Λ/μ (take N=2/μ), after decreasing δ so that aδ≤1. Let 0<η≤1 and
choose S>S₁ such that the quantity in (7.0) is ≤η for s≥S. Then |c(s)−c(s')|≤η(1+|s−s'|) for s,s'≥S. Fix s*>S. On θ=δ, s≥S: w≤c(s*)⁺+η(2+|s−s*|). Let K=max_θw(S,·)⁺<∞ and, for ε>0,
 f₁=η(2+(4+(s−s*)²)^{1/2}), f₂=Ke^{−(s−S)}, f₃=εe^{s}; each satisfies |f'|,|f''|≤f. By 6.4 and the maximum principle on (S,∞)×(0,δ),
 w ≤ c(s*)⁺+(f₁+f₂+f₃)(1+a(δ−θ)): this holds on θ=0, θ=δ, s=S and for s large. Let ε→0 and s=s*: w(s*,θ)≤c(s*)⁺+8η+2Ke^{−(s*−S)} for θ<δ. Same near π; for middle angles use (7.0). Let s*→∞, then η→0. ∎

**7.1 Barriers with the exact profile.** Let k∈ℝ. For γ>0 small and S₀=S₀(k) large, and for λ>0 small and K large,
  Z₊^k = γ⁻¹log(1+e^{γ(U+k)}) is a supersolution of (1.1) for s>S₀(k), (7.1)
  Z₋ = U−(K/λ)e^{−λU} is a subsolution for s>max(s₀,0). (7.2)
*Proof.* For a function f(t), t=U+k, the frozen equation for U gives
 𝓡f(U+k) = f''|∇U|²+(f'²−f')Q₀∇U·∇U+f'²(Q−Q₀)∇U·∇U. With |Q−Q₀|≤Ce^{−s}, and writing the middle and last term with Q: = f''|∇U|²+(f'²−f')Q∇U·∇U+f'(Q−Q₀)∇U·∇U.
As φ is bounded above, t≤κs+C_k, so e^{−s}≤C_ke^{−t/κ}.
(7.1): f'=1/(1+e^{−γt})<1, f''=γf'(1−f'), so 𝓡≤|∇U|²f'[−(μ−γ)(1−f')+Ce^{−s}]. Let γ≤min(μ/2,1/(2κ)). Here 1−f'≥½min(1,e^{−γt}) and e^{−s}≤e^{−S₀/2}min(1,C_ke^{−t/(2κ)})≤C_ke^{−S₀/2}min(1,e^{−γt}) (C_k≥1): the bracket is ≤0 for S₀ large.
(7.2), k=0: f'=1+G, G=Ke^{−λt}, f''=−λG; 𝓡≥|∇U|²[−λG+μG(1+G)−C(1+G)e^{−s}]≥|∇U|²(1+G)[(μ−λ)G−Ce^{−s}]. Let λ≤min(μ/2,1/κ). For t≥0 e^{−s}≤C₀'e^{−t/κ}≤C₀'e^{−λt}; for t<0 e^{−s}≤1≤e^{−λt}; so K large suffices. ∎
Z₊^k=0 at the edges, Z₋=−∞ there; in the middle Z₊^k=U+k+o(1), Z₋=U+o(1) as s→∞. ∇Z₊^k=f'∇U∈ℰ, ∇Z₋=(1+G)∇U∈ℰ_∞.

**7.2 Proposition.** For each nonzero solution u, a(s)=g(s)−κs has a finite limit C(u), as s→∞.
So by (6.2) u=κs+φ(θ)+C(u)+o(1) uniformly on [θ₀,π−θ₀]; this is statement 2.

*Proof.* In each application of Lemma 7 below, (7.0) follows from (6.2) for u and the middle asymptotics of the other functions, the growth bound from 6.1, and the ℰ_∞ condition from the remarks above and F'≥min(1,a) in 3.1.
*The limit exists in [−∞,∞].* Let a_*=liminf a<∞, and let k>a_* be real. Choose s_n→∞ with a(s_n)<k. Apply Lemma 7 to f=u, g=Z₊^k: c(s)=a(s)−k+o(1), so e_n:=max_θ(u−Z₊^k)⁺(s_n,·)→0. By the maximum principle between the slices s_n and s_m,
u−Z₊^k≤max(e_n,e_m) for s_n<s<s_m. So limsup a≤k. Hence limsup a≤a_*.
*a→+∞ is impossible.* For l>0 let z_l=μ⁻¹log(1+e^{−μl}(e^{μu}−1)): a supersolution (3.1), ≥0, 0 at the edges, u−l+o(1) in the middle, and z_l→0 pointwise as l→∞. Let s₁>max(s₀,0), D=max(0,sup_θZ₋(s₁,·)). For f=Z₋−D, g=z_l we have c(s)→−∞, so by Lemma 7
limsup_{s→∞}max_θ(f−g)≤0; also f−g≤0 at s=s₁ and at the edges. So Z₋−D≤z_l for s>s₁. l→∞: Z₋≤D, contradicting Z₋→∞.
*a→−∞ is impossible.* Let s₁>S₀(0), D=max_θu(s₁,·), z_l=μ⁻¹log(1+e^{−μl}(e^{μZ₊⁰}−1)), a supersolution by 3.1, ≥0, equal to U−l+o(1) in the middle, with gradient in ℰ. For f=u, g=z_l+D: c(s)→−∞, so by Lemma 7 and the maximum principle u≤z_l+D for s>s₁.
l→∞: u≤D there, so u is bounded and u≡0 by 1.1, a contradiction. ∎

## 8. Ordering, uniqueness, existence

**8.1 Uniqueness and order.** Let u₁,u₂ be nonzero solutions, C(u₁)≤C(u₂), w=u₁−u₂. Lemma 7 applies near O, with c(s)→C(u₁)−C(u₂)≤0; so limsup w≤0 at O, and w=0 on ∂Ω∖{O}. The maximum principle in Ω gives u₁≤u₂.
If C(u₁)=C(u₂), exchange the roles: u₁=u₂. If C(u₁)<C(u₂), then w≢0 and w<0 in Ω by the strong maximum principle.

**8.2 The bounds in statement 3.** Let c=C(u₂)−C(u₁)>0. For 0<l<c let z=μ⁻¹log(1+e^{μl}(e^{μu₁}−1)), a subsolution in all of Ω (3.1), 0 on ∂Ω∖{O}. Lemma 7 for z−u₂ (c(s)→l−c<0) and the maximum principle in Ω give z≤u₂; let l→c. For l>c, z=Λ⁻¹log(1+e^{Λl}(e^{Λu₁}−1))
is a supersolution, and in the same way u₂≤z; let l→c. In particular at p∈Ω, with t_i=u_i(p),
  (e^{Λt₂}−1)/(e^{Λt₁}−1) ≤ e^{Λc}, e^{μc} ≤ (e^{μt₂}−1)/(e^{μt₁}−1). (8.1)

**8.3 A Dirichlet problem.** *For g∈C^∞(∂Ω), g≥0, there is a unique u∈C²(Ω)∩C¹(Ω̄) with Δu+A∇u·∇u=0, u=g on ∂Ω.* Uniqueness: maximum principle.
Existence: Leray–Schauder in C¹(Ω̄) for the compact maps T_σ(v)=w, Δw=−σA∇v·∇v, w=g on ∂Ω, σ∈[0,1] (T₀ is constant). We need a C¹ bound for fixed points u, uniform in σ. First 0≤u≤max g. Since e^{σΛu} is subharmonic and e^{σμu} superharmonic,
(σμ)⁻¹log h_{μ}≤u≤(σΛ)⁻¹log h_{Λ}, h_ν being the harmonic extension of e^{σνg}; both bounds equal g on ∂Ω and have boundary gradients bounded uniformly in σ (because (e^{σνg}−1)/(σν) is bounded in C³). So |∇u|≤C on ∂Ω. By the computation of 3.3, at an interior maximum of w=|∇u|²,
σ²μ²w²≤Cσw^{3/2}, so σ|∇u|≤C there. In all cases σ|∇u|≤C in Ω. So Δu+b̂·∇u=0 with |b̂|≤C, and linear W^{2,q} theory bounds u in W^{2,q}, q>2, hence in C^{1,β}(Ω̄). ∎

**8.4 Existence of a solution with u(p)=t, for each t>0.** Let η_ε∈C^∞(∂Ω), 0≤η_ε≤1, η_ε(O)=1, supported in B(O,ε). Let u_{ε,M} be the solution of 8.3 with g=Mη_ε. By the maximum principle |u_{ε,M}−u_{ε,M'}|≤|M−M'|; u_{ε,0}=0; and e^{μu_{ε,M}}≥ the harmonic extension of e^{μMη_ε},
which tends to ∞ at p as M→∞. So there is M with u_ε:=u_{ε,M} satisfying u_ε(p)=t. By 3.3 and chains of discs the u_ε are bounded on compact subsets of Ω, uniformly in ε; by 3.4(i),(iii) (in local conformal coordinates at boundary points ≠O, once ε is small) they are bounded, with their gradients, near
compact subsets of ∂Ω∖{O}. A subsequence converges, in C²_loc(Ω) and locally uniformly on Ω̄∖{O}, to a solution u of (0.1) with u(p)=t>0.

**8.5 End of proof.** By 8.4 and 8.1 there is for each t>0 exactly one solution u with u(p)=t (two solutions are equal or strictly ordered at p); call its constant 𝒞(t). By 8.1, 𝒞 is strictly increasing on (0,∞). By (8.1), for t₁<t₂,
 e^{μ(𝒞(t₂)−𝒞(t₁))} ≤ (e^{μt₂}−1)/(e^{μt₁}−1), which gives continuity, and e^{Λ(𝒞(t₂)−𝒞(t₁))} ≥ (e^{Λt₂}−1)/(e^{Λt₁}−1), which gives 𝒞→∞ as t→∞ and 𝒞→−∞ as t→0.
So 𝒞 is an increasing homeomorphism of (0,∞) onto ℝ. This proves 3 and 4. ∎

## 9. For the referee

**Where an error would be most likely.**
1. Lemma 4, upper bound: the use of the singular profiles U_± at the two bottom corners, and Lemma 5A. These give the sharp rate b⁻¹log θ at the edges. A crude comparison (exponents μ,Λ) does not suffice, because the linearised drift at the edges is 2/θ, exactly critical.
2. 6.6, in particular the case u(x_n)→0 (points deep inside the boundary layer), and the uniformity of δ,S in Lemma 7.
3. 6.5: attainment of sup V_s over 𝒦, and the use of the monotonicity of max_θV to exclude the "regular" solution V=ℓ(Y), for which V_s=−1/b.

**External results used:** Kellogg–Warschawski; the Fefferman–Stein sub-mean-value lemma for powers of subharmonic functions; the interior Harnack inequality, W^{2,q} and Schauder estimates and maximum principles for linear equations with bounded drift (Gilbarg–Trudinger, Ch. 3, 6, 8, 9); Leray–Schauder (ibid., Ch. 11).

**What was checked.** `check.py` (exploratory, floating point; the proof does not depend on it) verifies (3.1) and (4.1) symbolically, (2.2) through the ODE, also with cross terms, the signs of the residuals of (7.1),(7.2) for one perturbed matrix, and solves the equation numerically in a truncated half-strip with
α≠β, a variable perturbation and two unrelated choices of data at the far end s=6: at s=3,4 the middle slope u_s is 0.664, 0.674 and 0.685, 0.695 (κ=0.686), and the difference of the two solutions is nearly constant over the middle angles there and keeps its sign. (For a first choice of steeper far-end data Newton's method did not converge; that choice was replaced.) Command: `python check.py`; the first two lines print `True`, line 3 prints a negative and a positive number. The isotropic constant case was compared with the explicit solution.

**Literature.** Searched 2026-12-22: web, arXiv, Crossref, OpenAlex (including the 59 works listed there as citing Maz'ya 2018), zbMATH Open, Zenodo, hexagonmath.org. Found: the formal asymptotic solution of Maz'ya–Slutskiĭ (2004); Kozlov–Maz'ya, Asymptot. Anal. 19 (1999) (Neumann problem at an angle);
Maz'ya's chapter *Strong singularities of solutions to nonlinear elliptic equations* (Springer, 2022/23; abstract only seen: it formulates "a conjecture concerning the asymptotic behaviour of solutions to the Dirichlet problem for the two-dimensional Riccati equation"); Zeraoulia's 2026 counterexample for degenerate coefficients (full text read on Zenodo).
Work on −Δu+|∇u|^q=0 with boundary singularities (Nguyen–Véron, Marcus–Nguyen, Bidaut-Véron–Garcia-Huidobro–Véron) was seen only in search results; it was not read. No classification for the present problem was found. zbMATH and arXiv queries were few, so novelty is provisional.

---

## Remarks added after the first review

A first independent AI referee rederived the flagged steps and reports **no gap** in any of the five parts (positivity
and the bounded case; the non-tangential expansion with the κ formula; existence of u_C for every real C; uniqueness,
strict order and the homeomorphism; variable coefficients and a positive-definite matrix A)
([report](../mazya-riccati-review/REPORT.md)). That pass took under ten minutes for a long nonlinear argument, so the
coordinating session has asked a **second, slower referee** to redo every lemma against the explicit isotropic family;
until it reports, treat the result as "one referee found no gap", not as settled. Neither pass is human peer review.

1. **Statement.** The page image of p. 28 prints Ω̄ with the overline, so the hypotheses match Maz'ya's. The solution
   class C²(Ω) ∩ C(Ω̄ \ {O}) is the author's reading; the source names none. In Z. Zeraoulia's counterexample
   α = β → 0 along the normal at O, so it lies outside these hypotheses.
2. **Prior work that must be credited (addition).** V. Maz'ya and A. Slutskiĭ (2004) already have the formal expansion
   with an arbitrary constant and the classification in the isotropic constant-coefficient case; they say explicitly
   that they do not investigate solvability. They mention two older announcements "without proofs": V. Maz'ya (1975)
   and V. Maz'ya–B. Plamenevskiĭ (Uspekhi Mat. Nauk 37:4 (1982), p. 101). Neither text was found; they are possible
   prior announcements. Maz'ya's 2023 chapter still calls the statement a conjecture (abstract only seen). Two earlier
   notes of this repository already claim existence for every C, the κ formula, and uniqueness within a uniform
   profile; **what is new relative to them is the classification of all solutions.**
3. **Referee's remarks on the flagged steps.** Lemma 4: the comparison closes at the two bottom corners, where the
   singular profiles U_± sit, giving the exact edge rate 1/b. Lemma 5A: L₀Y^{−1/2} = −¼Y^{−5/2}, so the critical
   drift 2/Y needs no edge data. Proposition 6.5: the anisotropic Liouville theorem is proved only for blow-up limits,
   which is all that is used. Lemma 7 is the reason equal non-tangential constants force equal solutions.
4. **Edits suggested (not made here).** Write out the bound u_n ≤ Cλ_nY in the third case of 6.6; say that A
   Lipschitz on Ω̄ suffices; make the l ≠ c step in 8.2 explicit.
5. **Numerics (referee; floating point, exploratory).** κ from shooting matches the formula to 8 decimals for three
   matrices; the exact isotropic solution is reproduced to 6.7e−5; convergence to the profile is slow (error 0.15 at
   s = 7 for one matrix); one sign change of a difference of solutions near the artificial far end is attributed to
   truncation.
6. **Not reached:** the IOS Press page of the 2004 paper beyond what is quoted, and the Springer chapter.

## Remarks added after the second review

A second independent AI referee, working without the first report, rederived or checked every numbered statement and
found **no mathematical gap** ([report](../mazya-riccati-review2/REPORT.md)). It read the first report only afterwards
and disagrees with it nowhere. Neither pass is human peer review; a specialist in elliptic PDE should read the proof.

1. **Correction (wording, R1).** Section 0 says the profile φ "depends only on A(O)". It also depends on the tangent
   direction of the boundary at O. The exponent κ does not: it depends only on the eigenvalues of A(O) (checked by
   shooting for five orientations each of two matrices).
2. **Class of solutions (R4).** The theorem is for u ∈ C²(Ω) ∩ C(Ω̄ ∖ {O}), an interpretation of the printed problem;
   it should not be quoted for weak W^{1,2} solutions.
3. **Points attacked hardest, all of which hold.** Positivity uses the bounded superharmonic function min(e^{μu}, 1)
   and so needs no control near O; growth like r^{−ε} is excluded by |∇u| ≤ C/dist, which holds with no size
   hypothesis. In Lemmas 4 and 5A, L₀Y^{−1/2} = −¼Y^{−5/2} < 0. In Proposition 6.5 the edge barrier forces the
   supremum into the middle angles and the "regular" profile is excluded by monotonicity. Lemma 7 never uses the
   expansion inside the boundary layers. Existence for every real C, including C → −∞, follows from the
   parametrisation by u(p) = t > 0 and the two-sided bound (8.1).
4. **Edits suggested (not made here).** Write out the third case of 6.6 (text in the report); state the corner-point
   comparison in Lemma 4.
5. **Tests.** No estimate is violated by the explicit isotropic family for a from 10⁻⁶ to 10³, including in the
   boundary layers. Half-strip PDE runs (constant diagonal and rotated variable coefficients) show convergence of the
   profile and agreement of solutions with matched constants; "difference tends to a constant" is only a trend for the
   small solution, and large constants were not tested.
6. **Still open for novelty:** the announcements of Maz'ya (1975) and Maz'ya–Plamenevskiĭ (1982), not found.
