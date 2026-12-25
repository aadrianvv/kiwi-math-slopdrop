# The exact modulus of continuity of local times along lines of the Brownian sheet

*AI-generated research draft. It has not been peer reviewed and has not been read by a human expert.*

**Source question.** D. Khoshnevisan, P. Révész, Z. Shi, *On the explosion of the local times along lines of Brownian
sheet*, Ann. Inst. H. Poincaré Probab. Statist. 40 (2004), 1–24
([Numdam PDF](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf)), §5, problem (1), p. 23:

> "(1) With regards to our results on the modulus of continuity of local times along lines, we mention two difficult open
> problems. […] (a) Are there corresponding lower bounds to the upper bound in Theorem 2.1? (b) Can the lim sup be replaced
> by a true limit?"

Their Theorem 2.1 is, for fixed T > 1, almost surely

  limsup_{δ→0+} sup_{1≤u,v≤T, |u−v|≤δ} |L⁰₁(W_u) − L⁰₁(W_v)| / ( {2δ log(1/δ)}^{1/4} {log(1/δ)}^{1/2} ) ≤ 4 ( sup_{u∈[1,T]} L⁰₁(W_u) )^{1/2}.

**Verdict: SOLVED (both parts, answer yes), with the exact value of the limit.** Not claimed: the local version (their
Theorem 2.4, fixed u, iterated logarithm), other levels a ≠ 0, or their problems (2)–(4).

## 1. Statement

W is the standard two-parameter Brownian sheet and W_u = W(u,·), a Brownian motion of variance rate u. As in the source,
L^a_t(W_u) is the *occupation density* of W_u on [0,t], jointly continuous in (a,t,u), u>0, and Hölder continuous in
u∈[1,T] of every order < 1/4 (Walsh; see Remark 2.4 below). Write

  ℓ_u(t) = L⁰_t(W_u),  H_u = ( ∫₀¹ (ℓ_u(1) − ℓ_u(t))² dt )^{1/2},  κ = 4 (2/27)^{1/4} ≈ 2.087.

**Theorem.** For every T>1, almost surely,

  lim_{δ→0+} sup_{u,v∈[1,T], |u−v|≤δ} |ℓ_u(1) − ℓ_v(1)| / ( δ^{1/4} (log(1/δ))^{3/4} ) = κ · sup_{u∈[1,T]} (H_u/u)^{1/2}. (1.1)

The right side is finite and strictly positive almost surely.

In the normalization of the source the limit is (4/3^{3/4}) sup_u (H_u/u)^{1/2}, with 4/3^{3/4} ≈ 1.755. Since
H_u < ℓ_u(1) whenever ℓ_u(1)>0, this is strictly smaller than the bound of Theorem 2.1: the order there is right and the
random constant is not.

**Heuristic.** Let v=u+σ, Z=W_v−W_u. By Tanaka, u(ℓ_v−ℓ_u)(1) is up to sign a martingale with bracket ≈ 4u∫|Z|dℓ_u. There are
δ^{−1+o(1)} "independent" choices of u, so events of probability δ^{1−} are available. If Z=(δ log 1/δ)^{1/2} g, at cost
E(g)=½∫g'², the best increment y δ^{1/4}(log 1/δ)^{3/4} satisfies E(g)+u y²/(8∫|g|dℓ_u)=1. Optimising over g gives (1.1).

**Notation.** Λ=log(1/δ), ρ=(δΛ)^{1/2}, Δ=δ^{1/4}Λ^{3/4}. Note ρ^{1/2}Λ^{1/2}=Δ. sgn(x)=1 for x>0 and −1 for x≤0.
"With overwhelming probability" (w.o.p.) means: with probability ≥ 1−C_q δ^q for every q, uniformly in all parameters not
explicitly fixed. γ=1/1000. For absolutely continuous g with g(0)=0, E(g)=½∫₀¹g'²; otherwise E(g)=∞. For nondecreasing
continuous ψ with ψ(0)=0: I_ψ(g)=∫₀¹|g|dψ, H_ψ=(∫₀¹(ψ(1)−ψ(t))²dt)^{1/2}.

**Lemma 1.1 (variational).** I_ψ(g) ≤ H_ψ (2E(g))^{1/2}, with equality for g'=c(ψ(1)−ψ), c≥0. For u>0, y≥0 and H_ψ>0,
inf_g [ E(g) + u y²/(8 I_ψ(g)) ] = ( y / (κ (H_ψ/u)^{1/2}) )^{4/3}.

*Proof.* |g(t)|≤∫₀ᵗ|g'|, so I_ψ(g)≤∫₀¹|g'(s)|(ψ(1)−ψ(s))ds, and Cauchy–Schwarz; equality is clear. So the infimum is
min_{e>0}(e+K e^{−1/2}) with K=u y²/(8√2 H_ψ), attained at e=(K/2)^{2/3}, with value 3(K/2)^{2/3}. It equals 1 for
K=2·3^{−3/2}, i.e. y²=16√2·3^{−3/2}H_ψ/u=κ²H_ψ/u, and scales as y^{4/3}. ∎

(At value 1 the optimum has E(g)=1/3.)

## 2. Occupation and local time estimates

**Setting (S).** On a filtered space, X_t = B_t + V_t, 0≤t≤1, where B is a Brownian motion of variance rate c∈[1,2T],
V_t=∫₀ᵗ b ds, b≥0 adapted and bounded, and for some constant A and all t, E[V_1−V_t|F_t] ≤ A ≤ 1. (A=0 means b=0.)
C denotes constants depending on T only, C_p on T and p.

**Lemma 2.1.** In (S), for every interval J of length R≤1 and every t, E[∫_t¹1{X∈J}ds | F_t] ≤ CR. Hence, for integers p≥1,
E(∫₀¹1{X∈J}ds)^p ≤ p!(CR)^p and E V_1^p ≤ p! A^p.

*Proof.* Let F be the convex C¹ function with F''=1_J and F'=±R/2 to the right/left of J. By Itô's formula,
½c E[∫_t¹1_J(X)|F_t] ≤ E[|F(X_1)−F(X_t)| | F_t] + (R/2) A ≤ (R/2)(E|B_1−B_t| + 2A). The moment bounds follow by writing the
p-th power as p! times an ordered integral and conditioning successively. ∎

The occupation densities L^x_t of X exist, are jointly continuous, and by Tanaka
c L^x_t = |X_t−x| − |x| − ∫₀ᵗ sgn(X−x)dB − ∫₀ᵗ sgn(X−x) b ds. (Continuity in x: the last integral is continuous in x because
{s: X_s=x} is Lebesgue null.) (2.1)

**Lemma 2.2.** In (S) with A ≤ δ^{1/4−γ/2}: for r ≤ δ^{1/2−γ/2}, w.o.p. D_r := sup_{|x|≤r, t≤1}|L^x_t−L^0_t| ≤ δ^{1/4−γ}. Also
E(L^0_1)^p≤C_p, so L^0_1≤δ^{−γ} w.o.p.

*Proof.* Let M^x=∫sgn(X−x)dB. By Burkholder–Davis–Gundy and Lemma 2.1, E sup_t|M^x_t−M^y_t|^p ≤ C_p|x−y|^{p/2}, so by Kolmogorov's
theorem E sup_{|x|≤r,t}|M^x_t−M^0_t|^p ≤ C_p r^{(1/2−γ')p} for any γ'>0. In (2.1) the first two terms change by at most 2|x| and
the last one by at most 2V_1. Use Lemma 2.1 for V_1 and Markov's inequality with large p. The second claim is (2.1) at x=0. ∎

For real z put 𝒥(z)=(−z,0] if z>0, 𝒥(z)=(0,−z] if z<0, 𝒥(0)=∅. Observe

  sgn(x+z)−sgn(x) = 2·1{x∈𝒥(z)} for z>0, and −2·1{x∈𝒥(z)} for z<0. (2.2)

**Lemma 2.3 (pathwise).** Let z:[0,1]→ℝ be continuous, |z|≤r, with oscillation ≤ω≤2r on every interval of length h≤1. Then
|∫₀¹1{X_t∈𝒥(z_t)}dt − ∫₀¹|z_t|dL^0_t| ≤ 5ωL^0_1 + C h^{−1} r D_{3r}.

*Proof.* Split [0,1] into at most 2/h blocks K of length ≤h and let z_K be a value of z on K. If |z_K|>ω, z has constant sign on K and the
symmetric difference of 𝒥(z_t) and 𝒥(z_K) lies in an interval of length 2ω; if |z_K|≤ω both lie in [−2ω,2ω]. By the occupation
formula the replacement of z_t by z_K costs at most 4ω(L^0(K)+2D_{3r}). Next
∫_{𝒥(z_K)}L^x(K)dx=|z_K|L^0(K)+O(2rD_{3r}), and ∫_K|z|dL^0=|z_K|L^0(K)+O(ωL^0(K)). Sum over K. ∎

**Remark 2.4 (continuity).** For X=W_u, v=u+σ, Tanaka's formula, (2.2), Lemma 2.1 conditionally on W_v−W_u, and BDG give
E|ℓ_u(t)−ℓ_v(t')|^p ≤ C_p(σ^{p/4}+|t−t'|^{p/2}), whence joint continuity and Hölder order <1/4 in u by Kolmogorov. This is the part
of Walsh's theorem that is used below. In particular the set {ℓ_u: u∈[1,T]} is almost surely a compact subset of C[0,1], and
u↦H_u is continuous. As ℓ_1(1)>0 a.s., the right side of (1.1) is positive.

**The increment identity.** Let 1≤u<v=u+σ≤T, X=W_u, Z=W_v−W_u. X and Z are independent, of rates u and σ. Put
N=∫₀¹(sgn(X+Z)−sgn X)dX. Subtracting Tanaka's formulas for W_v (rate v) and W_u,

  u(ℓ_v(1)−ℓ_u(1)) = −N + ℛ, |ℛ| ≤ |Z_1| + |∫₀¹sgn(X+Z)dZ| + σℓ_v(1). (2.3)

Z_1 and the integral (a martingale with bracket σt) are both N(0,σ). So |ℛ| ≤ δ^{1/2}Λ w.o.p. when σ≤δ, and δ^{1/2}Λ=o(Δ).

## 3. Upper bound

Fix q>1, δ_n=q^{−n}; quantities δ,Λ,ρ,Δ below are taken at δ=δ_n. Fix R>1, ε∈(0,1).

**Proposition 3.1.** There are ε'>0 and η∈(0,1/10), depending only on (T,R,ε), such that for every nondecreasing continuous ψ with
ψ(0)=0, ψ(1)≤R, almost surely for all large n: every pair u<v in [1,T]∩δ^{1+η}ℤ with v−u≤δ and ‖ℓ_u−ψ‖_∞<ε' satisfies
|ℓ_u(1)−ℓ_v(1)| ≤ (κ(H_ψ/u)^{1/2}+2ε)Δ.

*Proof.* Let y=y_u=κ(H_ψ/u)^{1/2}+ε. By (2.3) it is enough to bound, for one pair,
p_{u,v}=P(‖ℓ_u−ψ‖<ε', |N|≥u y Δ).

*Choice of constants.* For ε₁≥0 let Φ(ε₁)=inf{ e+u y²/(8(H(2e)^{1/2}+2ε₁)) : 0≤e≤3, 0≤H≤R, 1≤u≤T }, y=κ(H/u)^{1/2}+ε (value +∞ if the
denominator is 0). As ε₁↓0 these continuous functions increase to a lower semicontinuous limit on a compact set, so Φ(ε₁)→Φ(0). By
the computation in Lemma 1.1, Φ(0) ≥ inf (y/(κ(H/u)^{1/2}))^{4/3} ≥ (1+ε/(κR^{1/2}))^{4/3} > 1. Fix η and ε₁ with Φ(ε₁)≥1+8η, η<1/10.

*Nets.* 𝒮={g:E(g)≤3} is compact in C[0,1]. Let g_1,…,g_M∈𝒮 be such that every point of 𝒮 is within ε''/2 of some g_k; let B̄_k be the
closed ball of radius ε'' around g_k. Choose ε''≤1 small, then ε' small, so that (4R)ε''≤ε₁/4 and
|∫|g_k|d(ℓ−ψ)|≤ε₁/4 for all k whenever ‖ℓ−ψ‖<ε', ℓ nondecreasing, ℓ(0)=0. (Possible uniformly in ψ with ψ(1)≤R: |g_k| is Hölder-½ with
constant √6; split [0,1] into m pieces; the error is ≤ √6 m^{−1/2}(2R+1)+2m·√6·ε'.)

*Law of Z.* Write Z=ρθβ/Λ^{1/2} with β a standard Brownian motion and θ=(σ/δ)^{1/2}≤1; let g_Z=Z/ρ. Since θ𝒮⊂𝒮,
dist(g_Z,𝒮)≤dist(β/Λ^{1/2},𝒮), and by Schilder's theorem P(dist(g_Z,𝒮)≥ε''/2)≤δ² for large n. So outside probability δ²,
g_Z∈B̄_k for some k. Let e_k=inf_{B̄_k}E≤3. If 0∉B̄_k, the set {g: θg∈B̄_k for some θ∈(0,1]} is closed and E≥e_k on it; so by Schilder
P(g_Z∈B̄_k)≤exp(−Λ(e_k−η)) for n large, uniformly in θ. If 0∈B̄_k, then e_k=0 and this is trivial.

*Conditional law of N.* Given Z, N is the terminal value of a continuous martingale with bracket 4uΓ, Γ=∫₀¹1{X_t∈𝒥(Z_t)}dt, by (2.2)
and independence. W.o.p. ‖Z‖≤r:=δ^{1/2}Λ and the oscillation of Z on intervals of length h=δ^{1/20} is ≤δ^{1/2}h^{1/3}. By Lemmas 2.2
(with A=0) and 2.3, w.o.p. Γ ≤ ∫|Z|dℓ_u + ρδ^{1/100}. [Check: 5δ^{1/2}δ^{1/60}δ^{−γ} and δ^{−1/20}δ^{1/2}Λδ^{1/4−γ} are both o(ρδ^{1/100}).]
On {‖ℓ_u−ψ‖<ε', g_Z∈B̄_k} this gives Γ ≤ ρ(∫|g_k|dℓ_u+ε''(R+1)+δ^{1/100}) ≤ ρ(I_ψ(g_k)+ε₁) for n large. By the exponential
inequality P(|N|≥a, ⟨N⟩≤b | Z)≤2e^{−a²/(2b)},

P(‖ℓ_u−ψ‖<ε', |N|≥uyΔ, Γ≤ρ(I_ψ(g_k)+ε₁) | Z) ≤ 2exp(−Λ·u y²/(8(I_ψ(g_k)+ε₁))) on {g_Z∈B̄_k},

because Δ²/ρ=Λ. If g̃_k∈B̄_k has E(g̃_k)=e_k, then I_ψ(g_k)≤I_ψ(g̃_k)+ε''R≤H_ψ(2e_k)^{1/2}+ε₁. As H_ψ≤R, the total exponent for index k is
at least e_k−η+u y²/(8(H_ψ(2e_k)^{1/2}+2ε₁)) ≥ Φ(ε₁)−η ≥ 1+7η. Hence p_{u,v} ≤ 2δ²+2Mδ^{1+7η}. There are at most Cδ^{−1−2η} pairs. As
η<1/10, Σ_n δ_n^{5η} and Σ_n δ_n^{1−2η} converge, and Borel–Cantelli applies. ∎

**Conclusion of the upper bound.** Fix ω outside a null set, ε, and an integer R>1+sup_uℓ_u(1). Let ε' be as in Proposition 3.1, taken ≤ε. The
set 𝒟_R of a countable dense family of admissible ψ with ψ(1)≤R has ε'-balls covering all admissible functions; by compactness
finitely many ψ_1,…,ψ_m∈𝒟_R have balls covering {ℓ_u}. Proposition 3.1 holds for all of them simultaneously (countably many null
sets). When ‖ℓ_u−ψ_i‖<ε', |H_{ψ_i}−H_u|≤2ε'≤2ε. So, for n large, every grid pair with v−u≤δ_n has
|ℓ_u(1)−ℓ_v(1)|≤(S_ε+2ε)Δ(δ_n), S_ε=κ sup_u((H_u+2ε)/u)^{1/2}. For arbitrary u<v with v−u≤δ, δ_{n+1}<δ≤δ_n, round both down to the grid
δ_{n−1}^{1+η}ℤ (or up to within the interval if the rounding would leave [1,T]). For large n this gives grid points at distance ≤δ_{n−1}, and the
rounding error is O(δ_{n−1}^{(1+η)γ''}) with any γ''<1/4; choosing (1+η)γ''>1/4 makes it o(Δ). Therefore the limsup in (1.1) is at
most (S_ε+2ε)·limsup Δ(δ_{n−1})/Δ(δ_{n+1}) = (S_ε+2ε)q^{1/2}. Let q↓1, ε↓0 through countable sequences. ∎

## 4. Lower bound

**Data.** Fix rational numbers u₀, κ₀>0 with [u₀,u₀+κ₀]⊂[1,T], a>0, K>1, ε∈(0,1), η∈(0,1/10), and a nonnegative piecewise linear f on [0,1] with
rational nodes and values, f(0)=0, f≢0, E:=E(f)<1. Put I_u=∫₀¹f dℓ_u and

  Ω* = { for all u∈[u₀,u₀+κ₀]: E+½u a²I_u ≤ 1−4η and ℓ_u(1)≤K }.

**Proposition 4.1.** Almost surely on Ω*, liminf_{δ→0} Δ^{−1} sup_{u,v∈[1,T],|u−v|≤δ}|ℓ_u(1)−ℓ_v(1)| ≥ inf_{u∈[u₀,u₀+κ₀]} 2aI_u − 3ε.

*4.1 implies the theorem.* Fix a good ω and ε₀>0. By continuity of u↦H_u/u, choose u*∈[1,T) with (H_{u*}/u*)^{1/2}
≥ sup_u(H_u/u)^{1/2}−ε₀ and H_{u*}>0. Let ψ=ℓ_{u*} and let g≥0 be the optimiser of Lemma 1.1 with E(g)=1/3. Piecewise linear nonnegative rational f with
f(0)=0 approximate g in the norm (2E)^{1/2}, and |I_ψ(f)−I_ψ(g)|≤H_ψ(2E(f−g))^{1/2}. Choose such an f with E(f)<1 and
(8I_ψ(f)(1−E(f))/u*)^{1/2} ≥ κ(H_ψ/u*)^{1/2}−ε₀. Take a rational, slightly smaller than a* where E(f)+½u*a*²I_ψ(f)=1. At a*,
2a*I_ψ(f)=(8I_ψ(f)(1−E(f))/u*)^{1/2}. Integration by parts shows that u↦I_u is continuous, so for a rational interval [u₀,u₀+κ₀] close to or
containing u* and suitable η, K we have ω∈Ω* and inf 2aI_u ≥ κ(H_ψ/u*)^{1/2}−3ε₀. There are countably many data, so the exceptional null sets
can be united, and the liminf in (1.1) is ≥ κ sup_u(H_u/u)^{1/2}−(κ+3)ε₀−3ε. ∎

**Proof of Proposition 4.1.** c>0 denotes small constants and C large ones, depending only on the data and T. Let

  τ=δ^{1−η}, λ=aδ^{−1/4}Λ^{1/4}, F=max f, r=ρ(F+1).

Then λρ=aΔ, λ²ρ=a²Λ, λΔ=aΛ. Let s_j=u₀+2jτ, u_j=s_j+τ, v_j=u_j+δ, 0≤j<n:=⌊κ₀/(2τ)⌋; so v_j≤s_{j+1}. Let ℱ_s=σ(W_{s'}:s'≤s).

*Step 1: one block.* Drop j. Let w=W_s, Z̃=W_u−W_s, Z=W_v−W_u: independent, of rates s, τ, δ, and (Z̃,Z) is independent of ℱ_s. Put X=w+Z̃=W_u and
N as in (2.3). Let S={t: −ρf(t)<X_t≤0} and define the probability Q by the density

  D=exp( λ∫1_S dw − ½sλ²∫1_S dt + (ρ/δ)∫f'dZ − (ρ²/2δ)∫f'²dt ) (relative to P).

The integrands are bounded and adapted to the filtration (𝒢_t) of (w,Z̃,Z) in the variable t, so D is a density. Under Q,
w=B^w+V, V_t=sλ∫₀ᵗ1_S, Z=ρf+B^Z, with (B^w,Z̃,B^Z) independent Brownian motions of rates (s,τ,δ). Note (ρ²/2δ)∫f'²=ΛE.

*Drift is negligible.* X=(B^w+Z̃)+V. Let O be the essential supremum over t of E_Q[∫_t¹1{|X|≤r}|𝒢_t]≤1. The proof of Lemma 2.1 gives O≤Cr(1+sλO),
and rλ→0; hence O≤Cr and E_Q[V_1−V_t|𝒢_t]≤A:=Cλr≤δ^{1/4−γ/2}. So X and w both satisfy (S) under Q, and Lemmas 2.1–2.3 apply to both.

*Comparison of ℓ_u and ℓ_s.* W.o.p. under Q, sup_t|ℓ_u(t)−ℓ_s(t)|≤δ^{1/8}. Indeed subtract (2.1) at x=0 for X and w. W.o.p. ‖Z̃‖≤ζ:=δ^{(1−η)/2−γ},
|∫sgn(X)dZ̃|≤ζ uniformly in t, V_1≤δ^{1/4−γ}, and (u−s)ℓ_u(1)=τℓ_u(1)≤τδ^{−γ}. The remaining term ∫(sgn X−sgn w)dB^w has, as long as
|Z̃|≤ζ, bracket at most 4s∫1{|X|≤ζ}dt, whose p-th moment is ≤C_pζ^p; so it is ≤ζ^{1/2}δ^{−γ} w.o.p., and ζ^{1/2}δ^{−γ}≤δ^{0.22}. Hence
also |∫f dℓ_u−I_s|≤Cδ^{1/8}, by parts.

*Behaviour under Q.* Let 𝒲={E+½sa²I_s≤1−4η, ℓ_s(1)≤K}∈σ(w), and let G be the event

  N ≥ (2sa I_s−ε)Δ and D ≤ δ^{−(1−3η)}.

Claim: Q(G^c∩𝒲)≤Cδ^c. Fix a small ε₂>0 (depending on the data). We have ‖B^Z‖≤ε₂ρ outside Q-probability Ce^{−cΛ}=Cδ^c. Then:
 (i) 𝒥(Z_t)⊃(−ρ(f−ε₂)^+,0] when f(t)>ε₂, S⊂{X≤0}, and |Z|≤r. By Lemma 2.3 with h=δ^{1/20} and the deterministic Lipschitz functions
 ρ(f−ε₂)^+ and ρf (oscillation ≤Cρh), w.o.p.
 |{t∈S:−Z_t<X_t≤0}| ≥ ρ(∫(f−ε₂)^+dℓ_u−δ^{1/100}) ≥ ρ(I_s−2Kε₂) on 𝒲 (δ small), and |S|≤ρ(I_s+ε₂).
 (ii) By (2.2) and dX=d(B^w+Z̃)+sλ1_S dt, N equals a martingale term with bracket 4u∫1{X∈𝒥(Z)}dt plus 2sλ|{t∈S:−Z_t<X_t≤0}| (the
 set {Z<0, 0<X≤−Z} does not meet S). On 𝒲 the bracket is ≤4u∫1{|X|≤r}dt≤Cρ w.o.p.; since Δ²/ρ=Λ, the martingale term is ≥−(ε/2)Δ outside
 probability Cδ^c. As 2sλρ=2saΔ, N≥(2sa(I_s−2Kε₂)−ε/2)Δ≥(2saI_s−ε)Δ for ε₂ small.
 (iii) log D=λ∫1_S dB^w+½sλ²|S|+(ρ/δ)∫f'dB^Z+ΛE. The first term has bracket sλ²|S|≤CΛ on 𝒲 and the third has variance 2EΛ, so each is
 ≤ηΛ/4 outside probability Cδ^c; and ½sλ²|S|≤½sa²Λ(I_s+ε₂). So log D≤Λ(E+½sa²I_s+η)≤Λ(1−3η).
This proves the claim.

*Step 2: the quenched estimate.* Let 𝒳(w)=E_P[D|w]; E_P𝒳=1. **Lemma 4.2:** Var_P 𝒳 ≤ Cδ^{c}.
Granting it, P(𝒳<3/4)≤Cδ^c, and E_P[ E_P[D1_{G^c}|w] 1_𝒲 ]=Q(G^c∩𝒲)≤Cδ^c gives P(𝒲, E_P[D1_{G^c}|w]>1/4)≤Cδ^c. Off these two events, on 𝒲,
P(G|w) ≥ δ^{1−3η}E_P[D1_G|w] ≥ ½δ^{1−3η}=:p. Since (Z̃,Z) is independent of ℱ_s, P(G|w)=P(G|ℱ_s). So

  P(𝒲 and P(G|ℱ_s)<p) ≤ Cδ^c, uniformly in j. (4.1)

*Proof of Lemma 4.2.* Let (Z̃',Z') be a copy of (Z̃,Z), independent of everything, and let X'=w+Z̃', S', D' be the corresponding objects. Then
E𝒳²=E_P[DD'], and completing the square in the w-integral,

  E_P[DD']=E_{Q₂}[exp(sλ²|S∩S'|)],

where under Q₂ the drift of w is b=sλ(1_S+1_{S'}), Z̃ and Z̃' are unchanged, and the martingale part B^w, Z̃, Z̃' are independent (the Z,Z' factors
integrate to one). We show that for all t

  E_{Q₂}[ |S∩S'∩[t,1]| | 𝒢_t ] ≤ ϑ with sλ²ϑ ≤ δ^{η/3} (δ small). (4.2)

By Khasminskii's lemma E_{Q₂}exp(sλ²|S∩S'|)≤(1−δ^{η/3})^{−1}, which proves the lemma.

First, as in Step 1 applied to X and X' together: with O,O' the suprema of conditional expected occupation of [−r,r] by X,X', O+O'≤Cr(1+sλ(O+O')), so
O+O'≤Cr and E_{Q₂}[∫_t¹b|𝒢_t]≤Cλr.
Second, let U=w+(Z̃+Z̃')/2 and Y=X−X'=Z̃−Z̃'. The Brownian parts of U and Y are independent, with rates m=s+τ/2 and 2τ; Y has no drift and U has
drift b. On S∩S' both |U|≤r and |Y|≤r. Rescale Ŷ=(m/2τ)^{1/2}Y; the event becomes (U,Ŷ)∈ℛ₁=[−r,r]×[−R₁,R₁], R₁=(m/2τ)^{1/2}r, where
r≤R₁≤Cδ^{η/2}Λ^{1/2}→0. The planar process ξ=(U,Ŷ) is a Brownian motion of rate m plus drift (b,0). Let φ be smooth,
1_{ℛ₁}≤φ≤1_{2ℛ₁}, and u_φ(x)=∫φ(y)log(1/|x−y|)dy, so Δu_φ=−2πφ. Then |∇u_φ|≤∫_{2ℛ₁}dy/|x−y|≤CrΛ. Start at the first time t'≥t at which ξ is in the
support of φ. By Itô's formula,

  πm E∫_{t'}¹φ(ξ) ≤ E[u_φ(ξ_{t'})−u_φ(ξ_1)] + CrΛ·E∫_{t'}¹b.

Here u_φ(ξ_{t'})≤C r R₁Λ, and −u_φ(ξ_1)≤∫φ(y)log^+|ξ_1−y|dy≤CrR₁(1+|ξ_1−ξ_{t'}|), of conditional mean ≤CrR₁. So
ϑ≤C(rR₁Λ+r²λΛ). Finally sλ²rR₁Λ≤CΛ^4δ^{−1/2}δ^{1/2}δ^{η/2} and sλ³r²Λ≤CΛ^4δ^{−3/4}δ=CΛ^4δ^{1/4}, and η<1/10. This is (4.2). ∎

*Step 3: many blocks.* Let δ=δ_k=q^{−k}, q>1. Let G_j, 𝒲_j be the events of Step 1 for block j; G_j∈ℱ_{s_{j+1}}, and on Ω* all 𝒲_j occur. Let
g_j={P(G_j|ℱ_{s_j})≥p}∈ℱ_{s_j}. By (4.1) and Markov's inequality, the probability that more than n/2 indices j satisfy 𝒲_j∖g_j is ≤2Cδ^c. The
process ∏_{i<j}1_{G_i^c}(1−p)^{−1_{g_i}} is a supermartingale started at 1, so
P(no G_j occurs, at least n/2 of the g_j occur) ≤ (1−p)^{n/2} ≤ exp(−cδ^{1−3η}δ^{−(1−η)}) = exp(−cδ^{−2η}). Both bounds are summable in k. So almost surely on Ω*, for
all large k some G_j occurs. The estimate |ℛ|≤δ^{1/2}Λ in (2.3) also holds for all j simultaneously and all large k. For that j, since s_j≥1,

  |ℓ_{v_j}(1)−ℓ_{u_j}(1)| ≥ u_j^{−1}((2s_jaI_{s_j}−ε)Δ−δ^{1/2}Λ) ≥ (inf_{[u₀,u₀+κ₀]}2aI_u−2ε)Δ

for large k, because s_j/u_j→1 uniformly and I_{s_j}≤FK. (If the infimum is ≤2ε there is nothing to prove.) This is a pair at distance δ_k. For
δ_{k+1}≤δ<δ_k the supremum over |u−v|≤δ is at least the one at δ_{k+1}, and Δ(δ)≤q^{1/4}Δ(δ_{k+1})(1+o(1)). Let q↓1 along a sequence. ∎

## 5. Remarks

1. Both parts of the question are answered: the order δ^{1/4}(log 1/δ)^{3/4} of Theorem 2.1 is exact, the limsup is a limit, and its value is explicit.
   By (2.3) the martingales M⁰₁(W_u) of the source have the same modulus up to the factor u inside the supremum.
2. The point that needs care in the lower bound is that the events for neighbouring lines are far from independent: the increments
   ℓ_{u_{j+1}}(1)−ℓ_{u_j}(1) telescope, and given W_u alone the increment towards W_{u+δ} is almost determined by the local structure of W_u near its zeros.
   The intermediate increment Z̃ over a u-distance δ^{1−η} refreshes that structure; Lemma 4.2 is the quantitative form of this.
3. By Brownian scaling the same holds with time 1 replaced by any t>0, and by time inversion there are versions at large u.

## 6. What was checked

- `check.py` (floating point, illustration only) confirms the constant of Lemma 1.1 on a random profile by direct optimisation and the variance
  4√δ/π of ℓ_{1+δ}(1)−ℓ_1(1) (which is the bracket 4∫|Z|dℓ in mean) to within a few percent up to 15 percent (3000 runs, 200,000 steps). The logarithmic regime itself is out of reach of simulation.
  Command: `python check.py` (numpy, scipy; a few minutes).
- Literature (25 December 2026): all six papers citing the source in OpenAlex (titles), arXiv title/abstract queries, general web search, a web search
  restricted to hexagonmath.org, Zenodo's search interface (which returned only irrelevant recent records, so it is weak evidence). No solution of problem (1) was found. Walsh (1978),
  Révész (1985) and Lacey (1990) are cited by the source as giving weaker moduli and were not opened. MathSciNet and Google Scholar were not searched.
- Inputs used from the literature: Tanaka's formula, BDG, Kolmogorov's criterion, Schilder's theorem, Girsanov's theorem, Khasminskii's lemma.

## Remarks added after the review

An independent AI referee rederived the proof line by line and found **the upper bound and the lower bound both
correct, with no gap and no repair needed** ([report](../sheet-modulus-review/REPORT.md)). This was a hand
rederivation with numerics, not a formal verification, and not human peer review: a human expert should read
Lemma 4.2 and Section 4, Step 1 before anyone relies on the result. The suggestions below have not been carried
out in the text above.

1. **The constant simplifies:** 4(2/27)^{1/4} = (8/3)^{3/4}. The referee rederived it by a second route (Laplace
   transform of ∫|β|dψ, then a Legendre transform) and got the same functional H_u and the same constant; scaling in
   u and t agrees.
2. **Consistency with the source.** Theorem 2.1 and problem (1) are quoted correctly (Numdam PDF). In units of
   δ^{1/4}(log 1/δ)^{3/4} the source's upper bound is 4.757·sup ℓ_u(1)^{1/2} and the limit here is
   2.087·sup(H_u/u)^{1/2}: consistent, and strictly smaller.
3. **The three steps the author doubted hold.** Lemma 4.2: the overlap exponent, the independent decomposition,
   the logarithmic-potential estimate and the use of Khasminskii's lemma; an exact Gaussian integral for the
   untilted overlap confirms the rate δ^{η/2}Λ^{5/2} down to δ = 10⁻⁶⁴. Section 4, Step 1: signs, drift coefficient,
   the comparison of ℓ_u and ℓ_s and log D; only a polynomial failure probability is claimed and used.
   Proposition 3.1: the constants depend only on (T, R, ε), uniformly in ψ, u and v − u.
4. **Structure.** Upper bound: the increment is a martingale in t conditionally on W_v − W_u, the remainder is
   O(δ^{1/2}Λ), the union bound and interpolation are sound. Lower bound: the random maximiser is handled by
   countably many rational data; the supermartingale argument is needed (a plain union bound over blocks would
   fail) and is applied correctly; the buffer does not change the constant.
5. **Simulation** (evidence only): under P the increment's variance and conditional normality match; under the
   tilt, log D is centred at the claimed value; the tilted increment sits slightly below its claimed value (−0.14
   at δ = 10⁻⁵, −0.08 at 10⁻⁷), consistent with the claim but not a confirmation of the limit; two increments from
   the same line have correlation about 0.3, which shows that the buffer is needed.
6. **Cosmetic.** Explain why |Y| ≤ r in Lemma 4.2 and mention stopping times there; the kurtosis of about 4 printed
   by `check.py` comes from a noisy bracket estimator (about 3.0 with the exact discrete bracket).
7. **Literature.** No earlier answer found (OpenAlex with citing works, arXiv, zbMATH Open, the web, Zenodo).
   Not opened: Walsh 1978, Adler 1980, Révész 1985, Lacey 1990, the full texts of the papers citing the source;
   MathSciNet and Google Scholar not searched. Novelty is "not found", not certified.
