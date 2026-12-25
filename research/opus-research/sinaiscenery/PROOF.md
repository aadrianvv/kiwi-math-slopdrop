# Sinai's walk in random scenery: the upper limit is −∞ or the maximum of the scenery, with an exact test

*AI-generated research draft. It has not been peer reviewed.*

**Source question.** O. Zindy, *Upper limits of Sinai's walk in random scenery*, Stochastic Process. Appl. 118 (2008), 981–1003
([arXiv:math/0610326v2](https://arxiv.org/abs/math/0610326)), p. 6, after Theorem 1.1. Theorem 1.1 treats Révész's conjecture that limsup Z_n/n = a := ess sup ξ₀: it holds if
Q{ξ₀⁻ > λ} ≤ (log λ)^{−2−ε}, and Z_n/n → −∞ if Q{ξ₀⁻ > λ} ≥ (log λ)^{−2+ε}. Then:

> On the other hand, the case ε = 0 is still open. […] In general, we do not know whether limsup_{n→∞} Z_n/n ∈ {−∞, a}, P-almost surely.

**Verdict: SOLVED.** The dichotomy holds for every scenery law with a < ∞, with a necessary and sufficient condition for each alternative. For tails exactly of order (log λ)^{−2} the answer is −∞; the change of alternative happens at c(log λ)^{−2}(log log λ)^{−1}, at the constant c = σ²/4.

**Setting** (Zindy's (1.1)–(1.3)). ω_i i.i.d. in [δ,1−δ], E log((1−ω₀)/ω₀) = 0, σ² = Var log((1−ω₀)/ω₀) ∈ (0,∞). V is the potential: V(0)=0, V(x)−V(x−1) = log((1−ω_x)/ω_x), bounded by L.
X is the walk, ℓ_n(x) = #{0≤i≤n: X_i = x}, ξ an independent i.i.d. scenery with a = ess sup ξ₀ < ∞, Z_n = Σ_x ξ_xℓ_n(x). Put

 F(u) = Q(ξ₀⁻ > e^u) (u real), D(u) = min(F(u),½).

For h > 0 let p⁺(h) be the probability that a random walk S from 0 with the steps of V(1),V(2),… reaches [h,∞) before (−∞,0) and before being killed, where it is killed at each time i ≥ 0 with probability D(S_i).
Let p⁻(h) be the same for the steps −(V(1)−V(0)), i.e. for x ↦ V(−x). Put **w(h) = h²p⁺(h)p⁻(h)**.

**Theorem 1.** (a) If Σ_m w(2^m) < ∞, then Z_n/n → −∞ a.s. (b) If Σ_m w(2^m) = ∞, then limsup Z_n/n = a a.s. In particular limsup Z_n/n ∈ {−∞,a} a.s. in all cases.

**Theorem 2.** Suppose ∫₀^∞F(u)du < ∞ (that is, E log⁺ξ₀⁻ < ∞). Let g solve g″ = (2/σ²)F g on [0,∞), g(0)=0, g′(0)=1. Then p^±(h) ≍ 1/g(h), h ≥ 1, and so

 limsup Z_n/n = a a.s. iff ∫₁^∞ u g(u)^{−2} du = ∞; otherwise Z_n/n → −∞ a.s.

**Corollary 3.** If ∫₁^∞u³F(u)²du < ∞ (e.g. F(u) ≤ C u^{−2}(log u)^{−β}, β > ½), the alternative limsup = a holds iff

 ∫₁^∞ (1/u) exp( −(4/σ²)∫₁^u vF(v)dv ) du = ∞.

If Q{ξ₀⁻>λ} = c (log λ)^{−2}(log log λ)^{−1} for large λ, then limsup Z_n/n = a if c ≤ σ²/4, and Z_n/n → −∞ if c > σ²/4. If Q{ξ₀⁻>λ} = (c+o(1))(log λ)^{−2} with c > 0, then Z_n/n → −∞.

**Not claimed.** No rates. No statement when a = ∞. If E log⁺ξ₀⁻ = ∞ the test is the one of Theorem 1 (killed walk), not the differential equation. Two earlier notes of this repository
(`probability/zindy-sinai-scenery-*.md`) give Z_n/n → −∞ for F ≥ c u^{−2}(log u)^{−α}, α<1, and limsup = a for ∫uF < ∞; they leave α = 1 and the dichotomy open. Their results follow from the ones here (w decreases when F increases); the proof below is self-contained.

**Idea.** At time e^h the walk sits near the bottom of a valley. A site at height u above the bottom is visited e^{−u} times as often as the bottom, so it ruins the average iff its negative scenery exceeds e^u, probability F(u).
A valley of scale h without ruinous sites has probability w(h) up to constants, and there are O(1) valleys per dyadic scale. So Σw(2^m) decides. The point is to do this without losing any unbounded factor.

c, C are positive constants that depend only on the law of ω, unless said otherwise. I_j = [j,j+1). "Inner" quantities use bins I_j, j = 0,1,2,….

## 1. Killed walks

S is a random walk with i.i.d. centred steps bounded by L, variance σ² (either of the two step laws). Fix b > 0 with P(step ≥ b), P(step ≤ −b) ≥ b. A **killing function** is a nonincreasing B: ℝ → [0,½]. The walk is killed at time i with probability B(S_i), and
also when it goes below 0. "Success" (succ) = reaching [h,∞) alive. A(x) = A_{B,h}(x) = P_x(succ), A(x) = 1 for x ≥ h. p_B(h) = A_{B,h}(0). T is the number of steps until success or death, N_j the number of visits to I_j before that time.

**(1.1)** A is nondecreasing in x (couple by translation: the higher path is killed less, reaches h earlier, goes below 0 later), and A(x) ≥ cA(x′) for |x−x′| ≤ 1, x,x′ ≥ 0 (climb in O(1) steps of size ≥ b, each survived with probability ≥ ½, then use monotonicity).

**(1.2) Shifts.** For s ≥ 0 let B_s(u) = B(u+s). Then p_B(h) ≤ p_{B_s}(h) ≤ Ce^{Cs}p_B(h). *Proof.* The first inequality is clear. p_{B_s}(h) is the probability that the B-walk from s reaches h+s before going below s. So, climbing first from 0 to above s,
p_B(h) ≥ p_B(h+s) ≥ ce^{−Cs}p_{B_s}(h), by the monotonicity in the starting point. ∎

**(1.3)** For λ ≥ 1, h ≥ 1: p_B(λh) ≤ (C/λ)p_B(h). (From a point ≤ h+L the unkilled walk reaches λh before going below 0 with probability ≤ (h+2L)/(λh).) Hence **w(λh) ≤ C w(h)**, and Σ_m w(2^m) and Σ_j w(Λ^j) converge or diverge together for each Λ ≥ 2.

**(1.4) Occupation.** Let 0 ≤ j < h, x₀ ≥ 0, and

 Γ_B(j) = min( 1+j, min_{0≤r≤j}(1+r+B(j−r)^{−1/2}) ).

Then P_{x₀}(N_j ≥ k, succ) ≤ C(1−c/Γ_B(j))^k A(x₀). So E_{x₀}[N_j;succ] ≤ CΓ_B(j)A(x₀) and E_{x₀}[N_j²;succ] ≤ CΓ_B(j)²A(x₀).
More generally this holds for a not necessarily monotone killing function B̃: ℝ→[0,1−c₁] if B̃(u) ≥ c₁B(u+L₁) and sup_{I_j}A ≤ C inf_{I_j}A for its A, constants then depending also on c₁,L₁.

*Proof.* From a visit to I_j, with probability ≥ c the walk leaves I_j downwards within k₀ steps. After that, with probability ≥ c/(1+j) it goes below 0 before it returns to [j,∞). Also, let r ≤ j, N = ⌈1/B(j−r)⌉, d = r+⌈√N⌉+L₁+1. With probability ≥ c/d it goes
below j−2d before returning to [j,∞); if it is then not below 0, it stays below j−d for N further steps with probability ≥ c, since d ≥ √N. There the killing probability is ≥ c₁B(j−d+L₁) ≥ c₁B(j−r) per step, so it is dead after N steps with probability ≥ 1−e^{−c₁}. So each visit has
probability ≥ c/Γ_B(j) to be one of the last k₀+1 visits before death. Hence P(N_j ≥ k, succ) ≤ P(I_j is hit alive)·C(1−c/Γ_B(j))^k·sup_{I_j}A, and A(x₀) ≥ P(I_j is hit alive)·inf_{I_j}A. Use (1.1). ∎

**(1.5)** With Γ ≤ 1+j, and T ≤ 1+Σ_{j<h}N_j: E[T;succ] ≤ Ch²p_B(h) and, by Minkowski's inequality, E[T²;succ] ≤ Ch⁴p_B(h) (start 0, h ≥ 1).

**(1.6)** Let Π = Σ_{i<T}e^{−S_i}. For λ ≥ 1: P₀(Π > λ, succ) ≤ Ce^{−cλ}p_B(h). *Proof.* Π ≤ Σ_je^{−j}N_j. If it is > λ then N_j > c₂λe^{j/2} for some j. By (1.4) the sum over j of the probabilities is ≤ CΣ_j exp(−cλe^{j/2}/(1+j)) p_B(h). ∎
In the same way, for the unkilled walk from any x₀ ≥ 0, run until it first goes below 0, P(Π > λ) ≤ Ce^{−cλ}.

## 2. Local times

Edges (x,x+1) have resistance e^{V(x)}, and π_x = e^{−V(x−1)}+e^{−V(x)} ≍ e^{−V(x)} is reversible. Let R(x,y) be the resistance between x and y. The excursion from x hits y with probability 1/(π_xR(x,y)), and the expected number of visits to y in an excursion from x is π_y/π_x.

**(2.1)** Almost surely, for all large h = 2^m, all n ∈ [e^h,e^{2h}], all x,y ∈ [−h³,h³] such that V ≤ V(x)+h/4 on the interval between x and y and ℓ_n(x) ≥ e^hh^{−13}: ℓ_n(y) ≥ c₀ℓ_n(x)e^{V(x)−V(y)}.

*Proof.* Let p = 1/(π_xR(x,y)) ≥ ch^{−3}e^{−h/4} and q = 1/(π_yR(x,y)). In each excursion from x, with probability p, y is hit, and then the number of visits is geometric with parameter q, so it is ≥ 1/(2q) with probability ≥ c. By a Chernoff bound the first k excursions give fewer than ckp/q ≍ ke^{V(x)−V(y)} visits to y with probability ≤ e^{−ckp}.
Take k = ⌈e^hh^{−14}⌉, …, ⌈e^{2h}⌉+1 and all x,y: the sum of the probabilities is summable over m. ∎

## 3. Proof of Theorem 1(a)

Let Σw(2^m) < ∞. Fix M ≥ 1. h = 2^m.

**Region.** Let ρ⁺ be the first k ≥ 0 with V(k) ≥ min_{[0,k]}V+3h, and ρ⁻ the analogous number for x ↦ V(−x). P(ρ^±>k) ≤ Ce^{−ck/h²}. So a.s. ρ^± ≤ h³ for large m. Let ρ̃^± be defined with 5h/2 in place of 3h. Up to time e^{2h} the walk makes at most e^{2h}+1 visits to the argmin before ρ̃⁺, and each is followed by an excursion hitting ρ̃⁺ with probability
≤ Ce^{−5h/2}. So a.s. for large m the walk stays in (−ρ̃⁻,ρ̃⁺) up to time e^{2h}. Write J = (−ρ⁻,ρ⁺).

**Minima.** Let 𝒱 be the set of v ∈ J such that: going to the right from v, V ≥ V(v) until V first reaches [V(v)+h/4,∞), and this happens at a point ≤ ρ⁺; going to the left, V > V(v) until V first reaches [V(v)+h/4,∞), and this happens at a point ≥ −ρ⁻. Let C_v be the open interval between these two points.

*The C_v are pairwise disjoint.* Let v,v′ ∈ 𝒱, v < v′. If V(v) ≤ V(v′), then v ∉ C_{v′}, so the left end b of C_{v′} is ≥ v, and V(b) ≥ V(v′)+h/4 ≥ V(v)+h/4 gives b > v; so C_v lies to the left of b. If V(v) > V(v′), then v′ ∉ C_v, and the right end b < v′ of C_v has V(b) ≥ V(v)+h/4 > V(v′)+h/4, so C_{v′} lies to the right of b.

*Each visited x has a minimum.* Let x ∈ (−ρ̃⁻,ρ̃⁺), let K_x be the maximal interval in J containing x with V < V(x)+h/4 on it, and let v = v(x) be the leftmost minimum point of V on K_x. Then v ∈ 𝒱. Consider the right side (the left side is the same). If the right neighbour of K_x is < ρ⁺, V is ≥ V(x)+h/4 ≥ V(v)+h/4 there. Otherwise K_x contains ρ⁺−1.
Let z be a minimum point of V on [0,ρ⁺]. If z ∈ K_x, V(ρ⁺) ≥ V(z)+3h ≥ V(v)+3h. If z ∉ K_x, then 0 ≤ z < K_x, so V(x) < V(z)+5h/2 as x < ρ̃⁺, and V(ρ⁺) < V(x)+h/4+L < V(z)+3h, a contradiction for large h.

**Bulk.** Let n ∈ [e^h,e^{2h}]. Sites with ℓ_n(x) < e^hh^{−12} contribute at most (2h³+1)e^hh^{−12} ≤ n/2 to Σℓ_n(x) = n+1. For the other sites, (2.1) from x to v(x) gives ℓ_n(x) ≤ c₀^{−1}ℓ_n(v)e^{−(V(x)−V(v))} and ℓ_n(v) ≥ c₀e^hh^{−12} ≥ e^hh^{−13}. Let
Π_v = Σe^{−(V(x)−V(v))} over the x in the maximal interval of J around v on which V ≥ V(v); it contains K_x. So, with 𝒱′ the set of v = v(x) that occur, n/2 ≤ c₀^{−1}Σ_{v∈𝒱′}ℓ_n(v)Π_v.

Call v **ruined** if some y ∈ C_v has ξ_y⁻ > MΠ_ve^{V(y)−V(v)}. If all v ∈ 𝒱 are ruined, then by (2.1) from v to y, and by disjointness, Σ_yξ_y⁻ℓ_n(y) ≥ Σ_{v∈𝒱′}c₀MΠ_vℓ_n(v) ≥ c₀²Mn/2, so Z_n ≤ a⁺(n+1) − c₀²Mn/2. As M is arbitrary, it remains to show that for each M a.s. for all large m all v ∈ 𝒱 are ruined.
By Borel–Cantelli, Σ_mw(2^m/4) < ∞ (from (1.3)), and P(ρ^±>h³) summable, this follows from

 **(3.1)** E#{v ∈ 𝒱 : v not ruined} ≤ C_M h²p⁺(h/4)p⁻(h/4).

*Proof of (3.1).* Consider v ≥ 0; v < 0 is symmetric. Let t^± be the distances from v to the ends of C_v. Split Π_v = Π₁+Π₂+Π₃+Π₄: right part and left part within C_v (v in the right part), and right and left parts outside C_v. For an integer s ≥ 0 consider the event that v is not ruined and Π_v ≤ e^s, and, if s ≥ 1, Π_v > e^{s−1}; every unruined v has such an s.
Then ξ_y⁻ ≤ e^{V(y)−V(v)+σ_s} on C_v, σ_s = s+log M. Given V, this has probability ≤ ∏_{y∈C_v}(1−D(V(y)−V(v)+σ_s)). The walks (V(v+i)−V(v))_{i≥0}, (V(v−i)−V(v))_{i≥0} are independent with the two step laws. Within C_v we have two independent killed walks with killing function D_{σ_s}, and success level h/4, so the
event "success on both sides" has weight ≤ 2p⁺_{s}p⁻_{s} (the factor 2 as v is counted once), p^±_s := p^±_{D_{σ_s}}(h/4) ≤ C_Me^{Cs}p^±(h/4) by (1.2). For s ≥ 1 some Π_i > e^{s−1}/4. Conditionally on V in C_v and the end points, Π₃ and Π₄ are dominated by the last statement of (1.6) (extend the outer paths beyond J by independent walks). So for each i the additional event Π_i > e^{s−1}/4 costs a factor Ce^{−ce^s}.
Finally sum over v ≥ 0. If v ≤ t⁻, the sum over v gives a factor t⁻+1. If v > t⁻, the path on [0,v−t⁻] has no 3h-drawup before its end, of probability ≤ Ce^{−ck/h²}, k = v−t⁻; it is independent of V−V(v) on C_v. By the Cauchy–Schwarz inequality for the path outside C_v (needed for i = 4), the sum over k is ≤ Ch²·Ce^{−ce^s}. For the factor t⁻, use Cauchy–Schwarz and (1.5):
E[(t⁻+1)1{Π₂>λ};succ] ≤ (E[(t⁻+1)²;succ])^{1/2}P(Π₂>λ,succ)^{1/2} ≤ Ch²e^{−cλ}p⁻_s. Altogether the expectation for given s is ≤ C_Mh²e^{Cs}e^{−ce^s}p⁺(h/4)p⁻(h/4). Sum over s. ∎

## 4. Proof of Theorem 1(b)

Let Σw(2^m) = ∞. Fix ρ,η,δ₁ ∈ (0,1). We show P(limsup Z_n/n ≥ a−ρ) ≥ (1−η)(1−2δ₁). As limsup Z_n/n ≤ a, this proves (b).

**Constants.** C₀ is a large universal constant, κ > 0 is small (dependent on C₀,δ₁), Λ ≥ 64 is large (dependent on C₀,δ₁). H_j = Λ^j, w_j = w(H_j); Σw_j = ∞. Call j **good** if H_j²F(H_j/16) ≤ κ, else **bad**.

**(4.1)** Σ_{j bad}w_j < ∞, so Σ_{j good}w_j = ∞.

*Proof.* For the unkilled walk let 𝔞(x) = x−E_x[S at the first time below 0] for x ≥ 0, 𝔞 = 0 on (−∞,0). It is harmonic for the walk killed below 0, and max(c,x) ≤ 𝔞(x) ≤ x+L (for the lower bound c: if x < b/2, the first step is ≤ −b with probability ≥ b). Let Ê be the 𝔞-transform. Then p_D(h) = Ê₀[𝔞(0)/𝔞(S_{τ_h})·(survival weight up to τ_h)] ≤ (C/h)Ê₀[survival weight].
Let i be bad. From y = S_{τ_{H_{i−1}}} ∈ [H_{i−1},H_{i−1}+L], with transformed probability ≥ c the path stays in [y/2,3H_{i−1}] for the next ⌈H_{i−1}²⌉ steps (the density 𝔞(S)/𝔞(y) is ≥ c there). As 3H_{i−1} ≤ H_i/16, D ≥ min(κH_i^{−2},½) there. So between τ_{H_{i−1}} and τ_{H_i} the walk is killed with conditional probability ≥ c(κ,Λ).
Hence p⁺(H_j) ≤ CH_j^{−1}r^{n(j)}, with r < 1 and n(j) = #{bad i ≤ j}; also p⁻(H_j) ≤ C/H_j. So w_j ≤ Cr^{n(j)}, and the sum over bad j is a geometric series. ∎

**The valley event.** Let M_0 = 0, M_j = M_{j−1}+⌈7C₀H_j²⌉, 𝓑_j the σ-field of V and ξ on [−M_j,M_j]. Fix j good and large; H = H_j, M = M_{j−1}. Let E_{j−1} ∈ 𝓑_{j−1} be the event that |V| ≤ H/32 and ξ⁻ ≤ e^{H/16} on [−M,M]. As M ≤ CC₀H²/Λ² (+j) and (2M+1)F(H/16) ≤ CC₀κ, P(E_{j−1}^c) ≤ δ₁ if Λ is large, κ small, j large.

For x ∈ [M+3C₀H²,M+4C₀H²] let 𝒢_x be the event that

1. (right) V ≥ V(x) on the right of x until V first reaches V(x)+2H, at a point c with c−x ≤ C₀H²;
2. (left) V > V(x) on the left of x until V first reaches V(x)+H/4, at a point x−t with t ≤ C₀H²;
3. (prefix) on [M,x−t], V has no drawup ≥ H/8 (V(y)−V(y′) < H/8 for y′ ≤ y), and V(x−t) ≤ V(M)−H;
4. (left arm) V(−M−i)−V(−M), i ≥ 0, reaches 2H at some i ≤ C₀H², at a point 𝖺 = −M−i, before having a drawdown ≥ H/8;
5. (scenery) with U_y = V(y)−V(x), the inner sites y ∈ (x−t,c) satisfy: at most Q of them have U_y ≤ s₀, and those have ξ_y ≥ a−ρ/4; those with U_y > s₀ have ξ_y⁻ ≤ exp(min(U_y,H/16)), and Σ_{inner, U_y>s₀}(|a|+ξ_y⁻)e^{−U_y} ≤ δ₂. All other sites in [−M_j,M_j]∖[−M,M] have ξ⁻ ≤ e^{H/16}.

δ₂ depends on ρ,η; s₀ and Q on δ₂. They do not depend on j.

*The 𝒢_x are disjoint.* Let x < x′, both events hold; c for x, t′ for x′. If x′ ≥ c, the drawup from x to c is 2H, but on [M,x′] the drawups are ≤ H/4+L (within the prefix < H/8; within the inner left part of x′, V lies between V(x′) and V(x′)+H/4+L; and prefix values are > V(x′−t′)−H/8 ≥ V(x′)+H/8). If x < x′ < c, then V(x′) ≥ V(x).
If x > x′−t′, V(x) > V(x′) by 2. for x′; if x ≤ x′−t′, V(x) > V(x′−t′)−H/8 ≥ V(x′)+H/8. Both are contradictions.

**(4.2)** On E_{j−1}, P(∪_x𝒢_x | 𝓑_{j−1}) ≥ c₃w_j, c₃ > 0 independent of j (it may depend on all fixed constants).

*Proof.* By disjointness it is enough that P(𝒢_x|𝓑_{j−1}) ≥ c₃p⁺(H)p⁻(H) for each of the ≥ C₀H² values of x. Given t, the prefix has a length in [2C₀H²,4C₀H²], and 3. has probability ≥ c(C₀) by the invariance principle; the same for 4. They are independent of the inner path. Given V, the scenery condition on the non-inner sites has probability ≥ 1−CC₀H²F(H/16) ≥ 1−CC₀κ ≥ ½ and is independent of the inner sites.

*Inner part.* Let s₀ be such that F(s₀) ≤ ½, and (for H > 16s₀) let B(u) = D(min(u,H/16)). It is a killing function, B ≥ D, and B(u) = F(min(u,H/16)) for u > s₀. Consider the product weight 𝖶 of two B-killed walks, on the right with success level 2H, on the left (steps reversed) with level H/4 and with the requirement that the path is > 0 after time 0.
Conditionally on V, the probability that all inner sites with U_y > s₀ satisfy ξ_y⁻ ≤ exp(min(U_y,H/16)) is at least the survival weight.

*Mass.* p⁺_B(2H) ≥ p⁺_D(2H)−F(H/16)E[T;succ] ≥ (1−Cκ)p⁺_D(2H) by (1.5), since the survival weights compare as ∏(1−B) ≥ ∏(1−D)·(1−F(H/16)T). And p⁺_D(2H) ≥ cp⁺_D(H): from [H,H+L] the walk reaches 2H before H/2 and within CH² steps with probability ≥ c, and the killing costs ≤ CH²F(H/2) ≤ Cκ. Similarly p⁻_B(H/4) ≥ (1−Cκ)p⁻_D(H/4) ≥ cp⁻(H). The strict requirement on the left costs a constant (first step ≥ b, then stay above that point: shift the walk by b and use that D_b ≤ D). So 𝖶(succ) ≥ cp⁺(H)p⁻(H).
In the next estimates E_𝖶[·] is the expectation with weight 𝖶 on success, and p_𝖶 its mass. (1.4), (1.5) hold for each side with B (dropping the strictness only increases the left sides, and changes the mass by a constant factor).

*Constraints on V.* By (1.5) and Markov's inequality the 𝖶-mass of {t > C₀H² or c−x > C₀H²} is ≤ p_𝖶/8 for C₀ large. By (1.4) E_𝖶#{inner y: U_y ≤ s₀} ≤ C(1+s₀)²p_𝖶, so it is > Q with mass ≤ p_𝖶/8 for a suitable Q.

*Exterior sum.* For U = U_y > s₀, given ξ_y⁻ ≤ exp(min(U,H/16)) (probability ≥ ½), the conditional mean of (|a|+ξ_y⁻)e^{−U} is at most 2m(U),

 m(U) = |a|e^{−U}+E[ξ₀⁻e^{−U}; ξ₀⁻ ≤ e^U] = |a|e^{−U}+∫₀^∞e^{−r}(F(U−r)−F(U))dr

(integrate P(e^{−r} < ξ₀⁻e^{−U} ≤ 1) against e^{−r}dr). For U ∈ I_j this is ≤ |a|e^{−j}+∫₀^∞e^{−r}(F(j−r)−F(j+1))dr. (If U > H/16 the truncation at e^{H/16} only makes the mean smaller.) By (1.4), E_𝖶ΣN_j-terms ≤ Cp_𝖶Σ_{j≥⌊s₀⌋}Γ_B(j)m_j, m_j the last bound. Here Γ_B(j) ≤ 1+j; and for 0 ≤ r ≤ j, Γ_B(j) ≤ 2+r+D(j−r)^{−1/2} ≤ C(1+r)F(j−r)^{−1/2}
(use ⌈r⌉ or r directly in (1.4), B ≥ D ≥ F/2). The parts |a|e^{−j} and r > j give ≤ C_aΣ_{j≥⌊s₀⌋}(1+j)e^{−j}. The rest is, by (A−A′)/√A ≤ 2(√A−√A′) for 0 ≤ A′ ≤ A (terms with F(j−r)=0 vanish),

 ≤ C∫₀^∞e^{−r}(1+r) Σ_{j≥max(⌊s₀⌋,r)}(√F(j−r)−√F(j+1)) dr ≤ C∫₀^∞e^{−r}(1+r)(r+2)√F((⌊s₀⌋−r)⁺) dr,

as the sum over j telescopes along at most r+2 shifts. This tends to 0 as s₀ → ∞ by dominated convergence, because F(u) → 0. **No condition on F is needed.** So for s₀ large (depending on δ₂) the 𝖶-mass of the paths for which Σ_{ext}2m(U_y) > δ₂/2 is ≤ p_𝖶/8.

*Conclusion.* On V-paths satisfying these constraints (𝖶-mass ≥ p_𝖶/2) the exterior conditions ξ_y⁻ ≤ exp(min(U_y,H/16)) have at least the weight; given them, the exterior sum is ≤ δ₂ with probability ≥ ½ (Markov); and independently the ≤ Q core sites have ξ_y ≥ a−ρ/4 with probability ≥ Q(ξ₀ ≥ a−ρ/4)^Q > 0. ∎

**Infinitely many valleys.** Let 𝒢^{(j)} = E_{j−1} ∩ ∪_x𝒢_x ∈ 𝓑_j. For good large j, P(𝒢^{(j)}|𝓑_{j−1}) ≥ c₃w_j1_{E_{j−1}}. Let W_J, Y_J be the sums of w_j, w_j1_{E_{j−1}} over good (large) j ≤ J. E(W_J−Y_J) ≤ δ₁W_J, so P(Y_J ≥ W_J/2) ≥ 1−2δ₁, and since W_J → ∞, P(Y_∞ = ∞) ≥ 1−2δ₁. By the conditional Borel–Cantelli lemma, with probability ≥ 1−2δ₁ infinitely many 𝒢^{(j)} occur.

**(4.3)** On 𝒢^{(j)}, with n = ⌊e^H⌋: P_ω(Z_n/n ≥ a−ρ | ξ) ≥ 1−η for j large.

*Proof.* Values: on [−M,M] |V| ≤ H/32; on the left arm V ≥ −H/32−H/8 (its outward drawdown is < H/8 before 𝖺); V(𝖺) ≥ 2H−H/32; V ≤ H/32+H/8 on [M,x−t]; V(x) ≤ V(M)−H−H/4 ≤ −H. So U_y ≥ H/8 on the prefix, and U_y ≥ H/2 on the left arm and [−M,M].

(i) *Reaching x.* V ≤ H/6 on [0,x], so R(0,x) ≤ CH²e^{H/6}, while R(𝖺,0) ≥ e^{V(𝖺)}; so 𝖺 is hit before x with probability ≤ e^{−H}. On [𝖺,x] all drawups (in the direction to the right) are ≤ H/3: from the left arm and the old part to anything on their right they are ≤ (H/32+H/8)+(H/32+H/8), within the left arm < H/8, and the rest is as in the proof of disjointness. So the hitting time of x for the walk reflected at 𝖺 has mean
≤ CΣ_{𝖺≤y≤z<x}e^{V(z)−V(y)} ≤ CH⁴e^{H/3}, and x is hit before e^{H/2} and before 𝖺 with probability 1−O(e^{−cH}). Up to then all visited sites have ξ⁻ ≤ e^{H/16}+|a|+1, so Σ(a−ξ_{X_i}) ≤ e^{H/2}(2|a|+1+e^{H/16}) = o(n).

(ii) *Staying.* Each excursion from x hits 𝖺 or c with probability ≤ Ce^{−2H}, so this does not happen in n+1 excursions, up to probability O(e^{−H}).

(iii) *Average.* On this event, up to time n after hitting x the sites visited are in (𝖺,c). Core sites have a−ξ ≤ ρ/4. The expected total of a−ξ over non-core sites of (𝖺,c) in n+1 excursions from x is ≤ (n+1)CΣ_{y non-core}(|a|+ξ_y⁻)e^{−U_y} ≤ (n+1)C(δ₂+C H²(|a|+e^{H/16})e^{−H/8}). By Markov's inequality it exceeds ρn/4 with probability ≤ 5Cδ₂/ρ ≤ η/2 for δ₂ = δ₂(ρ,η) small and H large. Add up. ∎

By (4.3) and Fatou's lemma for sets, on the event that infinitely many 𝒢^{(j)} occur, P_ω(Z_n/n ≥ a−ρ infinitely often | ξ) ≥ 1−η. This is the claim, and Theorem 1 is proved. ∎

## 5. Proof of Theorem 2

Let q = 2/σ². Changing F to D changes the equation only on a bounded set; two solutions with positive value and derivative at the end of this set are comparable afterwards, so we may take g″ = qDg. g is convex, g ≥ u, φ = g/u is nondecreasing. Let G(x) = g(x+L+1), x ≥ −L.

**(5.1)** For y ≥ 1 and 0 < r ≤ y: g′(y)/g(y) ≤ √(qD(y−r))+1/r. (W = g′/g satisfies W′ = qD−W² ≤ qD(y−r)−W² on [y−r,y], and √A coth(√A r) ≤ √A+1/r.) In particular g′/g is bounded on [1,∞).

**(5.2)** For x ≥ 0, E G(x+S₁) = (1+β(x))G(x) with |β(x)−D(x)| ≤ D(x)−D(x+2L+1)+CD(x)W*(x), W*(x) = sup_{|v|≤L}(G′/G)(x+v), and 0 ≤ β, β ≥ cD(x+2L+1).
*Proof.* By Taylor's formula and E S₁ = 0, E G(x+S₁)−G(x) = ∫K(v)G″(x+v)dv, where K ≥ 0 lives on [−L,L] and ∫K = σ²/2 = 1/q. And G″(x+v) = qD(x+v+L+1)G(x+v), D(x+2L+1) ≤ D(x+v+L+1) ≤ D(x), and |G(x+v)/G(x)−1| ≤ CW*(x), G(x+v)/G(x) ≥ c. ∎

Let 𝖶₁ be the D-killed walk, and 𝖶₂ the walk with weights ∏(1+β(S_i))^{−1}, i.e. killing function B₂ = β/(1+β). Start both at x₀ = L+1 and let P_i be the mass of success (reaching h alive before going below 0). G(S_i)∏_{k<i}(1+β(S_k))^{−1} is a martingale until the exit from [0,h). So P₂G(h+L) ≥ G(x₀)−G(0) ≥ ½G(x₀) (as φ is nondecreasing, G(x₀) = g(2L+2) ≥ 2g(L+1) = 2G(0)), and P₂G(h) ≤ G(x₀).
Hence P₂ ≍ 1/g(h). The same argument from x and x′, |x−x′| ≤ 1, x,x′ ≥ x₀, gives the Harnack condition in (1.4) for B₂; for x ≤ x₀ climb first. β is bounded, so B₂ ≤ 1−c, and B₂(u) ≥ cD(u+2L+1). So (1.4) holds for 𝖶₁ and 𝖶₂ with Γ = Γ_D.

**(5.3)** Γ_D(j)W*(x) ≤ C for x ∈ I_j. *Proof.* W* is bounded, so let j be large. Let r* be the least r ∈ {1,…,j} with r²D(j−r) ≥ 1, or r* = j if there is none. Then Γ_D(j) ≤ 1+2r*+1 in both cases, using Γ_D ≤ 1+j in the second. With r = max(r*−1,1): D(j−r) ≤ r^{−2} if r* ≥ 2, and D ≤ ½ if r* = 1. (5.1) at y = x+v+L+1 ≥ j+1 with this r gives W* ≤ C/r*. ∎

The logarithm of the ratio of the two weights is at most Σ_ierr(S_i) in absolute value, err ≤ C(|β−D|+D²) ≤ C(D(x)−D(x+2L+1)+D(x)W*(x)+D(x)²). By (1.4), (5.3) and Γ_D(j) ≤ C D(j)^{−1/2}, for both weights

 E_{𝖶_i}[Σerr(S);succ] ≤ CP_iΣ_{j≥0}( D(j)^{−1/2}(D(j)−D(j+2L+2))+D(j)+D(j)^{3/2} ) ≤ C′P_i,

as the first part is ≤ 2Σ(√D(j)−√D(j+2L+2)) ≤ C and ΣD(j) < ∞. By Jensen's inequality P₂ ≥ P₁e^{−C″} and P₁ ≥ P₂e^{−C″}. Finally p^±(h) ≍ P₁ by (1.1). So p^±(h) ≍ 1/g(h) for both step laws, w(h) ≍ φ(h)^{−2}, and as φ is nondecreasing Σ_mφ(2^m)^{−2} = ∞ iff ∫₁^∞φ(u)^{−2}du/u = ∫₁^∞u g^{−2}du = ∞. ∎

## 6. Proof of Corollary 3

∫₁^∞F ≤ (∫₁^∞u³F²)^{1/2}(∫₁^∞u^{−3})^{1/2} < ∞, so Theorem 2 applies. With τ = log u and ϑ = q u²F, φ_{ττ}+φ_τ = ϑφ, so ψ = φ_τ/φ ≥ 0 satisfies ψ′+ψ+ψ² = ϑ. So ψ(τ) ≤ ψ(0)e^{−τ}+∫₀^τe^{−(τ−τ′)}ϑ(τ′)dτ′. Since ∫ϑ²dτ = q²∫u³F²du < ∞, ψ is bounded and ∫ψ²dτ < ∞. Integrating the equation, log φ = ∫ψ = ∫ϑdτ+O(1) = q∫₁^uvF(v)dv+O(1). Insert this in φ^{−2}. This is the test.

For F(u) = c/(u² log u) (large u): φ ≍ (log u)^{2c/σ²}, and ∫du/(u(log u)^{4c/σ²}) = ∞ iff 4c/σ² ≤ 1.

For F(u) = (c+o(1))u^{−2}, ∫F < ∞ and ϑ → qc > 0. The equation ψ′ = ϑ−ψ−ψ² gives liminf ψ > 0, so φ(u) ≥ u^{ε} for some ε>0 and large u, and ∫φ^{−2}du/u < ∞. ∎

## 7. Checks

`check.py` (floating point, exploration only; the proof does not use it) computes the exact recursion for the killed walk for steps ±1 (σ²=1) and for steps −1, +2 with probabilities 2/3, 1/3 (σ²=2, skewed), with D(u) = min(½, c/((u+2)² log(u+2))), and compares it with g. For two values of c each, the ratio p(h)^{-1}/g(h), normalised at h = 50000, lies in [0.999, 1.046] for h = 10,…,10000,
and g(h)/(h(log h)^{2c/σ²}) varies slowly, as predicted. The walk in the random environment itself was not simulated.

## 8. Literature search (25 December 2026)

Web searches (general; restricted to hexagonmath.org, zenodo.org, arxiv.org), OpenAlex (all 11 listed works citing Zindy's paper, titles only), Zenodo, Crossref (one of two queries failed), zbMATH Open. No work on the dichotomy or the case ε = 0 was found, apart from the two notes of this repository named above.
Not reached: MathSciNet, Google Scholar. hexagonmath.org was covered only by the site-restricted web search.

## Remarks added after the review

An independent AI referee rederived §§1–6 by hand, looking for an error, and found **all three claims correct,
with no gap and no repair needed** ([report](../sinaiscenery-review/REPORT.md)). Not human peer review.

1. **Pressed points, all hold.** (1.4): the constants are uniform in the killing function, which §3 needs. §3: the
   strict/non-strict convention makes the C_v disjoint even when minima tie; the 5h/2 versus 3h margin covers the
   edge case at ρ⁺; in (3.1) the e^{Cs} loss is beaten by e^{−ce^s}, and Cauchy–Schwarz is used exactly where
   independence fails. (4.1): w_j ≤ C r^{n(j)} with no assumption on F. (4.2): the valley events are disjoint; the
   constants are not circular (C₀, then κ and Λ, then δ₂, s₀, Q, then c₃); the telescoping bound needs only
   F(u) → 0. (5.2)–(5.3) and Jensen: both directions work, because the occupation bound also applies to the
   non-monotone killing function.
2. **Source.** The open statements are quoted faithfully and claims 1–3 agree with both regimes of Zindy's
   Theorem 1.1. Zindy does not define "the case ε = 0" formally; the text covers its natural readings.
3. **Boundary.** The referee's own derivation gives the threshold c ≤ σ²/4 with equality included; for
   F ~ c/u² the integral converges for every c > 0, so the answer is −∞.
4. **Structure.** The −∞ half covers all n (at every large scale every candidate minimum is ruined, and the windows
   [e^h, e^{2h}] cover all large n). Scenery near a is needed only at a bounded number of core sites. No 0–1 law
   is used. For one valley the off-core loss is O(δ₂), which is enough since ρ and η are arbitrary.
5. **Numerics by the referee** (floating point): the ODE exponents match; a lazy killed walk with σ² = ½ gives
   exponents 1.1708 and 2.0000 as predicted; in the log-corrected case at ½, 1 and 2 times σ²/4 it gives 0.534,
   1.043 and 2.000 against 0.5, 1 and 2 (the first two still drifting towards the prediction). Nobody simulated
   the walk in the environment itself.
6. **Literature.** No earlier resolution found in the 11 citing works on OpenAlex (titles only), arXiv, zbMATH
   Open, Zenodo or the web. MathSciNet and Google Scholar were not tried. Zindy's own proof, the two earlier
   repository notes and the texts of the citing papers were not checked. The report lists four optional
   presentation remarks.
