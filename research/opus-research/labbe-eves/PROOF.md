# When does a Λ-Fleming–Viot process have an infinite sequence of Eves?

*AI-generated research draft. It has not been peer reviewed. All steps were checked by hand only; no verification script accompanies this file.*

## 0. Source, verdict, scope

**Source.** C. Labbé, *From flows of Λ-Fleming–Viot processes to lookdown processes via flows of partitions*, Electron. J. Probab. 19 (2014), paper 55, [arXiv:1107.3419](https://arxiv.org/abs/1107.3419), §1.2, p. 7.

- **Conjecture 1.10.** "In regime Infinite no dust, the Λ-Fleming-Viot process admits almost surely an infinite sequence of Eves without further condition on Λ."
- **Conjecture 1.12.** "In regime Infinite with dust when ∫_{[0,1)} x log(1/x) ν(dx) = ∞, every initial type of the lookdown representation gets a positive frequency at a certain time. However there does not exist an infinite sequence of Eves."

Here Λ is a finite measure on [0,1) and ν(du) = u⁻²Λ(du). Below Λ({0}) = 0, which holds in every regime considered. Regimes: *Discrete* if ν is finite; *Infinite with dust* if ν is infinite and ∫uν(du) < ∞; *Infinite no dust* if ∫uν(du) = ∞ and ∫^∞ dq/Ψ(q) = ∞, with Ψ(q) = ∫(e^{−qu} − 1 + qu)ν(du); *CDI* if ∫^∞ dq/Ψ(q) < ∞.

**Verdict.** Conjecture 1.10 is **DISPROVED as stated**, and proved under a logarithmic moment condition near u = 1 that cannot be weakened. The second assertion of Conjecture 1.12 is **PROVED**.

> **Theorem 1 (dust).** If ν ≠ 0 and ∫uν(du) < ∞, then almost surely there is no infinite sequence of Eves.
>
> **Theorem 2 (no dust).** In the regime Infinite no dust, if ∫_{(1/2,1)} log(1/(1−u)) ν(du) < ∞, then almost surely there is an infinite sequence of Eves.
>
> **Theorem 3 (the condition is optimal).** Let ν₁ be any finite measure on (1/2,1) with ∫ log(1/(1−u)) ν₁(du) = ∞. There is a Λ in the regime Infinite no dust with ν = ν₁ on (1/2,1) for which almost surely there is no infinite sequence of Eves.

A concrete instance of Theorem 3: Λ(du) = du/max(1, log(1/u)) on (0,1/2], and ν₁ the image of the law with tail x^{−1/2} (x ≥ 1) under x ↦ 1 − e^{−x} (all these points exceed 1/2).

**Not claimed.** Nothing about the regime CDI (Conjecture 1.8), nothing about the *first* assertion of Conjecture 1.12, and no necessary and sufficient condition for each individual Λ. Theorem 3 says the condition of Theorem 2 is the best one that looks only at ν near 1.

**Mechanism.** Let y be the mass outside the primitive Eve and q the share of one type inside y. Then q is a bounded martingale that moves only when a parent is chosen outside the Eve. It settles strictly between 0 and 1 exactly when the total quadratic variation is finite. The process log(1/y) moves through a "scale" axis, and the mass uν(du) placed at height log(1/u) contributes only while log(1/y) is near that height. Without dust the total mass on the axis is infinite. If the environment makes very large jumps (heavy mass of ν near 1), log(1/y) jumps over most of the axis, and the contribution can still be finite.

## 1. The remainder process

Write ℓ(u) = log(1/(1−u)). Let ρ be the Λ-Fleming–Viot process, 𝓕_t its filtration, e₁ the primitive Eve. For a Borel set A, a_t = ρ_t(A) is a bounded martingale with limit 1{e₁∈A}, so P(e₁∈A | 𝓕_t) = a_t. Fix A, a set B disjoint from A, and work under P^A = P(· | e₁∈A) (or, when starting at time t₀, P(· | 𝓕_{t₀}, e₁∈A)), assuming a₀ ∈ (0,1). Put

  y_t = 1 − a_t, b_t = ρ_t(B), q_t = b_t/y_t.

Under P the pair (a,b) has no continuous martingale part. At rate ν(du) a mark u arrives, the parent lies in A, B or the rest with probabilities a, b, 1−a−b, all masses are multiplied by 1−u, and the parent's group gains u (small jumps compensated).

**No absorption.** Outside CDI, y_t > 0 for all t, P^A-a.s. By duality with the Λ-coalescent Π, E[a_tⁿ] = E[a₀^{#Π^{(n)}_t}], and letting n→∞ gives P(a_t = 1) = E[a₀^{#Π_t}] = 0, because #Π_t = ∞. As y is a nonnegative martingale under P, absorbed at 0, it satisfies inf_{[0,T]} y > 0 a.s. for every T. Also y_t → 0 P^A-a.s.

**Generator under P^A.** P^A has density process a_t/a₀. A mark with parent in A^c changes y to y' = y(1−u)+u, and 1−y' = (1−u)(1−y). A mark with parent in A changes y to y(1−u). Hence, for smooth f,

  𝒜f(y) = ∫ν(du) { [1−(1−u)y]·[f(y(1−u)) − f(y)] + (1−u)y·[f(y(1−u)+u) − f(y)] }.  (1)

Call the first kind *deaths* and the second kind *births*. The bracket is O(u²) as u→0, so the integral converges. At a birth, conditionally on y and u, the parent lies in B with probability q. With r = u/(y(1−u)+u),

  q ↦ (1−r)q + rε, P(ε=1) = q, P(ε=0) = 1−q;  (2)

at a death q does not change. So q is a bounded P^A-martingale. Since E[q'²] − q² = r²q(1−q),

  E^A[(q_t − q₀)²] = E^A ∫₀^t q_s(1−q_s) G(y_s) ds, G(y) = y∫(1−u) r²ν(du),  (3)

also at stopping times. Define

  Ḡ(y) = ∫ u·min(u/y, y/u) ν(du) = ∫_{u≤y}(u²/y)ν(du) + yν((y,1)).

Because y(1−u)+u = y+u(1−y) lies between max(y,u) and 2max(y,u), with β₀ = ν((1/2,1)),

  G ≤ Ḡ on (0,1), Ḡ(y) ≤ 8G(y) + β₀y for y ≤ 1/2.  (4)

**Lemma 1 (Eves and q).** Let J ⊂ [0,1] be an interval and A = J^c. On the event Ω_E that an infinite sequence of Eves exists and e₁ ∉ J, one has, a.s., lim_t ρ_t(B)/ρ_t(J) ∈ {0,1} for every fixed Borel B ⊂ J, in every non-CDI regime.

*Proof.* Use the lookdown construction with i.i.d. uniform initial types ξ₀(i). Conditionally on (ρ_s)_{s≤t}, the types ξ_t(i), i ≥ 1, are i.i.d. with law ρ_t, and in order of levels the successive distinct types are ξ₀(1), ξ₀(2), … (outside CDI no type disappears). Hence, for Borel sets B₁,…,B_k,

 P(ξ₀(1)∈B₁,…,ξ₀(k)∈B_k | (ρ_s)_{s≤t}) = ∫_{B₁}ρ_t(dx₁) ∫_{B₂∖{x₁}} ρ_t(dx₂)/(1−ρ_t{x₁}) ⋯ ∫_{B_k∖{x₁,…,x_{k−1}}} ρ_t(dx_k)/(1−ρ_t{x₁,…,x_{k−1}}).

Let t→∞. By the definition of Eves, on Ω_E the right side tends to ∏1{e_i∈B_i}; by Lévy's theorem the left side tends to the conditional probability given the whole of ρ. So ξ₀(i) = e_i for all i, a.s. on Ω_E. (This is Labbé's Proposition 1.5, on the event.) As the ξ₀(i) are i.i.d. uniform, j = min{i : ξ₀(i)∈J} is finite. On Ω_E with e₁∉J we have j ≥ 2 and e₁,…,e_{j−1} ∉ J, so ρ_t({e_j})/ρ_t([0,1]∖{e₁,…,e_{j−1}}) → 1 implies ρ_t({e_j})/ρ_t(J) → 1. The limit is therefore 1{e_j∈B}. ∎

**Lemma 2 (criterion for nonexistence).** Suppose that for some y₁ ∈ (0,1/2], with τ = inf{t : y_t > y₁},

  E^A_δ ∫₀^τ Ḡ(y_t)dt → 0 as δ→0,  (5)

where E^A_δ refers to y₀ = δ. Then, outside CDI, a.s. there is no infinite sequence of Eves.

*Proof.* Start from Lebesgue measure at time 0, J = [1−δ,1], A = J^c, B = [1−δ/2,1], so y₀ = δ and q₀ = 1/2. As y is a P-martingale, for every z

  P^A(sup_t y_t ≥ z) ≤ δ/(z(1−δ)),  (6)

so P^A(τ<∞) → 0. By (3), (4), (5), E^A[(q_{t∧τ}−1/2)²] → 0 uniformly in t. Hence P^A(q_∞ ∈ (1/4,3/4)) → 1 as δ→0. By Lemma 1, P(Ω_E) ≤ P(e₁∈J) + P^A(q_∞∈{0,1}) → 0. ∎

**Lemma 3 (descent).** Let V ⊂ [η,1) be Borel, 0 < η ≤ 1/2, 0 < ν(V) < ∞, and c₀(θ) = ∫_V(1−(1−u)^θ)ν(du). There is y₁ = y₁(η) ∈ (0,1/2) such that for all θ ∈ (0,1/2] and y ≤ y₁: 𝒜y^θ ≤ −¼c₀(θ)y^θ. Consequently, with τ = inf{t : y_t > y₁},

  E_y ∫₀^τ y_t^θ dt ≤ 4y^θ/c₀(θ), y ≤ y₁.  (7)

*Proof.* The contribution of one mark size u to 𝒜y^θ is (1−y)^{−1}[y·k(y(1−u)+u) + (1−y)·k(y(1−u)) − k(y)] with k(y) = (1−y)y^θ. The two arguments have mean y, and k'' = θ(θ−1)y^{θ−2} − θ(θ+1)y^{θ−1} < 0. By Jensen every u contributes at most 0. For u ∈ V, the deaths contribute at most −(1−y)y^θ(1−(1−u)^θ) ≤ −½y^θ(1−(1−u)^θ), and the births at most y(1−y^θ) ≤ yθlog(1/y). Now y·log(1/y) = y^θ·y^{1−θ}log(1/y) ≤ y^θ·y^{1/2}log(1/y) ≤ (η/4)y^θ for y ≤ y₁(η). By concavity of θ ↦ 1−(1−η)^θ we have c₀(θ) ≥ ν(V)θη. So the births from V contribute at most ¼c₀(θ)y^θ, which gives the claim. (7) follows by optional stopping, since y^θ is bounded and nonnegative. ∎

## 2. Proof of Theorem 1

Take η with ν([η,1)) > 0, V = [η,1), θ = 1/2, and y₁ from Lemma 3. Constants C do not depend on y₀.

*Sojourn bound.* For z>0 let N_z be the time before τ that y spends in [z,2z). From the first entry into [z,2z), (7) gives z^{1/2}·E[N_z] ≤ 4(2z)^{1/2}/c₀(1/2), so E[N_z] ≤ C. With (6), E^A_δ[N_z] ≤ C·min(1, 2δ/z) for δ ≤ 1/2.

For fixed v put κ_v(y) = min(v/y, y/v). Then κ_v ≤ Σ_{j∈ℤ} 2^{1−|j|}·1{y ∈ [2^jv, 2^{j+1}v)}. Therefore R_δ(v) := E^A_δ∫₀^τκ_v(y_t)dt ≤ Σ_j 2^{1−|j|}·C·min(1, 2δ/(2^jv)) is bounded uniformly in v and δ, and tends to 0 as δ→0 for each fixed v. As Ḡ(y) = ∫vκ_v(y)ν(dv) and vν(dv) is a finite measure, dominated convergence yields E^A_δ∫₀^τḠ(y_t)dt = ∫R_δ(v)vν(dv) → 0. Lemma 2 applies. ∎

## 3. Proof of Theorem 3

**Choice of Λ.** Let m(s) = ∫min(ℓ(u),s)ν₁(du) for s>0. It is nondecreasing and, by hypothesis, m(s)→∞. Choose σ_k ≥ 2^k (k ≥ 1) with m(σ_k) ≥ 2^k. Put

  φ(s) = Σ_{k≥1}σ_k^{−1}1{s ≤ σ_k},

which is nonincreasing and bounded by 1. Let Λ(du) = φ(log(1/u))du on (0,1/2] and ν = ν₁ on (1/2,1).

*Regime.* ∫_{(0,1/2]}uν(du) = ∫_{log2}^∞φ(s)ds ≥ Σ_k(1 − σ_k^{−1}log 2) = ∞. As φ ≤ 1, Ψ(q) ≤ q²∫₀^{1/q}du + q∫_{1/q}^{1/2}du/u + qν₁((1/2,1)) = O(q log q), so ∫^∞dq/Ψ(q) = ∞. The regime is Infinite no dust.

**Occupation bound.** Apply Lemma 3 with V = (1/2,1), and y₁, τ accordingly. Let U_δ(s) = E^A_δ∫₀^τ1{log(1/y_t) ≤ s}dt. For s ≥ 2 take θ = 1/s; on the event in question y_t^θ ≥ e^{−1}. Moreover c₀(1/s) = ∫(1−e^{−ℓ/s})ν₁ ≥ (1−e^{−1})m(s)/s. So (7) gives

  U_δ(s) ≤ C·s/m(s), s ≥ 2, C independent of δ.  (8)

For fixed s, the strong Markov property at the first time that y ≥ e^{−s}, with (6) and (8), gives U_δ(s) → 0 as δ→0.

**Conclusion.** Let y ≤ y₁ and s = log(1/y). As u ↦ φ(log(1/u)) is nondecreasing,

- ∫_{u≤y}(u²/y)ν(du) = y^{−1}∫₀^yφ(log(1/u))du ≤ φ(s);
- y∫_{y<u≤1/2}ν(du) = ∫₀^{s−log2}e^{−r}φ(s−r)dr ≤ Σ_kσ_k^{−1}∫₀^∞e^{−r}1{s ≤ σ_k+r}dr;
- yν₁((1/2,1)) ≤ β₀y^{1/2}.

Hence

 E^A_δ∫₀^τḠ(y_t)dt ≤ Σ_kσ_k^{−1}[U_δ(σ_k) + ∫₀^∞e^{−r}U_δ(σ_k+r)dr] + β₀·E^A_δ∫₀^τy_t^{1/2}dt.

The last term is O(δ^{1/2}) by (7). By (8) and monotonicity of m, U_δ(σ_k+r) ≤ C(1+r)σ_k/m(σ_k), so the k-th term of the sum is at most C'/m(σ_k) ≤ C'2^{−k}, uniformly in δ. Each term tends to 0 as δ→0. By dominated convergence (5) holds, and Lemma 2 finishes the proof. ∎

*The concrete instance.* φ(s) = 1/max(1,s) = ∫₁^∞σ^{−2}1{s≤σ}dσ is a continuous mixture of the same type, ∫^∞φ = ∞, m(s) ≍ s^{1/2}, and the sum is replaced by ∫₁^∞σ^{−2}·σ/m(σ)dσ < ∞. The rest is unchanged.

## 4. Proof of Theorem 2

### 4.1 Reduction

Fix t₀>0. In this regime ρ_{t₀} is purely atomic with infinitely many atoms, and ρ_t is carried by these atoms for t ≥ t₀; in particular e₁ is one of them. Condition on 𝓕_{t₀}.

**Claim.** For every nonempty finite set A of atoms, P^A = P(·|𝓕_{t₀}, e₁∈A) satisfies ∫_{t₀}^∞Ḡ(y_t)dt = ∞ a.s., where y = 1−ρ(A).

*The claim implies the theorem.* First, ∫_{t₀}^∞y_tdt < ∞ P^A-a.s.: y→0, so for some integer T no value above y₁ occurs after T, and (7) with θ = 1/2, started at T, applies. For an atom x∉A let q^x = ρ({x})/y, with limit q^x_∞. By (3), ∫q^x(1−q^x)G(y_t)dt < ∞ a.s. If q^x_∞ ∈ (0,1), this gives ∫_T^∞G(y_t)dt < ∞ for some T. By (4), ∫_T^∞Ḡ(y_t)dt < ∞, and ∫_{t₀}^TḠ(y_t)dt < ∞ because inf_{[t₀,T]}y > 0 (and Ḡ is bounded on [ε,1) for every ε > 0). This contradicts the claim. So q^x_∞ ∈ {0,1} for all x∉A, a.s. As Σ_{x∉A}q^x_t = 1, at most one limit equals 1; as each q^x is a bounded martingale, Σ_xE[q^x_∞] = Σ_xq^x_{t₀} = 1. Hence exactly one atom e(A) ∉ A has q^{e(A)}_∞ = 1. This holds a.s. on {e₁∈A}, simultaneously for the countably many finite sets A. Define e₂ = e({e₁}), e₃ = e({e₁,e₂}), and so on. This is an infinite sequence of Eves. ∎

It remains to prove the claim. Write s = log(1/y), and regard functions of y as functions of s ∈ [0,∞), a prime denoting d/ds = −y d/dy.

### 4.2 Auxiliary functions

  I = ∫min(u²/y, u)ν(du), Ĩ = ∫u²/(y+u)ν(du), S̃ = Ĩ' = ∫u²y/(y+u)²ν(du).

Then I/2 ≤ Ĩ ≤ I, S̃ ≤ Ĩ, S̃ ≤ Ḡ, and |S̃'| ≤ S̃, since the integrand of S̃' is −u²y(u−y)/(y+u)³. Without dust, Ĩ(s) → ∞ as s→∞. Let

  μ̄(r) = ν{u > 1/2 : ℓ(u) > r}, M = ∫₀^∞μ̄(r)dr = ∫_{(1/2,1)}ℓ(u)ν(du) < ∞, β = ∫_{(1/2,1)}uν(du).

**The functions F_N, Ψ_N.** Let F = log(1+Ĩ), so F' = S̃/(1+Ĩ) ≤ 1 and |F''| ≤ 2F'. For N ≥ 1 let

- F_N(s) = ∫₀^sF'(t)e^{−(t−N)^+}dt, so F_N' ≤ F', F_N' ≤ 1, |F_N''| ≤ 3F_N' a.e., and F(N)−F(0) ≤ F_N(∞) ≤ F(N)+1;
- J_N(s) = ∫₀^∞μ̄(r)F_N'(s+r)dr = ∫_{(1/2,1)}[F_N(s+ℓ(u))−F_N(s)]ν(du), so J_N ≤ M and |J_N'| ≤ 3J_N;
- Ψ_N(s) = ∫₀^sJ_N(t)/(1+Ĩ(t))dt, so Ψ_N' ≤ M and |Ψ_N''| ≤ 4Ψ_N'.

**Ψ_N is small compared with F_N.** By Fubini, with x = t+r,

  Ψ_N(∞) = ∫₀^∞F_N'(x)k(x)dx, k(x) = ∫₀^xμ̄(r)/(1+Ĩ(x−r))dr.

Here k ≤ M, and k(x)→0 as x→∞ by dominated convergence, because M < ∞ and Ĩ→∞. *This is where the logarithmic moment is used.* Hence for every ε>0 there is C_ε, independent of N, with

  Ψ_N(∞) ≤ εF_N(∞) + C_ε.  (9)

### 4.3 Generator bound

Let 𝒜' be the operator (1) with the births of size u > y omitted, and let y ≤ 1/2. Let g ≥ 0 be nondecreasing in s, C¹ with Lipschitz derivative and |g''| ≤ 4g'. Contributions to 𝒜'g(s):

- **u ≤ y.** A death raises s by ℓ(u) = u+O(u²) and changes g by g'(s)(u+O(u²)). A birth lowers s by log(1+x), x = u(1−y)/y ≤ 1, and changes g by −g'(s)(x+O(x²)). Weighted, the sum is g'(s){[1−(1−u)y]u − (1−u)u(1−y) + O(u²/y)}. As [1−(1−u)y]u − (1−u)u(1−y) = u², it equals g'(s)·O(u²/y).
- **y < u ≤ 1/2.** Only deaths, with weight in [1/2,1] and ℓ(u) ∈ [u, 2u·log2]. The contribution lies between c₁ug'(s) and C₁ug'(s) for absolute constants 0 < c₁ < C₁.
- **u > 1/2.** Only deaths, with weight at most 1. The contribution lies between 0 and g(s+ℓ(u))−g(s).

For g = F_N, using F_N' ≤ S̃/(1+Ĩ) and I ≤ 2Ĩ:

  𝒜'F_N ≤ C F_N'·I + J_N ≤ 2C S̃ + J_N ≤ 2C Ḡ + J_N.

For g = Ψ_N we use ∫_{u≤y}(u²/y)ν ≤ Ḡ and ∫_{y<u≤1/2}uν ≥ I − Ḡ − β ≥ Ĩ − Ḡ − β:

  𝒜'Ψ_N ≥ −C M Ḡ + c₁Ψ_N'(Ĩ−β) ≥ −C M Ḡ + (c₁/2)J_N

as soon as Ĩ(y) ≥ 2β+1, that is for y ≤ y₂, some y₂ ≤ 1/2 (note (Ĩ−β)/(1+Ĩ) ≥ 1/2 there). With K = 2/c₁ and Φ_N = F_N − KΨ_N,

  𝒜'Φ_N ≤ C₂Ḡ for y ≤ y₂, with C₂ independent of N.  (10)

### 4.4 Conclusion

Suppose E = {∫_{t₀}^∞Ḡ(y_t)dt < ∞} has positive P^A-probability. The compensator of the number of births with u > y_{t−} is ∫y_t∫_{u>y_t}(1−u)ν(du)dt ≤ ∫Ḡ(y_t)dt, so on E there are finitely many such births. Fix T > t₀ and let

- σ = the first time after T of a birth with u > y_{t−};
- η = inf{t ≥ T : y_t > y₂};
- ζ_n = inf{t ≥ T : ∫_T^tḠ(y_r)dr > n}, and R = σ∧η∧ζ_n.

As y→0, almost every point of E lies in {R = ∞} for some T and n. We show P^A(R = ∞) = 0 for all T, n; we may assume y_T ≤ y₂.

Let Z_t = Φ_N(s_{t∧R}), except that a jump at σ is not performed: if R = σ ≤ t, put Z_t = Φ_N(s_{σ−}). Before R the drift of Z is 𝒜'Φ_N. For fixed N the function Φ_N is bounded, and by (10) Z_t − C₂∫_T^{t∧R}Ḡ(y_r)dr is a supermartingale. Therefore

  E^A[Z_t | 𝓕_T] ≤ F_N(s_T) + C₂n ≤ F(s_T) + C₂n.

Always Z_t ≥ −KΨ_N(∞). On {R = ∞} we have s_t→∞, so Z_t → F_N(∞) − KΨ_N(∞). Letting t→∞ by bounded convergence,

  P^A(R = ∞ | 𝓕_T)·F_N(∞) − KΨ_N(∞) ≤ F(s_T) + C₂n.

Divide by F_N(∞), which tends to ∞ as N→∞ because F(N) = log(1+Ĩ(N)) → ∞, and use (9): P^A(R = ∞ | 𝓕_T) ≤ Kε for every ε>0. So it is 0, P^A(E) = 0, and the claim and Theorem 2 are proved. ∎

## 5. Consistency checks and points to attack

- Λ(du) = du (Bolthausen–Sznitman): ν(du) = u^{−2}du is bounded near 1, so Theorem 2 applies, in agreement with Labbé's Proposition 1.9.
- Theorem 1 contains Labbé's Theorem 1.11 (regime Discrete, and dust with ∫u log(1/u)ν < ∞).
- Theorem 3 is not an artefact of being close to dust or to CDI: the small part may be Λ(du) = du/log(1/u), and ν₁ may have every logarithmic moment of order below 1/2.
- Steps to check first: (a) the generator bound for Ψ_N in §4.3 and the constant K, which must not depend on N; (b) the identity (9), the only use of the logarithmic moment; (c) Lemma 3 with θ = 1/s → 0, uniformly in θ, which yields (8); (d) Lemma 1, which passes from existence of Eves on an event to q_∞ ∈ {0,1}.
- Regularity: F_N and Ψ_N are C¹ with Lipschitz derivative. This is enough for Itô's formula here, as the process has no continuous martingale part; it is applied up to the exit time of y from [1/n,1), with n→∞.

## 6. Literature search (25 December 2026)

OpenAlex (title and text queries on "Eves", "Eve property", "Λ-Fleming–Viot", and the titles listed as citing the source), general web search including Zenodo, hexagonmath.org and arXiv. The texts of arXiv:2405.10193, 2503.01320, 1506.07298 and 2308.09218 were searched for "Eve" and "Labbé". No resolution of Conjecture 1.10 or of the second assertion of 1.12 was found. Related but different: Duquesne–Labbé, *On the Eve property for CSBP* (EJP 2014), which treats branching processes, where no common environment acts. Two earlier drafts in this repository (`probability/labbe-fleming-viot-dust-activation-criterion.md` and `probability/labbe-cdi-distinct-extinction-times.md`) address the first assertion of 1.12 and Conjecture 1.8, and state that Conjecture 1.10 and the second assertion of 1.12 are not covered. Nothing here relies on them. An empty search is weak evidence of novelty.

## Remarks added after the review

An independent AI referee rederived every displayed formula and found **all three statements correct, with no gap
and no repair needed** ([report](../labbe-eves-review/REPORT.md)). This is not human peer review. The author's own
check script was never run: the command that would have saved and run it was refused by the session's permission
system and was not retried. The wording change below has not been carried out in the text above.

1. **Wording.** "Cannot be weakened" is true only among conditions on ν near 1. The logarithmic moment is not
   necessary for an individual Λ: with Λ(du) = du on (0, 1/2], Eves exist for every finite ν₁. The text disclaims
   necessity, but its verdict line should say so too.
2. **Source** (v4 = the EJP version, read directly). The quotations are accurate. "Infinite no dust" requires only
   ∫xν = ∞ and ∫^∞ du/Ψ = ∞, with Λ({1}) = 0 as a standing assumption. Conjecture 1.10 says "without further
   condition on Λ", so statement 3 does contradict it. Statement 1, restricted to the case in 1.12, is that
   conjecture's second assertion. The example is in the regime: Λ is finite with no atom at 0 or 1 and
   Ψ(q) = O(q log q).
3. **The three steps the author doubted hold.** §4.3–4.4 and bound (9): the first-order terms for u ≤ y sum to
   exactly u²; the J_N terms cancel with K = 2/c₁ (c₁ ≈ 0.169 absolute), so K and C₂ do not depend on N; (9) follows
   from Fubini and dominated convergence, using exactly the finite logarithmic moment and the absence of dust
   (numerically sup 𝒜'Φ_N/Ḡ stays below 0.37 for N = 5 to 320). Lemma 3 as θ → 0: the birth term carries an
   explicit factor θ, matched by c₀(θ) ≥ θην(V), so y₁ depends only on η and (8) holds uniformly in δ. Lemma 1 is
   a valid version, on an event, of Labbé's Proposition 1.5, and the text proves it.
4. **Probability exactly 0 or 1.** The text does not rely on "finite variation implies interior limit": it takes
   initial outside mass δ → 0, so the expected total variation tends to 0 and P(Eves exist) ≤ δ + o(1); that
   probability does not depend on δ, so it is exactly 0. Existence holds almost surely for countably many atom
   sets at once.
5. **Simulation by the referee** (evidence only): E[4q(1−q)] levels off at 0.71 for the text's example and 0.48 for
   a second infinite-moment case, and falls to 0.005 for a finite-moment case.
6. **Taken as known, not reproved:** the conditional i.i.d. property of the lookdown construction, coalescent
   duality, the Ψ criterion for coming down from infinity, Labbé's Proposition 1.3.
7. **Literature.** No earlier resolution found (OpenAlex with 22 citing titles, zbMATH, Crossref in part, the
   arXiv API, the web). Worth citing: Achaz–Lambert–Schertzer (arXiv:1801.00683), which restates Conjecture 1.8
   only. Not reached: Semantic Scholar, MathSciNet, Google Scholar, the citing theses.

## Remarks added after the second review

A second independent AI referee found **all three statements correct, with no gap and no repair needed**
([report](../labbe-eves-review2/REPORT.md)). Not human peer review.

1. **Own analysis first.** With y the mass outside the first Eve and q a sub-type's share of it, q is a martingale
   with bracket q(1−q)V(y)dt, V(y) = y∫(u/(u+(1−u)y))²ν(du). With L = log(1/y), ∫V dL is infinite exactly when
   there is no dust; L moves at speed about c + ∫_{u>y}uν(du) when the logarithmic moment is finite and
   superlinearly when it is infinite. This gives the same thresholds as the text.
2. **Small jumps in the example of (3):** their contribution is summable (the occupation bound gives
   ∫σ^{−3/2}dσ < ∞); the example is in "Infinite no dust" as the source defines it.
3. **Positive probability to almost surely:** the outside mass δ → 0 gives P(Eves) ≤ δ + o(1), and that
   probability does not depend on δ, so it is 0; no zero-one law is needed.
4. **Theorem 2 for irregular Λ:** a pointwise generator bound with the obvious logarithmic test function would
   fail; the corrector KΨ_N fixes this with constants independent of N. A floating-point stress test on a lacunary
   Λ kept the ratio in bound (10) at or below 0.80 for N = 20 to 8000.
5. **Simulation** (the referee's own code, evidence only), tracking E[4q(1−q)] until log(1/y) reached 1e40:
   infinite-moment example, plateau at 0.779; finite-moment case, decay to 0.031.
6. **Known theorems:** no contradiction. Labbé's Theorems 1.6 and 1.11 and Proposition 1.9 do not cover the
   counterexample; every Beta(2−α, α) case has a finite logarithmic moment near 1; in Duquesne–Labbé's Theorem 2
   branching processes lack the common catastrophes y → (1−u)y that cause the failure here.
7. **Independence.** This file ends with a summary of the first review, which the second referee saw while reading
   the proof, after its own analysis was written and before its verdicts; it opened the first referee's folder
   only afterwards. The two reports agree on every point.
8. **Not checked:** the standard lookdown, duality and coming-down facts and Labbé's Proposition 1.3.
