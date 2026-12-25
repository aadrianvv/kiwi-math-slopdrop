# Capacity is necessary for every tree-indexed process: Pemantle's Conjectures 1 and 2

*AI-generated research draft. It has not been peer reviewed.*

## 0. Source, verdict, scope

**Source.** R. Pemantle, *Tree-indexed processes*, Statistical Science 10 (1995), [doi:10.1214/ss/1177010038](https://doi.org/10.1214/ss/1177010038), [arXiv:math/0404100](https://arxiv.org/abs/math/0404100), §5, pp. 24–25 of the arXiv version, where the converse of the "Basic Second Moment Theorem" is called "the most important open problem about tree-indexed processes".

- **Conjecture 1.** "Given a tree-indexed process Ω, S, B, µ, let f(n) = µⁿ(π_n(B))⁻¹ be the probability [sic: its reciprocal] that a sequence of n IID picks from µ is extendable to some sequence in B. Then P(Γ;B) > 0 implies cap_f(Γ) > 0."
- **Conjecture 2.** "Given a tree-indexed process, let x(ω) be any random element of ∂Γ which is a witness to A(Γ;B) when A occurs and is undefined otherwise. Let ν be the law of x, which is a subprobability measure of total mass P(Γ;B). If P(Γ;B) > 0, then 𝓔_f(ν) < ∞, with f as in the previous conjecture."

**Setting (as in the source, §2.1 and §2.3).** Γ is a locally finite rooted tree with root ρ and no leaves (vertices without infinite descent are irrelevant and are removed). The labels X(v), v ≠ ρ, are i.i.d. with law µ on a measurable space S. B ⊂ S^ℕ is a target set, π_n the projection to the first n coordinates, and A(Γ;B) is the event that some ray (ρ,v₁,v₂,…) has (X(v₁),X(v₂),…) ∈ B; P(Γ;B) is its probability. The energy is 𝓔_f(σ) = ∬f(|ξ∧η|)dσ dσ, with f(∞) = lim f, and cap_f is the reciprocal of the infimum of 𝓔_f over probability measures on ∂Γ. We write D_n = π_n(B), p_n = µⁿ(D_n) = 1/f(n), p₀ = 1. S is standard Borel and B is Borel, so that D_n is universally measurable. (In general it is enough that all the π_n(B) are measurable.)

**Verdict.** Both conjectures are **PROVED**, in quantitative form, for every Γ, µ and B.

> **Theorem 1.** P(Γ;B) ≤ C·cap_f(∂Γ), with an absolute constant C (C = 82000 works).
>
> **Theorem 2.** If x is any measurable choice of a witness on A(Γ;B) and ν is its law, then 𝓔_f(ν) ≤ 16C·P(Γ;B).

With the Basic Second Moment Theorem (P(Γ;B) ≥ cap_f/M if B is quasi-Bernoulli with constant M, i.e. P(v,w∈W) ≤ M f(|v∧w|)P(v∈W)P(w∈W)), this gives the consequence stated in the source: for quasi-Bernoulli B, P(Γ;B) > 0 if and only if cap_f(∂Γ) > 0.

**Not claimed.** The constant is far from optimal (2 is the known constant for Bernoulli B). Nothing is claimed about Conjectures 3 and 4 of the source, about Salisbury's problem in its original form, or about a lower bound without a quasi-Bernoulli assumption.

**Method.** (§1) The first witness, taken together with its label sequence, has small energy for a kernel on Γ × B. This needs no hypothesis on B. (§2) A deterministic inequality, Theorem B, compares that energy with 𝓔_f of the projection to Γ. This is the new step. (§3, §4) Compactness, and a standard capacitary argument for arbitrary witnesses.

## 1. The joint energy of the first witness

Fix N ≥ 1 with p_N > 0. (If p_N = 0 for some N, then P(Γ;B) = 0, since Γ has countably many vertices, and there is nothing to prove.) Γ_k is the set of vertices at level k, and "v ≤ w" means that v is an ancestor of w or v = w. For w ∈ Γ_N let Y_w ∈ S^N be the labels on the path to w, without the root. Let A_N be the event that Y_w ∈ D_N for some w ∈ Γ_N. Then A(Γ;B) ⊂ A_N.

**Admissible measures.** Let ν be a finite measure on Γ_N × S^N of the form ν(w,dy) = h_w(y)µ^N(dy), where h_w is bounded, nonnegative and vanishes off D_N. For v ∈ Γ_k, k ≤ N, and y ∈ S^k put

  h_v(y) = Σ_{w∈Γ_N, w≥v} ∫h_w(y,z)µ^{N−k}(dz),

the density of the law of (first k labels) on {w ≥ v}. For c ∈ Γ_{k+1} and y ∈ S^k put h_c^−(y) = ∫h_c(y,s)µ(ds). Everywhere on S^k,

  h_v = Σ_{c child of v} h_c^−, and h_v(y) > 0 implies y ∈ D_k.  (1)

(The second statement holds because some (y,z) ∈ D_N exists.) Write ν(v) = ∫h_v dµ^k for the mass of {w ≥ v}, and |ν| for the total mass, so h_ρ = |ν|. For w ∈ Γ_N let h_{w|k} be the density on S^k of the first k labels under ν(w,·). Define

  J(ν) = Σ_{w,w'∈Γ_N} ∫h_{w|k}h_{w'|k}dµ^k, k = |w∧w'|.

**Lemma 1.** Order Γ_N by depth-first search, let w* be the first w with Y_w ∈ D_N (on A_N), and let ν be the law of (w*,Y_{w*}), a measure of mass P(A_N). Then ν is admissible and J(ν) ≤ 2P(A_N).

*Proof.* ν(w,dy) ≤ P(Y_w∈dy, y∈D_N), so 0 ≤ h_w ≤ 1_{D_N} (choose such a Borel version, after replacing D_N in this step by a Borel subset of full measure). Let Z = Σ_w h_w(Y_w). Then E Z = Σ_w∫h_wdµ^N = P(A_N). Let w' > w and u = w∧w', |u| = k. If b is the child of u towards w', then all leaves below b come after w. So {w* = w} and Y_w depend only on labels of vertices that are not on the path from b to w'. Hence, given these labels, the last N−k labels of Y_{w'} are i.i.d. µ, and

  E[1{w*=w}h_{w'}(Y_{w'})] = ∫ν(w,dy)h_{w'|k}(y₁,…,y_k) = ∫h_{w|k}h_{w'|k}dµ^k.

The same holds, trivially, for w' = w with k = N. Summing over w ≤ w' gives P(A_N) = E Z ≥ Σ_{w≤w'}∫h_{w|k}h_{w'|k}dµ^k ≥ ½J(ν). ∎

## 2. The comparison theorem

Let 𝓔(ν) = Σ_{w,w'∈Γ_N}ν(w)ν(w')/p_{|w∧w'|}.

> **Theorem B.** For every admissible ν, 𝓔(ν) ≤ C₀J(ν) with C₀ = 41000.

Assume |ν| > 0. Let Q = ν/|ν|, a probability on pairs (w,y). Write w_k for the ancestor of w at level k and y_{≤k} for the first k labels. Along the random path put

  H_k = h_{w_k}(y_{≤k}) (0≤k≤N), H_k^− = h^−_{w_{k+1}}(y_{≤k}) (0≤k<N), d_k = H_k − H_k^− ≥ 0.

Let 𝓕_k = σ(w_k,y_{≤k}) ⊂ 𝓕_k^− = σ(w_{k+1},y_{≤k}) ⊂ 𝓕_{k+1}. All H_k, H_k^− are positive Q-a.s. Given 𝓕_k^−, the label y_{k+1} has the law u(s)µ(ds) with u(s) = h_{w_{k+1}}(y_{≤k},s)/H_k^−, and ∫u dµ = 1. Let V_k = Var_µ(u) and U_{k+1} = H_{k+1}/H_k^− = u(y_{k+1}). Then

  E_Q[H_{k+1} − H_k^− | 𝓕_k^−] = H_k^−(∫u²dµ − 1) = H_k^−V_k =: a_k ≥ 0.  (2)

**Identities.** Sorting pairs (w,w') by v = w∧w',

  J = Σ_{k<N}Σ_{v∈Γ_k}[∫h_v² − Σ_{c child of v}∫(h_c^−)²] + Σ_{w∈Γ_N}∫h_w² = |ν|E_Q[Σ_{k<N}d_k + H_N].

Since H_N = H₀ − Σd_k + Σ(H_{k+1}−H_k^−), (2) also gives J = |ν|(|ν| + E_QΣ_{k<N}a_k). Consequently

  |ν|E_Q[Σ_{k<N}(d_k+a_k) + H_N] ≤ 2J, |ν|² ≤ J.  (3)

Similarly, with Δ_k = 1/p_k − 1/p_{k−1} ≥ 0,

  𝓔(ν) = |ν|² + Σ_{k=1}^NΔ_kΣ_{v∈Γ_k}ν(v)².  (4)

**Good stretches.** Let ε = 1/4. For 0 ≤ k ≤ j ≤ N let G_{k,j} be the event that all of H_k, H_k^−, H_{k+1}, …, H_{j−1}^−, H_j lie in [(1−ε)H_k, (1+ε)H_k]. It is determined by (w_j,y_{≤j}). For v∈Γ_k and y with h_v(y) > 0 let q_{k,j}(v,y) = Q(G_{k,j} | w_k = v, y_{≤k} = y). It is nonincreasing in j and q_{k,k} = 1. If h_v(y) = 0 put q_{k,j}(v,y) = 0.

**Lemma 2 (good stretches force survival).** ∫q_{k,j}(v,y)µ^k(dy) ≤ (1+ε)p_j.

*Proof.* Fix v, y with h = h_v(y) > 0. For z ∈ S^{j−k} call c ∈ Γ_j, c ≥ v, good for z if h_c(y,z) > 0 and the path to (c,(y,z)) satisfies the conditions of G_{k,j}. At most one c is good for z. Indeed, let c ≠ c' both be good and separate at u ∈ Γ_i, k ≤ i < j, into children b ≠ b' of u. Let y' be the first i coordinates of (y,z). Then h_b^−(y'), h_{b'}^−(y') ≥ (1−ε)h, so by (1) h_u(y') ≥ 2(1−ε)h > (1+ε)h, contradicting goodness. For a good c, h_c(y,z) ≤ (1+ε)h and (y,z) ∈ D_j by (1). So

  h·q_{k,j}(v,y) = Σ_c∫h_c(y,z)1{c good for z}µ^{j−k}(dz) ≤ (1+ε)h·µ^{j−k}{z : (y,z)∈D_j}.

Divide by h and integrate over y. ∎

**Lemma 3 (leaving a good stretch costs).** With C₁ = 400,

  H_k·(1 − Q(G_{k,j} | 𝓕_k)) ≤ C₁E_Q[Σ_{i=k}^{j−1}(d_i+a_i) | 𝓕_k].

*Proof.* Condition on 𝓕_k and write h = H_k. Follow H_k, H_k^−, H_{k+1}, … until the first exit from [(1−ε)h,(1+ε)h], or until H_j. Let d_i* = d_i if all values up to H_i are good, and 0 otherwise; let a_i* = a_i if all values up to H_i^− are good, and 0 otherwise. The change of the process up to and including the exit is −Σd_i* plus the sum of the label increments H_i^−(U_{i+1}−1) over the i with all values up to H_i^− good. Two elementary inequalities hold for u ≥ 2: u ≤ 2(u−1)² and u(u−1) ≤ 2(u−1)². Since E_µ(u−1)² = V_i, given 𝓕_i^−:

- Q(U_{i+1} > 2) = ∫_{u>2}u dµ ≤ 2V_i = 2a_i/H_i^−;
- E_Q[(U_{i+1}−1)1{U_{i+1}≤2}] = V_i − ∫_{u>2}u(u−1)dµ lies in [−V_i,V_i];
- E_Q[(U_{i+1}−1)²1{U_{i+1}≤2}] = ∫_{u≤2}u(u−1)²dµ ≤ 2V_i.

An exit requires at least one of the following.

1. Σd_i* ≥ εh/3. Probability at most (3/(εh))EΣd_i* = 12EΣd_i*/h.
2. Some U_{i+1} > 2 at a step counted in a*. Probability at most EΣ2a_i*/((1−ε)h) ≤ 3EΣa_i*/h.
3. The compensators of the truncated increments H_i^−(U_{i+1}−1)1{U_{i+1}≤2} have absolute sum ≥ εh/3. This sum is at most Σa_i*, so the probability is at most 12EΣa_i*/h.
4. The martingale of truncated, compensated increments reaches εh/3 in absolute value. By Kolmogorov's inequality and the variance bound (H_i^−)²·2V_i = 2H_i^−a_i ≤ 2(1+ε)h·a_i, the probability is at most 9·2(1+ε)h·EΣa_i*/(ε²h²) = 360EΣa_i*/h.

(If none occurs, every value differs from h by less than εh.) The sum of the constants is below 400. ∎

**Proof of Theorem B.** For k ≤ N and m ≥ 0 let j(k,m) = min{j ∈ [k,N] : p_j ≤ 2^{−m}p_k}, and j(k,m) = ∞ if there is no such j. So j(k,0) = k. For v∈Γ_k and y with h_v(y) > 0 let

  n(v,y) = max{m ≥ 0 : j(k,m) < ∞, q_{k,j(k,m)}(v,y) ≥ ½},

which is finite because p_N > 0. By Lemma 2, for m ≥ 0, µ^k{y : h_v(y)>0, n(v,y) ≥ m} ≤ 2(1+ε)p_{j(k,m)} ≤ (5/2)2^{−m}p_k. (Here q_{k,j(k,n)} ≥ ½ for n = n(v,y) ≥ m implies q_{k,j(k,m)} ≥ ½ by monotonicity.) Therefore

  ∫_{h_v>0}2^{n(v,y)/2}µ^k(dy) ≤ (5/2)p_kΣ_{m≥0}2^{−m/2} ≤ 9p_k,

and by Cauchy–Schwarz ν(v)² ≤ 9p_k∫h_v²2^{−n(v,·)/2}dµ^k. Let δ_k = p_kΔ_k = 1 − p_k/p_{k−1} and n_k = n(w_k,y_{≤k}). As Σ_{v∈Γ_k}∫h_v²g(v,·)dµ^k = |ν|E_Q[H_kg(w_k,y_{≤k})], (4) gives

  𝓔(ν) ≤ |ν|² + 9|ν|·E_QΣ_{k=1}^Nδ_k2^{−n_k/2}H_k.  (5)

*Bounding H_k.* Let j* = min(j(k,n_k+1), N), which is 𝓕_k-measurable. We claim

  H_k ≤ 800·E_Q[Σ_{i=k}^{j*−1}(d_i+a_i) + H_N·1{p_N > 2^{−n_k−1}p_k} | 𝓕_k].  (6)

If j(k,n_k+1) < ∞, then q_{k,j*} < ½ by the choice of n_k, and Lemma 3 gives H_k ≤ 2C₁E_Q[Σ|𝓕_k]. If j(k,n_k+1) = ∞, then j* = N and p_N > 2^{−n_k−1}p_k. Either q_{k,N} < ½, and we conclude as before; or q_{k,N} ≥ ½, and since H_N ≥ (1−ε)H_k on G_{k,N}, H_k ≤ (8/3)E_Q[H_N|𝓕_k].

*Summation.* Insert (6) in (5) and exchange the sums. For a fixed path and fixed i, the term d_i+a_i appears for those k ≤ i with i < j(k,n_k+1), so p_i > 2^{−n_k−1}p_k, i.e. 2^{−n_k/2} < (2p_i/p_k)^{1/2}. The term H_N appears under the same condition with i = N. Now

  δ_kp_k^{−1/2} = (p_{k−1}−p_k)/(p_{k−1}p_k^{1/2}) ≤ 2(p_k^{−1/2} − p_{k−1}^{−1/2}),

because the right side equals 2(p_{k−1}−p_k)/((p_kp_{k−1})^{1/2}(p_k^{1/2}+p_{k−1}^{1/2})) and p_k ≤ p_{k−1}. Hence the total coefficient of each such term is at most Σ_{k=1}^iδ_k(2p_i/p_k)^{1/2} ≤ 2√2·p_i^{1/2}·p_i^{−1/2} = 2√2. With (3),

  |ν|E_QΣ_kδ_k2^{−n_k/2}H_k ≤ 800·2√2·|ν|E_Q[Σ_{i<N}(d_i+a_i)+H_N] ≤ 800·4√2·J.

By (5), 𝓔(ν) ≤ J + 9·800·4√2·J < 41000J. ∎

## 3. Proof of Theorem 1

Let P(Γ;B) > 0; then all p_N > 0. Let ν_N be the measure of Lemma 1. By Lemma 1 and Theorem B, 𝓔(ν_N) ≤ 2C₀P(A_N). Extend every w∈Γ_N to a ray, so that ν_N gives a measure ν̂_N on ∂Γ with mass P(A_N) and ν̂_N(T_v) = ν_N(v) for |v| ≤ N, where T_v is the set of rays through v. For K ≤ N, by (4) applied up to level K,

  ∬f(|ξ∧η|∧K)dν̂_Ndν̂_N ≤ 𝓔(ν_N) ≤ 2C₀P(A_N).

∂Γ is compact (Γ is locally finite), and the kernel f(|ξ∧η|∧K) is continuous. The masses P(A_N) decrease to a limit P_∞ ≥ P(Γ;B) > 0. Along a subsequence ν̂_N → ν̂ weakly with ν̂(∂Γ) = P_∞, and letting N→∞ and then K→∞ gives 𝓔_f(ν̂) ≤ 2C₀P_∞. The probability ν̂/P_∞ has energy at most 2C₀/P_∞. So cap_f(∂Γ) ≥ P_∞/(2C₀) ≥ P(Γ;B)/82000. ∎

The set B need not be closed. (For closed B, P_∞ = P(Γ;B) by compactness.)

## 4. Proof of Theorem 2

Let σ be the law of the witness x, σ(∂Γ) = P(Γ;B) > 0. For a nonempty clopen D ⊂ ∂Γ let Γ_D be the subtree of vertices on rays in D, so ∂Γ_D = D. If x ∈ D, then A(Γ_D;B) occurs. The numbers p_n do not depend on the tree, so Theorem 1 for Γ_D gives

  σ(D) ≤ P(Γ_D;B) ≤ C·cap_f(D), C = 82000.  (7)

Put r₀ = 1, r_k = Δ_k for k ≥ 1, and fix N. For |v| ≤ N let U(v) = Σ_{u≤v}r_{|u|}σ(T_u), and let U_N(ξ) = U(ξ_N) for a ray ξ. The edge into v has resistance r_{|v|}; the root has an extra edge of resistance 1 from a point where U = 0. For a function φ on vertices, extended by 0 to the extra point, put 𝓓(φ) = Σ_{|v|≤N}(φ(v)−φ(v^−))²/r_{|v|}, where v^− is the parent, with the convention 0/0 = 0. U is constant across edges of zero resistance, and so are all functions of U. Then

  I_N := 𝓓(U) = Σ_{|v|≤N}r_{|v|}σ(T_v)² = ∫U_Ndσ.

For j∈ℤ let D_j = {U_N ≥ 2^j}, a clopen set, and g_j = min((U−2^{j−1})^+, 2^{j−1}). Then φ_j = g_j/2^{j−1} equals 1 at the level-N vertices of the rays in D_j. For a probability τ on D_j,

  1 = ∫φ_j(ξ_N)τ(dξ) = Σ_{|v|≤N}τ(T_v)(φ_j(v)−φ_j(v^−)) ≤ (Σ_{|v|≤N}r_{|v|}τ(T_v)²)^{1/2}𝓓(φ_j)^{1/2} ≤ (𝓔_f(τ)𝓓(φ_j))^{1/2}.

So cap_f(D_j) ≤ 𝓓(φ_j) = 4^{1−j}𝓓(g_j). Along each edge U is nondecreasing, the increments of the g_j are nonnegative and their sum over j is the increment of U (as U ≥ σ(∂Γ) > 0 on all vertices, and the intervals [2^{j−1},2^j] fill (0,∞)). So Σ_j𝓓(g_j) ≤ 𝓓(U) = I_N. With (7),

  ∫U_N²dσ ≤ Σ_j4^{j+1}σ(D_j) ≤ CΣ_j4^{j+1}4^{1−j}𝓓(g_j) ≤ 16C·I_N.

By Cauchy–Schwarz I_N² ≤ σ(∂Γ)∫U_N²dσ ≤ 16C·σ(∂Γ)I_N. I_N is finite, so I_N ≤ 16C·P(Γ;B). Let N→∞; I_N increases to 𝓔_f(σ). ∎

## 5. Checks and points to attack

- `check.py` (exact rationals, about 3 seconds). It enumerates the first-witness law on 150 small random instances and confirms P² ≤ J ≤ 2P. The largest value of 𝓔/J seen is 1.0329 there, and 1.0000 for 4000 random measures. So 𝓔 ≤ J is false in general, and Theorem B needs a constant above 1. The instances are too small to test boundedness of the constant; that rests on the proof.
- Steps to check first: (a) Lemma 2, uniqueness of the good vertex, the only place where disjoint branches of Γ interact; (b) Lemma 3, that all costs up to and including the exit step are counted; (c) the exchange of sums after (6), where the weight 2^{−n_k/2} must be both integrable against p_k and summable in k; (d) Lemma 1, that no property of B is used.
- Sanity: in the Bernoulli case Lyons's theorem gives constant 2. For B = S^ℕ all p_n = 1 and both sides are 1.

## 6. Literature search (25 December 2026)

Searched: OpenAlex (title and text queries, and the titles of 25 works listed as citing the source), two general web searches including Zenodo and hexagonmath.org, and the text of Lyons–Peres, *Probability on Trees and Networks* (online version). Crossref returned nothing relevant to one query and no usable answer to the others; zbMATH returned no results. No resolution of either conjecture was found. Known special case, stated in the source: Bernoulli B (Lyons 1992, constant 2). The repository draft named next also cites a comparison of Pemantle and Peres for ordered targets, which I did not check. An earlier draft in this repository, `probability/pemantle-tree-target-capacity-local-regeneration.md`, treats targets with a local regeneration property and states that arbitrary targets are not covered. The argument of §4 follows its second section and is reproved here. The first-witness computation in §1 follows the pattern of Lyons, Benjamini–Pemantle–Peres and Fitzsimmons–Salisbury. An empty search is weak evidence of novelty.

## Remarks added after the first review

An independent AI referee rederived every line and **found no error** ([report](../pemantle-review/REPORT.md)):
Lemmas 1–3, Theorem B (𝓔 ≤ 41000·J), claim (1) (P ≤ 82000·cap_f) and claim (2) are marked correct. A second
referee, looking for a counterexample to the statement itself, was still running when this was written. Given the
age of the problem, a human expert must read this, starting with Lemma 2 and displays (5)–(6). The corrections
below have not been carried out in the text above.

1. **The literature section (§6) is incomplete and must be corrected.** The statement is also Conjecture 1 of
   Pemantle–Peres, "Critical random walk in random environment on trees" (arXiv:math/0404042, §4). That paper
   already proves it for spherically symmetric trees with every B (constant 2), and for a totally positive class
   of B on every tree. Khoshnevisan (arXiv:0705.0140) confirms it for a large family of targets. Claim (1) with
   Lyons's theorem also answers, negatively, a Question posed in Pemantle–Peres; add this corollary.
2. **The three suspected steps hold.** Lemma 2: the values just after the branch choice are part of the "good"
   event, so two good descendants would force density ≥ 1.5h where at most 1.25h is allowed. Lemma 3: the exit
   step is counted on both kinds of move, the truncation inequalities at U = 2 hold, and the constants sum to
   under 400. The exchange after (6): all terms are nonnegative and the exponent ½ is both integrable and
   summable; the total is 40730 < 41000.
3. **Source.** The quotations are accurate, with the right gauge, direction and indexing. The source assumes B
   closed; the proof covers Borel B. Claim (1) needs no measurable selection.
4. **Numerics by the referee** (floating point; the verdict does not rest on them). P/cap_f over nine targets up
   to depth 14 and hill climbing on asymmetric trees: maximum 1.77, nothing above 2; for several targets the ratio
   still rises slowly with depth, as it does for percolation where 2 is proven. 𝓔/J: adversarial search reached
   2.09, traced to a Hardy-type family whose ratio tends to 4 (3.86 at 1500 scales), so the constant in Theorem B
   must be at least 4; replace the remark in §5 by this family. Every displayed inequality of §2 held on 1376
   random instances; the strong-type step held on 400 small trees (ratio at most 1.16 against the claimed 16).
5. **Not reached:** Salisbury's paper (so his original problem and its relation to Conjecture 2 are not stated),
   Evans 1992, Crossref; hexagonmath.org was not searched directly. No resolution or counterexample was found in
   OpenAlex, zbMATH, arXiv, Zenodo or the web, which is weak evidence of novelty.

## Remarks added after the second review

A second independent AI referee was asked to refute the statement itself and then the proof. It found **no
counterexample and no error** ([report](../pemantle-review2/REPORT.md)): Theorem B, Conjecture 1 (as
P ≤ 82000·cap_f) and Conjecture 2 (as 𝓔_f(ν) ≤ 16·82000·P) are correct as written, with no repair needed.
**Blindness:** it finished its search for a counterexample before opening this file, but the summary of the first
review above was already here when it read the proof; it fixed its own verdict before opening the first referee's
folder. The two agree on every item. Not human peer review; no formal verification. A human expert should still
read Lemma 2 and (5)–(6). The edits below have not been carried out in the text above.

1. **Is the statement true? (evidence only).** For finite instances the bound is equivalent, up to a factor 2, to
   a deterministic inequality: min energy on Γ ≤ C·min joint energy on Γ × B. On the suggested adversarial
   families plus 1500 random pairs (exact rationals) the largest P/cap_f is 1.427, for a repetition target.
   Searches over trees and targets (floating point, depth up to 8): the largest non-Bernoulli ratio is 1.756,
   against 1.7615 for Bernoulli targets at the same depth, where 2 is a theorem (Lyons). Every lock-and-key start
   climbed back to about the Bernoulli value; no growth beyond 2 was seen. The searches find local maxima at small
   depth.
2. **The proof.** Every line was rederived: Lemmas 1–3, displays (2)–(6), the exchange of sums (total
   40730 < 41000), compactness for non-closed B, the strong-type step. Numerically, on lock-and-key, repetition,
   address and 800 random cases, the worst values were: Lemma 2 lhs/rhs 0.97 (allowed 1); Lemma 3 constant 15
   (allowed 400); the constant in (6) 18.8 (allowed 800); (5) lhs/rhs 0.33 (allowed 1).
3. **The constant in Theorem B must be at least about 4.** An explicit lock-and-key spine gives 𝓔/J = 3.00 at 100
   levels (exact, in the limit of infinitely many side branches) and 3.95 at 10⁵ levels. Replace the remark with
   1.03, which only reflects tiny instances, by this family. Optional: a shorter weak-type argument gives 4C
   instead of 16C in Theorem 2. Add a sentence on the measurability of A(Γ;B).
4. **Literature (as the first referee found).** Cite Pemantle–Peres (arXiv:math/0404042, §4: the same Conjecture 1,
   proved there for spherically symmetric trees and one class of B) and Khoshnevisan (arXiv:0705.0140). Add the
   corollary: P(S(B)) = 0 < P(B) cannot happen, where S(B) is the Bernoulli target with the same level
   probabilities; this answers a question in Pemantle–Peres negatively. No proof or disproof was found. Weak or not
   reached: Crossref; three arXiv queries returned nothing; Salisbury 1994 and Evans 1992 were not opened.
5. **Not checked:** Salisbury's original problem; the cited theorems of Lyons and the second-moment bound.
