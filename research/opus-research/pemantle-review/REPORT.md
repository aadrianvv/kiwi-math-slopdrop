# Referee report on `pemantle-tree-capacity/PROOF.md`

*AI-generated review. It is not a substitute for peer review by a human expert.*

## Verdict

I rederived every line and looked for an error. I found none.

| Item | Verdict |
|---|---|
| Lemma 1 (first witness, J ≤ 2P) | correct |
| Lemma 2 (good stretches force survival) | correct |
| Lemma 3 (exit cost, C₁ = 400) | correct |
| Theorem B (𝓔 ≤ 41000 J) | correct |
| Claim (1), P ≤ 82000 cap_f | correct |
| Claim (2), 𝓔_f(ν) ≤ 16C·P | correct |
| Fidelity to the source | statements are the conjectures as posed, and slightly more general (B need not be closed) |
| Literature section | **incomplete**, needs the additions in point 4 |

No mathematical repair is needed. The requested changes concern the prior-work paragraph and some presentation (last section).

## 1. Lemma 2 (at most one good descendant)

Fix v ∈ Γ_k, y with h = h_v(y) > 0, and z. If two good vertices c ≠ c′ at level j separate at u ∈ Γ_i, then k ≤ i < j. So both h_b^−(y′) and h_{b′}^−(y′) are values of the process H^−_i, with i ≤ j−1, and lie in the list that defines G_{k,j}. Each is ≥ (1−ε)h = 0.75h. By (1), h_u(y′) ≥ 1.5h. But h_u(y′) = H_i must be ≤ 1.25h (or = h if i = k). This is a contradiction. The step uses that y′ is the *same* label prefix for both branches, which holds because z is fixed. The definition of G includes H_i^− (after the branch choice, before the label), and that is exactly what the argument needs.

The conditional probability is q = h⁻¹Σ_c∫h_c(y,z)1{good}dz, because ν has density h_c on {w_j = c}. For the unique good c, h_c ≤ (1+ε)h and (y,z) ∈ D_j. Integration over y gives (1+ε)p_j. The inequality is attained numerically (observed LHS/RHS = 1.0), so it has no slack and also no violation.

**Where "target" enters.** The conjecture is false for general percolations (Pemantle–Peres: W = one uniform random ray). The proof uses the target structure in Lemma 1 (fresh i.i.d. labels off the explored part) and here (survival depends on the label sequence, not on the vertex).

## 2. Lemma 3 (exit cost)

- *Bookkeeping.* d_i* is counted when H_i is still good, so the drop H_i → H_i^− that causes an exit is counted. a_i* is counted when H_i^− is still good, so the label step that causes an exit is counted. The indicators are 𝓕_i- and 𝓕_i^−-measurable. Up to and including the exit, the change is −Σd_i* + Σ*H_i^−(U_{i+1}−1). Correct.
- *Truncation at 2.* The law of U_{i+1} under Q is size-biased, u·µ(ds). For u ≥ 2, u ≤ 2(u−1)² and u(u−1) ≤ 2(u−1)² hold, with equality at u = 2. Hence Q(U>2) ≤ 2V. The truncated mean is V − ∫_{u>2}u(u−1)dµ ∈ [−V,V]. The truncated second moment ∫_{u≤2}u(u−1)²dµ is ≤ 2V. Correct.
- *Union bound.* The four events have constants 12, 8/3, 12 and 360. If none occurs, each value differs from h by strictly less than 3·εh/3. The variance bound (H_i^−)²·2V_i = 2H_i^−a_i ≤ 2(1+ε)h a_i uses that H_i^− is good, which the indicator guarantees. The total is below 400. h is bounded, so all moments are finite.

The largest constant I observed was 19.

## 3. Theorem B, including the exchange of sums after (6)

**Exact statement.** An *admissible measure* is a finite measure ν(w,dy) = h_w(y)µ^N(dy) on Γ_N × S^N with h_w bounded, ≥ 0, and zero off D_N = π_N(B). With h_{w|k} the density of the first k labels, J(ν) = Σ_{w,w′}∫h_{w|k}h_{w′|k}dµ^k with k = |w∧w′|. 𝓔(ν) = Σ_{w,w′}ν(w)ν(w′)/p_{|w∧w′|} is the f-energy of the projection to Γ_N. The claim is 𝓔 ≤ 41000 J.

- *Identities (3) and (4).* The two forms of J follow by sorting pairs by the meeting vertex and by telescoping H_k. Both hold to 10⁻¹⁵ numerically.
- *The function n(v,y).* The set of admissible m is an initial segment, because j(k,m) is nondecreasing in m and q is nonincreasing in j. Markov's inequality with Lemma 2 gives µ^k{n ≥ m} ≤ (5/2)2^{−m}p_k. If j(k,m) = ∞ the set is empty. Then ∫2^{n/2} ≤ (5/2)(2+√2)p_k ≈ 8.54p_k ≤ 9p_k.
- *Inequality (5).* Cauchy–Schwarz with weights 2^{±n/4} is correct, and p_kΔ_k = 1 − p_k/p_{k−1}.
- *Inequality (6).* If j(k,n_k+1) < ∞, maximality of n_k gives q < ½ there, and j* > k since q_{k,k} = 1. If it is ∞, both subcases (q_{k,N} < ½ and ≥ ½) are treated; k = N falls in the second. j* is 𝓕_k-measurable, so Lemma 3 applies with j = j*.
- *Exchange.* For fixed i, the levels k ≤ i that contribute satisfy 2^{−n_k} < 2p_i/p_k. All terms are nonnegative, so Tonelli applies. δ_kp_k^{−1/2} ≤ 2(p_k^{−1/2} − p_{k−1}^{−1/2}) is right (the ratio of the two sides is 2√p_{k−1}/(√p_k+√p_{k−1}) ≥ 1). The sum telescopes and gives the coefficient 2√2. So the exponent ½ is integrable (Σ2^{−m/2}) and summable (Σδ_k p_k^{−1/2} ≲ p_i^{−1/2}). Any exponent strictly between 0 and 1 would work.
- *Constant.* 9·800·4√2 + 1 = 40730.4 < 41000.

**Why it is plausible.** Positivity of h is essential. For signed densities the inequality fails: let a type of small probability always survive while the other type dies, and put masses +1 and −1 on two leaves, only on the surviving type. Then J = 0 and 𝓔 > 0. The proof uses positivity in Lemma 2 and in the change of measure Q, so it does not prove a false signed statement.

**Best constant.** C₀ ≥ 4. On one spine, let type m have probability π_m, survive to level m, and leave the spine there in infinitely many branches. With weights c_m this gives 𝓔/J = Σ_kΔ_k(Σ_{m≥k}π_mc_m)²/Σ_mπ_mc_m². This is a weighted discrete Hardy quotient, whose supremum tends to 4 for slowly decaying tails. So 𝓔/J is not close to 1 in general, as the small instances of `check.py` might suggest, but this family stays bounded.

## 4. The source and prior work

arXiv:math/0404100, §5, quoted:

> *The most important open problem about tree-indexed processes is to get a converse to the Basic Theorem that would make the quasi-Bernoulli case as sharp as the Bernoulli case.*
>
> **conjecture 1** Given a tree-indexed process Ω, S, B, µ, let f(n) = µⁿ(π_n(B))⁻¹ be the probability that a sequence of n IID picks from µ is extendable to some sequence in B. Then P(Γ;B) > 0 implies cap_f(Γ) > 0.
>
> **conjecture 2** Given a tree-indexed process, let x(ω) be any random element of ∂Γ which is a witness to A(Γ;B) when A occurs and is undefined otherwise. Let ν be the law of x, which is a subprobability measure of total mass P(Γ;B). If P(Γ;B) > 0, then 𝓔^f(ν) < ∞, with f as in the previous conjecture.

Definitions in the source (§2.1, §2.3):
- Γ is locally finite, and vertices without descendants at the full height are discarded. |x| counts edges from the root.
- The labels tested are X(v₁),X(v₂),…, so the root label is not used. Two rays share exactly |x∧y| labels, so there is no index shift between f and the kernel.
- B ⊆ S^ℕ is "any measurable closed set", with S discrete.
- 𝓔^f(µ) = ∬f(|x∧y|)dµdµ, and cap_f is the reciprocal of the infimum over probability measures.
- Quasi-Bernoulli: f(k) = C·P(v∈W)⁻¹ may be taken in P(v,w∈W) ≤ f(k)P(v∈W)P(w∈W).

Both conjectures are qualitative. The text proves quantitative versions with the same gauge, in the right direction, for Borel B. The source's f is assumed to tend to infinity; if p_n does not tend to 0 the claim is trivial, and the proof covers it.

**Omissions in the author's §6.** It names only Bernoulli B as a known special case. In fact:
- The same statement is **Conjecture 1 of Pemantle–Peres**, *Critical random walk in random environment on trees* (Ann. Probab. 1995, arXiv:math/0404042, §4): "For any target percolation on an infinite tree with P(ρ↔∂Γ) > 0, the tree Γ must have positive capacity in gauge p(n)" ("We believe but cannot prove the following").
- That paper proves it for **spherically symmetric Γ and every B**, with constant 2 (Theorem 4.3, Corollary 4.4), and for B satisfying a total positivity condition and arbitrary Γ (Theorem 4.6).
- It gives a height-3 tree on which the comparison P(B) ≤ P(S(B)) fails, S(B) being the product target with the same p(n). So the conjecture cannot be proved by that comparison. The proof under review does not use it.
- It asks (**Question**, end of that remark) whether P(S(B);ρ↔∂Γ) = 0 < P(B;ρ↔∂Γ) can occur. Claim (1) answers **no**: P(B) > 0 gives cap_p > 0, and Lyons's theorem gives P(S(B)) ≥ cap_p > 0. The author should state this corollary.
- Khoshnevisan, *Dynamical percolation on general trees* (arXiv:0705.0140), confirms the conjecture "for a large family of concrete target percolations".
- Evans (1992) treats homogeneous Γ, with a capacity condition on B.

The quotations of the source in PROOF.md are accurate.

## 5. Known examples and exact small computations

- *Bernoulli B.* Reduces to Lyons, P ≤ 2cap_f. The computed ratios are below 2.
- *Unions, sparse constraints, rare initial segments.* No conflict. p_n for a union is at least each p_n^{(i)}, so cap_f ≥ cap_{f_i}.
- *Spherically symmetric trees cannot stress the claim.* J is a positive definite form, so averaging over automorphisms lowers J, and for symmetric ν Cauchy–Schwarz at each level gives 𝓔 ≤ J. Hence P ≤ 2cap_f, in agreement with Pemantle–Peres. A large ratio has to come from asymmetric trees.

`ratio_P_cap.py` computes P and cap_f by recursion over all prefixes (floating point), for seven trees (two level-tuned virtual symmetric trees, binary, and four asymmetric or symmetric multi-type trees) and P(label 1) ∈ {0.5, 0.8}. Largest P/cap_f:

| target | N=4 | N=8 | N=12 | N=14 |
|---|---|---|---|---|
| percolation | 1.399 | 1.525 | 1.601 | 1.622 |
| walk in window \[−2,2\] | 1.085 | 1.138 | 1.180 | 1.196 |
| nonnegative walk | 1.193 | 1.204 | 1.214 | 1.218 |
| x_{2n} = x_n | 1.274 | 1.412 | 1.494 | 1.522 |
| second half = first half | 1.261 | 1.350 | 1.438 | 1.472 |
| repeated copying at several scales | 1.172 | 1.390 | 1.390 | 1.577 |
| prefix-dependent later cost | 1.120 | 1.128 | 1.130 | 1.130 |
| sparse levels | 1.256 | 1.311 | 1.311 | 1.350 |
| union of three | 1.261 | 1.350 | 1.438 | 1.472 |

The slow growth is the same as for percolation, where the limit is known to be at most 2. Hill climbing over asymmetric trees and mixtures of M percolation types (`theoremB_search.py`, part 3) gave P/cap_f ≤ 1.77 (M=1, N=12), and 1.75 for M=4, N=12. **No instance exceeded 2.** These depths are small, so this is weak evidence.

## 6. Stress test of Theorem B

`theoremB_search.py` maximises 𝓔/J over nonnegative h.

- Arbitrary B ⊂ {0,1}^N, N ≤ 7, 5189 random asymmetric trees with optimised h: max 1.0900.
- Mixtures of M types on asymmetric trees with hill climbing over tree, profiles and h:

| M, N, leaves | 2,4,4 | 2,8,8 | 4,8,8 | 4,14,12 | 8,14,14 |
|---|---|---|---|---|---|
| max 𝓔/J | 1.418 | 1.445 | 1.825 | 1.839 | 2.094 |

The maximum grows with the number of scales. I therefore checked whether it diverges in the extremal family I could identify, the Hardy family of point 3: 1.870 (M=5), 2.635 (20), 3.255 (60), 3.360 (100), 3.715 (400), 3.859 (1500). This tends to 4, the Hardy constant. I found nothing above 4 and have no proof that 4 is the supremum.

`lemma_check.py` evaluates each displayed inequality of §2 on 1376 random instances. The table gives max LHS/RHS:

| (3) relative error | Lemma 2 | Lemma 3, constant seen | ∫2^{n/2} ≤ 9p_k | (5) | (6) | Theorem B |
|---|---|---|---|---|---|---|
| 1e-15 | 1.0 | 18.98 (≤ 400) | 0.136 | 1.0 | 0.0095 | 2.4e-5 |

3729 atoms had n(v,y) > 0, so the nontrivial case is exercised. The author's `check.py` reruns and gives the stated output (1.0329 and 1.0000).

## 7. Compactness, measurability, and the strong-type argument

- *Claim (1) needs no measurable selection.* The first witness is taken at a finite level N, among finitely many vertices. Only A(Γ;B) ⊂ A_N is used, so B need not be closed. D_N is analytic for Borel B, hence universally measurable. Replacing it by a Borel subset of full measure changes A_N by a null set and keeps (1).
- *Limit.* f(|ξ∧η|∧K) is locally constant, ∂Γ is compact, the masses converge to P_∞ ≥ P(Γ;B), and monotone convergence in K gives 𝓔_f(ν̂) ≤ 2C₀P_∞. For non-closed B, ν̂ need not be carried by witnesses, and this is not claimed.
- *Claim (2)* takes x as given, as the conjecture does. (Existence of a measurable witness follows from the Jankov–von Neumann theorem.) If x ∈ D then A(Γ_D;B) occurs, so σ(D) ≤ C·cap_f(D) for clopen D. The f of Γ_D is the same f.
- *Strong-type step.* I checked: 𝓓(U) = ∫U_Ndσ; cap_f(D_j) ≤ 𝓓(φ_j) by Cauchy–Schwarz; Σ_j𝓓(g_j) ≤ 𝓓(U), as nonnegative increments that add up to the increment of U have a smaller sum of squares; U_N² ≤ 4^{j+1} on {2^j ≤ U_N < 2^{j+1}}; I_N is finite, so division is allowed. Zero-resistance edges are harmless, since U is constant across them. The constant 16C is right. On 400 random small trees, with C the exact maximum of σ(D)/cap_f(D), the ratio 𝓔_f(σ)/(Cσ(∂Γ)) was at most 1.158.

## 8. Consequences

- For quasi-Bernoulli B, P(Γ;B) > 0 ⟺ cap_f > 0. The survey states this as the consequence of Conjecture 1. It was known for Bernoulli B, for spherically symmetric Γ, and for the classes in point 4.
- Homogeneous Γ (Evans): if B carries θ with finite energy for his kernel, Cauchy–Schwarz at each level gives finite f-energy of the uniform measure. Consistent.
- Random walk staying nonnegative: f(n) ≍ √n, in agreement with Pemantle–Peres.
- Pemantle 1997 ("Sharpness of second moment criteria…") concerns failure of *sufficiency* for infinite offspring variance. No conflict.
- In general cap_f > 0 does not imply P > 0 (for example B countable and dense, all p_n = 1, P = 0). This is not claimed.
- I found no known false statement that follows.

## Literature search (25 December 2026)

- **Read (relevant parts):** the survey; Pemantle–Peres math/0404042 §4; Khoshnevisan 0705.0140 (introduction); Lyons–Peres online version of 8 November 2016 (index and text search: target percolation appears only in the comment on Exercise 5.68, and the conjecture is not discussed); abstract and text search of math/0404053 and math/0404054.
- **Searched:** the OpenAlex list of works citing the survey (25 titles) and three other OpenAlex queries; zbMATH Open (three queries); arXiv listing for "tree-indexed" in math.PR; Zenodo (one query); four web searches, one meant for hexagonmath.org and Zenodo, although the search tool dropped the site restriction. **No resolution or counterexample was found.** Two 2026 preprints looked close by title (2602.11859, 2611.29862). Text searches of both for the relevant terms found no overlap.
- **Not reached:** Crossref (no usable reply); Salisbury, "Energy, and intersections of Markov chains" (Springer returned 503); Evans 1992 (not opened). I therefore cannot state Salisbury's original problem or say how it relates to Conjecture 2. The survey says only that he "asks for a similar inequality for homogeneous trees" and that Conjecture 2 "is similar". hexagonmath.org was not searched directly.

An empty search is weak evidence of novelty.

## Requested changes

1. Correct §6 of PROOF.md using point 4: cite Conjecture 1, Corollary 4.4 and Theorem 4.6 of Pemantle–Peres and Khoshnevisan, and add the corollary that answers their Question.
2. Replace the remark on 𝓔/J in §5 by the Hardy family: the constant must be at least 4.
3. Optional: say in Lemma 2 that y′ is the common label prefix; say why n(v,y) ≥ m is monotone at the point where it is defined; note in §3 that no measurable selection is used.

## What I did not check

- No formal verification, and no human expert has read this. Given the age of the problem, I recommend that one does (Lemma 2 and (5)–(6) first).
- All numerics are floating point and exploratory. No part of the verdict rests on them.
- Lyons's theorem and the Basic Second Moment Theorem were taken from the sources.

## Scripts

Python with numpy, single process, run under a 1 GB address-space limit:
- `ratio_P_cap.py` (3 s): table of point 5.
- `theoremB_search.py [seed]` (6 min; time-limited search, so results vary with machine speed): points 5 and 6.
- `lemma_check.py` (10 s): points 3, 6 and 7.
