# Reduced bodies whose plane projections all have diameter larger than √2 times the thickness

*AI-generated research draft. It has not been peer reviewed.*

## Source question and verdict

**Source.** M. Lassak, *On the smallest disk containing a planar reduced convex body*, Arch. Math. 80 (2003), 553–560, [doi:10.1007/s00013-003-4618-z](https://doi.org/10.1007/s00013-003-4618-z), p. 559. Lassak proves that a planar reduced body R lies in a disk of radius (√2/2)Δ(R), so its diameter is at most √2·Δ(R), and that for d ≥ 3 the ratio diameter/thickness of reduced bodies is unbounded. As reported in the earlier repository note `research/major-open-problems-2026-12-16/geometry/lassak-reduced-body-planar-projection-golden-ratio.md`, he then suggests:

> (S_d) every reduced body R ⊂ E^d has an orthogonal projection onto some two-dimensional plane whose diameter is at most √2·Δ(R).

**Caveat on the wording.** I could read only the publisher's preview (pp. 553–554), not p. 559. (S_d) is therefore the statement as reported in the repository, not a quotation. The theorem below also refutes the variants "some projection lies in a disk of radius (√2/2)Δ(R)" and "every projection has diameter at most √2Δ(R)", because it bounds the diameter of *every* projection from below.

**Verdict: DISPROVED for every d ≥ 3** (as reported above).

> **Theorem.** For every d ≥ 3 there is a reduced convex body K ⊂ R^d of thickness 1 such that every orthogonal projection of K onto a two-dimensional plane has diameter greater than √2. For d = 3 there is one for which all these diameters are greater than 1.45.

**Not claimed.** The best constant is not determined. No explicit description of K is given: K is obtained as a minimal body inside an explicit body. For d ≥ 4 no explicit lower bound above √2 is proved.

**Notation.** w_C(u) = h_C(u) + h_C(−u) is the width of C in the unit direction u, Δ(C) = min_u w_C(u) is the thickness, and B is the closed unit ball centred at 0. A body C is *reduced* if Δ(C′) < Δ(C) for every convex body C′ ⊊ C.

**Idea.** A point p is forced into every thickness-1 subbody of K₀ if some width-1 supporting strip of K₀ touches K₀ on one side only at p. It is enough to force finitely many points whose convex hull already has only large projections. One then takes any reduced body inside K₀.

---

## 1. Locking lemma

**Lemma 1.** Let a_1,…,a_k ∈ R^d be unit vectors spanning R^d, and p_1,…,p_k ∈ R^d points such that

(L) p_j·a_j = 1/2 for all j, and |p_j·a_i| < 1/2, |(p_j − a_j)·a_i| < 1/2 for all i ≠ j.

Then there is a reduced convex body K with Δ(K) = 1 and p_1,…,p_k ∈ K.

*Proof.* Let S = {x : |x·a_i| ≤ 1/2 for all i}. S is compact because the a_i span, and S ⊃ ½B. Put q_j = p_j − a_j, so q_j·a_j = −1/2 and p_j, q_j ∈ S. By (L) there is ρ ∈ (0, 1/4) with |p_j·a_i| ≤ ½ − 2ρ and |q_j·a_i| ≤ ½ − 2ρ whenever i ≠ j. For 0 < θ < ρ define

T_θ = {x ∈ S : x·a_i ≤ ½ − θ for all i}, K_θ = conv(T_θ ∪ {p_1,…,p_k}) ⊂ S.

(a) *On K_θ the functional x ↦ x·a_j has maximum ½, attained only at p_j.* It is at most ½ − θ on T_θ and at most ½ − 2ρ at p_i for i ≠ j. So a convex combination of points of T_θ ∪ {p_i} has value ½ only if all the weight is on p_j.

(b) *Δ(K_θ) = 1 for all small θ.* We have w_{K_θ}(a_1) ≤ w_S(a_1) ≤ 1, so we need all widths to be at least 1.

Directions near ±a_j. The disk D_j = {q_j + z : z ⊥ a_j, |z| ≤ ρ} is contained in T_θ, since its points have x·a_j = −½ and |x·a_i| ≤ ½ − 2ρ + ρ < ½ − θ for i ≠ j. Let u = cos φ·a_j + sin φ·e with e ⊥ a_j a unit vector and 0 ≤ φ ≤ π/2. Using p_j and q_j − ρe,

w_{K_θ}(u) ≥ (p_j − q_j + ρe)·u = (a_j + ρe)·u = cos φ + ρ sin φ,

which is at least 1 as soon as tan(φ/2) ≤ ρ. Put φ₀ = 2 arctan ρ. Then w_{K_θ}(u) ≥ 1 for every unit u within angle φ₀ of one of the vectors ±a_j, and φ₀ does not depend on θ.

Other directions. Let U be the compact set of unit vectors at angle at least φ₀ from all ±a_j. For u ∈ U we have |u·a_i| < 1 for all i, so u/2 is an interior point of S and h_S(u) > ½. By compactness h_S ≥ ½ + ζ on U for some ζ > 0. Moreover (1 − 2θ)S ⊂ T_θ, because x ∈ S gives (1 − 2θ)x·a_i ≤ ½ − θ. Hence w_{K_θ}(u) ≥ 2(1 − 2θ)(½ + ζ) ≥ 1 on U if θ is small.

Fix such a θ.

(c) *Reduction.* Consider the family of convex bodies C ⊂ K_θ with Δ(C) ≥ 1, ordered by inclusion. The intersection of a chain in this family is in the family, because by compactness the support functions of the members of the chain converge to that of the intersection. By Zorn's lemma there is a minimal member K. Then 1 ≤ Δ(K) ≤ w_{K_θ}(a_1) ≤ 1, and by minimality every convex body properly contained in K has thickness less than 1. So K is reduced and Δ(K) = 1.

(d) *K contains every p_j.* If p_j ∉ K, then h_K(a_j) < ½ by (a) and compactness. Also h_K(−a_j) ≤ h_S(−a_j) ≤ ½. So w_K(a_j) < 1, a contradiction. ∎

## 2. Splitting nearly parallel strips

Let d ≥ 3 and 0 < b < 1/(d − 1). Let a_1,…,a_d ∈ R^d be unit vectors with a_i·a_j = −b for i ≠ j. They exist and are linearly independent, because the matrix (1+b)I − bJ (J the all-ones matrix) is positive definite. For each i let π(i) = {j, k} be a pair of distinct indices, both different from i, and let Y_i be a finite set of vectors y with

(Y) y·a_i = 0, y·a_j = y·a_k for π(i) = {j,k}, and |y·a_m| ≤ (1 − b)/2 for all m ≠ i.

Put P₀ = ⋃_i { ±½a_i + y : y ∈ Y_i }.

**Lemma 2.** For every ε > 0 there is a reduced body K with Δ(K) = 1 that has a point within distance ε of each point of P₀.

*Proof.* Let n_i = (a_j − a_k)/|a_j − a_k| for π(i) = {j,k}. Then n_i·a_i = −b + b = 0 and n_i·y = 0 for y ∈ Y_i. List the points of {±½a_i + y : y ∈ Y_i} as ½σ_r a_i + y_r with σ_r = ±1, r = 1,…,R_i. For δ > 0 put η = √δ and

a_{i,r} = σ_r(cos(rδ) a_i + sin(rδ) n_i), p_{i,r} = ½a_{i,r} + (1 − η)y_r.

We check condition (L) of Lemma 1 for all pairs (i,r) and all small δ. Note that p_{i,r} − a_{i,r} = −½a_{i,r} + (1 − η)y_r, so we must consider the points ±½a_{i,r} + (1 − η)y_r. All y_r are orthogonal to a_i and n_i, hence to every a_{i,s}.

- p_{i,r}·a_{i,r} = ½.
- Same i, s ≠ r: |(±½a_{i,r} + (1 − η)y_r)·a_{i,s}| = ½cos((r − s)δ) < ½ for small δ.
- Different indices i ≠ m: |a_{i,r} − σ_r a_i| and |a_{m,s} ∓ a_m| (with the matching sign) are O(δ). So |(±½a_{i,r} + (1 − η)y_r)·a_{m,s}| ≤ ½b + (1 − η)(1 − b)/2 + Cδ = ½ − √δ(1 − b)/2 + Cδ, with C independent of δ. This is less than ½ for small δ.

The a_{i,r} span R^d for small δ. Also |p_{i,r} − (½σ_r a_i + y_r)| = O(√δ). Lemma 1 gives K. ∎

**Corollary 3.** If every orthogonal projection of P₀ onto a 2-plane has diameter greater than c, then there is a reduced body of thickness 1 all of whose projections onto 2-planes have diameter greater than c.

*Proof.* E ↦ diam(P_E P₀) is continuous on the compact Grassmannian, so it is at least c + 3ε for some ε > 0. Moving each point by at most ε changes these diameters by at most 2ε. ∎

If P₀ = −P₀, then diam(P_E P₀) = 2 max_{p∈P₀} |P_E p|, because |P_E(p − p′)| ≤ |P_E p| + |P_E p′| and 2p = p − (−p).

## 3. Dimension three

Let α = 161/163, β = 18/163. Then α² + 2β² = 1. Put

a_1 = (α, −β, −β), a_2 = (−β, α, −β), a_3 = (−β, −β, α).

These are unit vectors with a_i·a_j = −b, b = 2αβ − β² = 5472/26569 ≈ 0.206 < ½. Let μ = 21097/44750 and

y_1 = μ(2β, α, α), y_2 = μ(α, 2β, α), y_3 = μ(α, α, 2β).

Then y_i·a_i = 0 and y_i·a_j = μ(α² − αβ − 2β²) = (1 − b)/2 for j ≠ i. So (Y) holds with π(i) the two indices other than i and Y_i = {y_i, −y_i}. Here P₀ = {±½a_i ± y_i} has 12 points and P₀ = −P₀.

**Proposition 4.** diam(P_E P₀) > 1.45 for every 2-plane E.

*Proof.* We have |y_i|² = μ²(4β² + 2α²) = 2μ², so |p|² = ¼ + 2μ² for p ∈ P₀. Let n = (n_1,n_2,n_3) be a unit normal of E. Suppose diam(P_E P₀) ≤ 1.45. Then for all p ∈ P₀, (1.45/2)² ≥ |P_E p|² = |p|² − (p·n)², so

|p·n| ≥ κ := 0.4109, because ¼ + 2μ² − 0.725² = 0.168888… > 0.4109² = 0.168838….

Put A = α/2 + 2μβ, B = μα − β/2, A′ = α/2 − 2μβ, B′ = μα + β/2. Then ½a_1 + y_1 = (A, B, B) and ½a_1 − y_1 = (A′, −B′, −B′), and similarly for i = 2, 3. With σ = n_1 + n_2 + n_3, c₁ = A − B and c₂ = A′ + B′ the condition says, for i = 1, 2, 3,

(1) |c₁n_i + Bσ| ≥ κ, (2) |c₂n_i − B′σ| ≥ κ,

where 0.1875 < c₁ < 0.1876, 0.4104 < B < 0.4105, 0.9106 < c₂ < 0.9107, 0.5208 < B′ < 0.5209.

Replacing n by −n we may assume σ ≥ 0. Also |n_i| ≤ 1 and σ ≤ √3.

*From (1).* c₁n_i + Bσ ≥ −c₁ > −κ, so c₁n_i ≥ κ − Bσ for each i. Summing over i gives (c₁ + 3B)σ ≥ 3κ, so σ ≥ 1.2327/1.4191 > 0.868.

*From (2).* For each i either c₂n_i ≥ κ + B′σ or c₂n_i ≤ B′σ − κ.

Case A: c₂n_i ≥ κ + B′σ for some i, say i = 1. Since n_1 ≤ 1, σ ≤ (c₂ − κ)/B′ < 0.4998/0.5208 < 0.96. Then for i = 2, 3, c₁n_i ≥ κ − Bσ > 0.4109 − 0.4105·0.96 > 0. So n_2, n_3 > 0 and σ > n_1 ≥ (κ + B′σ)/c₂. This gives σ > κ/(c₂ − B′) > 0.4109/0.3899 > 1.05, a contradiction.

Case B: c₂n_i ≤ B′σ − κ for i = 1, 2, 3. Summing, (3B′ − c₂)σ ≥ 3κ, so σ ≥ 1.2327/(1.5627 − 0.9106) = 1.2327/0.6521 > 1.89 > √3, a contradiction. ∎

Corollary 3 with c = 1.45 proves the Theorem for d = 3. (Numerically the minimum over E for this P₀ is about 1.462.)

## 4. Dimensions d ≥ 4

Let a_i = αe_i − βΣ_{j≠i}e_j with α² + (d − 1)β² = 1 and 2αβ − (d − 2)β² = b. By the implicit function theorem such α, β exist for small b > 0, with β = b/2 + O(b²) and α = 1 + O(b²). Then |a_i| = 1 and a_i·a_j = −b. All O-constants below depend only on d.

Let π(i) = {1,2,3}∖{i} for i ≤ 3 and π(i) = {1,2} for i ≥ 4. Let V_i be the set of v ∈ {−1,1}^d that take equal values at the two indices of π(i). For v ∈ V_i let y_{i,v} be the vector with y·a_i = 0 and y·a_m = v_m(1 − b)/2 for m ≠ i. Condition (Y) holds for Y_i = {y_{i,v} : v ∈ V_i}. The set P₀ consists of the points

p_{i,v} = ½v_i a_i + y_{i,v}, v ∈ V_i, 1 ≤ i ≤ d,

(y_{i,v} does not depend on v_i, so both signs of ½a_i occur). P₀ = −P₀. Every v ∈ {−1,1}^d lies in some V_i with i ≤ 3, because two of v_1, v_2, v_3 are equal.

**Expansion.** p = p_{i,v} is determined by p·a_i = ½v_i and p·a_m = ½v_m − ½b(v_m + v_i) for m ≠ i. On the other hand x·a_m = x_m − (b/2)Σ_{l≠m}x_l + O(b²) for bounded x. Hence p_{i,v} = ½(v + bδ_{i,v}) + O(b²), where, with Σ_{≠m} = Σ_{l≠m}v_l,

(δ_{i,v})_i = ½Σ_{≠i}, (δ_{i,v})_m = ½Σ_{≠m} − v_m − v_i for m ≠ i.

Consequently, if g ≠ h, v_g = v_h = 1, i ∉ {g,h}, v_i = −1 and C = {1,…,d}∖{g,h}, then

(3) (δ_{i,v})_g + (δ_{i,v})_h = 2·½(1 + Σ_{c∈C}v_c) = 1 + Σ_{c∈C} v_c.

**Proposition 5.** For all sufficiently small b > 0, diam(P_E P₀) > √2 for every 2-plane E.

*Proof.* Otherwise there are b_n → 0 and 2-planes E_n with |P_n p|² ≤ ½ for all p ∈ P₀(b_n), where P_n is the matrix of the orthogonal projection onto E_n. We write b for b_n. Since 4|P_n p_{i,v}|² = vᵀP_n v + 2b vᵀP_n δ_{i,v} + O(b²) and tr P_n = 2, we get for every i and every v ∈ V_i

(4) g_n(v) + 2b vᵀP_n δ_{i,v} ≤ O(b²), where g_n(v) = 2Σ_{j<k}(P_n)_{jk}v_jv_k.

*Step 1: the off-diagonal entries of P_n are O(b).* Every v lies in some V_i, so (4) gives g_n(v) ≤ C₁b for every v ∈ {−1,1}^d. The mean of g_n over {−1,1}^d is 0, so Σ_v|g_n(v)| ≤ 2·2^d C₁b. The functions v_jv_k (j < k) are orthonormal for the uniform probability measure, so |2(P_n)_{jk}| ≤ mean of |g_n| ≤ 2C₁b.

*Step 2: the limit.* Pass to a subsequence with P_n → P. P is a diagonal orthogonal projection of rank 2, so it is the projection onto span(e_g, e_h) for some g ≠ h. Let C be the set of the other d − 2 indices. From P_n² = P_n and Step 1, for distinct c, c′ ∈ C,

(P_n)_{cc′}(1 − (P_n)_{cc} − (P_n)_{c′c′}) = O(b²), (P_n)_{gh}(1 − (P_n)_{gg} − (P_n)_{hh}) = O(b²).

The brackets tend to 1 and −1. So (P_n)_{cc′} and (P_n)_{gh} are O(b²).

*Step 3: averaging.* Let v ∈ V_i with v_g = v_h = 1, i ∈ C, v_i = −1. By Step 2, g_n(v) = Σ_{c∈C}τ_c v_c + O(b²) with τ_c = 2((P_n)_{gc} + (P_n)_{hc}). By (3), vᵀP_nδ_{i,v} = 1 + Σ_{c∈C}v_c + o(1). So (4) gives

(5) Σ_{c∈C}τ_c v_c + 2b(1 + Σ_{c∈C}v_c) ≤ o(b).

Suppose there is a probability distribution on such pairs (i,v), not depending on n, under which every v_c (c ∈ C) has mean 0. Averaging (5) then gives 2b ≤ o(b), a contradiction. It remains to find this distribution. Describe v by M = {c ∈ C : v_c = −1}. We need sets M that are *allowed*, meaning that some i ∈ M has v constant on π(i), and P(c ∈ M) = ½ for every c ∈ C.

- Case |{g,h} ∩ {1,2,3}| = 2. Let i′ be the third element of {1,2,3}, so π(i′) = {g,h}. Pick c₀ ∈ C with c₀ ≥ 4. Take M = {c₀} and M = C∖{c₀}, each with probability ½. A one-element set M = {i} is always allowed, since v = 1 on π(i) ∌ i. The set C∖{c₀} is allowed with i = i′, since v = 1 on {g,h}.
- Case |{g,h} ∩ {1,2,3}| = 1. Say g ∈ {1,2,3} and {1,2,3} = {g,k,l}. Take M = {k} and M = C∖{k}, each with probability ½. The second set contains l and is allowed with i = l, because π(l) = {g,k} and v_g = v_k = 1.
- Case {g,h} ∩ {1,2,3} = ∅. Then {1,2,3} ⊂ C. Put N = |C| = d − 2 ≥ 3. Take each M = {c}, c ∈ C, with probability 1/(2(N−1)), and M = C with probability ½ − 1/(2(N−1)) ≥ 0. The total is N/(2(N−1)) + ½ − 1/(2(N−1)) = 1, and P(c ∈ M) = 1/(2(N−1)) + ½ − 1/(2(N−1)) = ½. M = C is allowed with i = 1, since v = −1 on {2,3}. ∎

Corollary 3 with c = √2 proves the Theorem for d ≥ 4. ∎

---

## Remarks

1. **Why this does not contradict known results.** The repository note cited above claims √2 when all minimal normals can be oriented consistently, and the factor (1+√5)/2 ≈ 1.618 in general. The examples here have three pairwise obtuse minimal normals, which is the inconsistent case, and values between √2 and 1.48. Nothing from that note is used.
2. **The chords are essential.** The strip system S is centrally symmetric and contains the ball ½B, which is the only centrally symmetric reduced body of thickness 1 with centre 0. The asymmetric choice of locked ends (one end per strip direction) is what makes K different from a ball.
3. **Numerical values (not proved).** With equal b the best value of min_E diam(P_E P₀) for d = 3 is about 1.4735, near b = 0.226. For d = 4 and 5 it is about 1.452 at b = 0.1.

## Steps most worth checking

1. Lemma 1(b): the angle φ₀ must not depend on θ. This holds because D_j ⊂ T_θ for all θ < ρ.
2. Lemma 2, same index i: the strips a_{i,r} are nearly parallel, and the points y_r can be far apart. The inequality survives only because all y_r are exactly orthogonal to all a_{i,s}. This is why Y_i must lie in the hyperplane orthogonal to n_i.
3. Section 4, (3) and the balanced distributions.

## What was checked by computer

`verify.py` (run `python3 verify.py`; needs numpy and scipy; about one minute; last line `DONE`):

- exact rational check of every identity and numerical inequality in Section 3;
- an explicit system of 12 rational unit vectors and 12 rational points satisfying (L) exactly, with smallest gap 8·10⁻⁶;
- floating point: for this explicit system, K_θ with θ = 10⁻⁶ and 10⁻⁷ has thickness 1 to within 10⁻¹⁵, deleting any p_j makes its width in direction a_j less than 1, and all plane projections of the 12 points have diameter at least 1.4256 > √2;
- exact check of the balanced distributions of Section 4 for d = 4,…,9;
- floating point: the expansion of p_{i,v}, and min_E diam(P_E P₀) = 1.42098 (d = 4, b = 0.01), 1.45237 (d = 4, b = 0.1), 1.42099 and 1.45238 (d = 5).

## Literature search (22 December 2026)

Searched: general web search, arXiv, Zenodo, hexagonmath.org, zbMATH Open, OpenAlex, Crossref, and the citation lists of the 2003 paper and of Lassak–Martini, *Reduced convex bodies in Euclidean space—a survey*, Expo. Math. 29 (2011), 204–219. No proof or disproof of the projection statement was found. arXiv:2606.28612 (area of planar reduced bodies) and arXiv:2612.11865 (strictly convex reduced bodies have constant width) do not treat it. Not reachable: p. 559 of the source, and the text of the 2011 survey (access refused by the publisher and by CORE).

---

## Remarks added after the review

An independent AI referee rederived every step and found no gap ([report](../lassakproj-review/REPORT.md)). Verdict:
**the theorem is correct for d = 3 (every plane projection has diameter > 1.45) and for d ≥ 4 (> √2).** This is not human
peer review. The following is part of this document.

**What is and is not refuted.** Read the verdict line as: *disproved as reported in the repository note; the printed
wording on p. 559 of Lassak's paper has not been verified* by the author, the referee or the coordinating session
(paywall; the 2011 and 2014 Lassak–Martini surveys, which may restate the question, were not reachable either; the
abstract, the zbMATH review Zbl 1033.52002 and Lassak's later papers that were readable mention only the unbounded
diameter/thickness ratio for d ≥ 3, not projections). The theorem refutes each of these readings: "some" or "every"
two-dimensional projection has diameter at most √2·Δ(R); some projection lies in a disk of radius (√2/2)Δ(R); some
hyperplane projection has diameter at most √2·Δ(R); any of these for d = 3 only. It does **not** refute: a comparison of
the projection's diameter with the projection's own thickness; a statement about reduced polytopes only (K comes from
Zorn's lemma and is not shown to be a polytope); a statement about strictly convex reduced bodies (true, since those
have constant width).

**Other remarks.**
- In Remark 1, "which is the inconsistent case" should read "so the consistent-orientation hypothesis of the earlier
  note must fail for K"; the proof shows this only by inference. There is no conflict with that note: for the d = 3 body
  its method gives an upper bound of about 1.487, against a true minimum of about 1.462 for the twelve-point set.
- For d ≥ 4 the proof gives existence for all sufficiently small b by compactness, with no explicit b or margin.
- **Independent computations by the referee:** an exact covering of all projection directions proves diameter > 1.46 for
  the twelve-point set; a separate explicit system of 12 rational directions and 12 rational points satisfies (L)
  exactly, with every plane projection of squared diameter > 2.001; an explicit body K_θ (θ = 1/2000000, 50 vertices)
  has thickness exactly 1 over all 749,700 candidate normals and loses thickness when any locked point is deleted;
  floating-point minima for d = 4, 5, 6 of 1.42098 at b = 0.01 and 1.45237 at b = 0.1. The coordinating session reran
  the referee's scripts.
- **Priority:** no earlier proof, disproof or restatement found (web, arXiv, Zenodo, zbMATH Open, Crossref, OpenAlex and
  Semantic Scholar citation lists; hexagonmath.org only lightly). The problem lists of the 2011 and 2014 surveys are the
  weak point.
