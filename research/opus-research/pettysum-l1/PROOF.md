# Equidistant points in l_p sums of Euclidean spaces, 1 ≤ p < 2, by characters of finite abelian groups

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, results

**Question.** Petty's conjecture says that every d-dimensional normed space contains d+1 equidistant points. R. Karasev asked about the l_1 sum of two Euclidean
spaces as a possible counterexample (K. Swanepoel, *Combinatorial distance geometry in normed spaces*, [arXiv:1702.00066](https://arxiv.org/abs/1702.00066),
section 3; A. Lin, [arXiv:1811.04783](https://arxiv.org/abs/1811.04783)). The task here: do E^{a_1} ⊕_p … ⊕_p E^{a_k} (norm (Σ|x_j|^p)^{1/p}, Euclidean |·|)
contain d+1 equidistant points, d = a_1+…+a_k, for all k and all a_j ≥ 1, first for p = 1, then for all 1 ≤ p ≤ ∞?

**Verdict: PARTIAL.** Two summands are settled for every p, by a short proof without computer. For three summands only finitely many triples can remain, but the
proof gives no usable bound. For four or more summands and p < 2 the general case is open.

> **Theorem 1.** For all a, b ≥ 1 and all 1 ≤ p ≤ ∞, E^a ⊕_p E^b contains a+b+1 equidistant points.
>
> **Theorem 2.** Let k ≥ 2, 2 − 2/k ≤ p < 2, and let at most two of a_1,…,a_k be odd. Then E^{a_1} ⊕_p … ⊕_p E^{a_k} contains d+1 equidistant points.
>
> **Theorem 3.** For every k there is D(k) such that for all 1 ≤ p < 2 and all (a_1,…,a_k) with d ≥ D(k) and at most two odd entries, the l_p sum contains d+1 equidistant points.
>
> **Theorem 4.** For every c > 0 there is D'(c) such that for all k, all 1 ≤ p < 2 and all (a_1,…,a_k) with d ≥ D'(c) and min a_j ≥ cd (no parity condition), the l_p sum contains d+1 equidistant points.
>
> **Theorem 5.** There is D_3 such that for all 1 ≤ p < 2 and all a_1, a_2, a_3 with d ≥ D_3, the l_p sum of three summands contains d+1 equidistant points.
>
> **Computation 6** (p = 1, ball arithmetic, `certify_triples.py`). See section 7.

**Not claimed.** D(k), D'(c), D_3 are not computed (the proofs are effective in principle, but the bounds would be far beyond any case-by-case check). So Theorem 5 does **not** settle all triples.
Open for p < 2: k ≥ 4 with three or more odd a_j when some a_j is small compared with d; for given k, the finitely many tuples below D(k); all statements uniform in k at p = 1.
Nothing is said about maximal sizes.

**What remains of "Petty for l_p sums of Euclidean spaces".** p = ∞ is trivial (products of simplices have ∏(a_j+1) ≥ d+1 points). 2 ≤ p < ∞ holds for all k (short proof in section 2; for p ≤ 4 it is
contained in L. Chalmers, Zenodo [23565543](https://zenodo.org/records/23565543)). For 1 ≤ p < 2 the results are those above. The earlier folder [`../pettysum`](../pettysum/PROOF.md) has another proof of Theorem 1 for p = 1; [`../pettysum-multi`](../pettysum-multi/PROOF.md) (not refereed) has
further families for p = 1. Neither is used in Theorems 1–5.

**Idea.** Take the points to be the elements of a finite abelian group G, and let the j-th coordinate be spanned by a set S_j of characters with positive weights. Since −|x−y|^p is conditionally positive definite, "all distances are 1" becomes
"βv_m + (a sum of nonnegative higher order terms) = 1 for every nontrivial character m", β = p/2. Brouwer's theorem gives weights v ≥ 0 for which the left side is ≥ 1 where v_m = 0. A one-line estimate shows that each coordinate contributes at most 1−β at such an m. For two summands this is ≤ 1, and we are done, for **any** choice of the sets S_j.

## 1. Notation

p ∈ [1,2), β = p/2 ∈ [½,1), γ = 1/β ∈ (1,2]. For −1 ≤ x ≤ 1

  (1−x)^β = 1 − Σ_{l≥1} b_l x^l, b_1 = β, b_2 = β(1−β)/2, b_l > 0, Σ_{l≥1} b_l = 1;
  (1−x)^γ = 1 − γx + Σ_{l≥2} c_l x^l, c_2 = γ(γ−1)/2, c_l ≥ 0, Σ_{l≥2} c_l = γ−1.

(c_{l+1}/c_l = (l−γ)/(l+1) ≥ 0 for l ≥ 2; both sums are the values at x = 1. The series converge absolutely.) Also b_l = (β/l)∏_{i<l}(1−β/i) ≤ (1/l)∏_{i=1}^{l−1}(1−1/(2i)) ≤ l^{−3/2}, hence

  Σ_{l>R} b_l ≤ 2R^{−1/2}. (1)

G is a finite abelian group of order n ≥ 2, Ĝ its character group, written additively; χ_m is the character of m ∈ Ĝ. ρ(G) is the number of real characters m ≠ 0 (those with 2m = 0). A set S ⊂ Ĝ∖{0} is *symmetric* if S = −S.

**Data.** Pairwise disjoint symmetric sets S_1,…,S_k with union Ĝ∖{0}, |S_j| = a_j (so Σa_j = n−1; S_j = ∅ is allowed). Such sets exist if and only if the number of odd a_j is at most ρ(G): their numbers have the same parity because ρ(G) ≡ n−1, so one can give one real character to every odd a_j, the remaining ones in twos to any
sets that can hold them (all a_j that are ≥ 2, resp. ≥ 3 if odd, can absorb them; if ρ(G) ≤ 1 nothing remains), and fill up with pairs {m,−m}. We use only: ρ(Z_n) = 0 or 1 for n odd or even, and explicit choices below.

A *weight* is a function v : Ĝ∖{0} → [0,∞) with v_{−m} = v_m. Put V_j = Σ_{S_j} v, and for V_j > 0

  ν_j = v1_{S_j}/V_j (a symmetric probability measure on Ĝ), φ_j(g) = Σ_m ν_j(m)χ_m(g) ∈ [−1,1],
  V_j(1−φ_j(g))^β = V_j − Σ_m f_j(m)χ_m(g), f_j = V_j Σ_{l≥1} b_l ν_j^{*l}. (2)

If V_j = 0 put f_j = 0. All f_j(m) ≥ 0, also at m = 0, and Σ_{m∈Ĝ} f_j(m) = V_j (g = 0 in (2)). Write f_j = βv1_{S_j} + h_j, h_j = V_jΣ_{l≥2}b_lν_j^{*l}, H = Σ_j h_j. Each h_j is a continuous function of v (also where V_j = 0, since 0 ≤ h_j ≤ V_j).

**Lemma 1 (dictionary).** If a weight v satisfies

  Σ_j f_j(m) = 1, i.e. βv_m + H(m) = 1, for all m ∈ Ĝ∖{0}, (3)

then E^{a_1} ⊕_p … ⊕_p E^{a_k} contains n points x_g (g ∈ G) at pairwise distance 1, with |x_g^j|^p = 2^{−β}V_j/n for all g, j.

*Proof.* Let α_j = (V_j/n)^{γ} and let x_g^j be the vector ((α_jν_j(m)/2)^{1/2}χ_m(g))_{m∈S_j}. These vectors z satisfy z_{−m} = conj(z_m), which defines a real Euclidean space of dimension |S_j| = a_j. We have |x_g^j|² = α_j/2 and |x_g^j−x_h^j|² = α_j(1−φ_j(g−h)). By (2) and (3), for g ≠ h, with F_0 = Σ_jf_j(0),

  Σ_j|x_g^j−x_h^j|^p = n^{−1}Σ_jV_j(1−φ_j(g−h))^β = n^{−1}(Σ_jV_j − F_0 − Σ_{m≠0}χ_m(g−h)) = n^{−1}((n−1) − (−1)) = 1,

since Σ_jV_j = Σ_mΣ_jf_j(m) = F_0 + n−1. ∎

**Lemma 2 (complementarity).** There is a weight v with βv_m + H(m) ≥ 1 for all m ≠ 0, with equality whenever v_m > 0.

*Proof.* v ↦ (max(0,(1−H(m))/β))_m maps the compact convex set of weights with values in [0,1/β] continuously into itself. Take a fixed point (Brouwer). ∎

**Lemma 3 (key estimate).** Let v be any weight with Σ_if_i(m) = 1 for all m ≠ 0 with v_m > 0. Then f_j ≤ 1 on Ĝ, and f_j(m) ≤ 1−β if m = 0 or v_m = 0 or m ∉ S_j. More precisely, with g_j = f_j/V_j (V_j > 0), for these m

  γf_j(m) = V_jΣ_{l≥2}c_l g_j^{*l}(m). (4)

*Proof.* By (2) Σ_mg_j(m)χ_m = 1−(1−φ_j)^β, so φ_j = 1−(1−Σg_jχ_m)^γ, which means ν_j = γg_j − Σ_{l≥2}c_lg_j^{*l}. At the m in question ν_j(m) = 0; this is (4). Let s = max f_j. Since g_j is a probability measure,
V_jg_j^{*l}(m) = Σ_xg_j^{*(l−1)}(x)f_j(m−x) ≤ s, so f_j(m) ≤ β(γ−1)s = (1−β)s at these m. If the maximum s is attained at such an m, then s = 0. Otherwise it is attained at some y ∈ S_j with v_y > 0, and s ≤ Σ_if_i(y) = 1. ∎

**Lemma 4 (one more point).** If (3) holds and 2^{−β}Σ_jV_j ≤ n, then for each i, E^{a_1} ⊕_p … E^{a_i+1} … ⊕_p E^{a_k} contains n+1 equidistant points.

*Proof.* Take the points of Lemma 1 and the point whose i-th coordinate is ζe, e a unit vector in the additional direction, and whose other coordinates are 0. The p-th power of its distance to every x_g is Σ_{j≠i}2^{−β}V_j/n + (|x_g^i|²+ζ²)^β, a continuous increasing function of ζ ≥ 0, at most 1 for ζ = 0. ∎

## 2. Theorems 1 and 2

*Proof of Theorem 2, and of Theorem 1 for p < 2* (for k = 2 the condition p ≥ 2−2/k is p ≥ 1). The assumption says k(1−β) ≤ 1. Let N = d+1.

*(i) At most one a_j is odd.* Take G = Z_N. If N is odd, d is even and no a_j is odd; if N is even, exactly one is, and ρ(G) = 1. So sets S_j exist. Let v be as in Lemma 2. If v_m = 0, then by Lemma 3 1 ≤ Σ_jf_j(m) ≤ k(1−β) ≤ 1. So (3) holds for all m ≠ 0, and Lemma 1 gives N points.

*(ii) Two are odd, say a_1 and a_2.* Then N is odd. Take G = Z_{N−1} and the sizes a_1−1, a_2, a_3,…, with sum N−2 and exactly one odd entry. By (i) (3) holds. By Lemma 3 ΣV_j = (n−1) + Σ_jf_j(0) ≤ n−1+k(1−β) ≤ n, so Lemma 4 with i = 1 gives N points in the required space. ∎

*Theorem 1 for p ≥ 2.* p = ∞: products of regular simplices of side 1 give (a+1)(b+1) points. 2 ≤ p < ∞ (any number k of summands): let s = 2^{−1/p} ≥ 1/√2. In E^{a_j} take the a_j vertices of a regular simplex of side 1, all of norm s: circumradius ρ < 1/√2, centre ζ_je_j, ζ_j = √(s²−ρ²) > 0. Put
these k simplices in the different summands (other coordinates 0); points of different ones have distance (2s^p)^{1/p} = 1. This is d points. The last point is q = (−t_1e_1,…,−t_ke_k), t_j ≥ 0: the p-th power of its distance to the j-th simplex is F_j(t_j)+Σ_it_i^p, F_j(t) = (s²+2ζ_jt+t²)^{p/2}−t^p.
F_j(0) = ½, F_j' = p[(s²+2ζ_jt+t²)^{p/2−1}(ζ_j+t)−t^{p−1}] > 0, and F_j(t) ≥ (t²+2ζ_jt)^{p/2}−t^p ≥ pζ_jt^{p−1} → ∞. Let t_j(u) = F_j^{−1}(u), u ≥ ½. The function u+Σt_j(u)^p is continuous, equal to ½ at u = ½ and > 1 at u = 1, so it equals 1 for some u; then all distances from q are 1. ∎

*Remark.* The proof works for every abelian group and every choice of the S_j. For p = 1, k = 3 the same estimate gives only Σf_j(m) ≤ 3/2. From here on the S_j must be chosen well.

## 3. Proposition 5: good partitions

Fix s ≥ 0 and consider groups G = Z_2^s × Z_M, n = 2^sM. Then G ≅ Ĝ, at most 2^{s+1} elements x satisfy 2x = 0 (call this set Λ), and λx = 0 has at most 2^s|λ| solutions for every integer λ ≠ 0. C denotes constants depending on k and s only (not on β, n, a_j), possibly different at each place.

> **Proposition 5.** Let k, s be given. For every ε > 0 there is n_0 such that for all n = 2^sM ≥ n_0, all β ∈ [½,1), and all a_1,…,a_k ≥ 0 with sum n−1 of which at most ρ(G) are odd, there are sets S_j with |S_j| = a_j and a weight v > 0 satisfying (3), and |V_j − a_j| ≤ εn for all j.
> If moreover all a_j ≥ cn, c > 0, one can have |v_m−1| ≤ C'√(log n/n) for all m ≠ 0 and |φ_j(g)| ≤ C'√(log n/n) for all j and g ≠ 0, with C' depending on k, s, c.

### 3.1 Choice of the sets

Let R ≥ 2 be a large integer depending on k and s (fixed in 3.4), η = 1/(4R). Call j *small* if a_j ≤ n^η, otherwise *big*. There are big j when n is large. Omit the j with a_j = 0.

*Small sets.* Each small S_j consists of ⌊a_j/2⌋ pairs ±x and, if a_j is odd, one real character r_j; the r_j are different. (There are enough real characters; each odd big set also gets one, and the rest, an even number ≤ 2^{s+1}, goes to one big set.) Let x_1,…,x_L, L ≤ kn^η, be representatives of all the pairs in small sets. We choose them so that

  Σλ_ix_i ∉ Λ for all integer vectors λ with 1 ≤ Σ|λ_i| ≤ 2R. (5)

This is possible for large n: for independent uniform x_i ∈ Ĝ and a fixed λ with λ_1 ≠ 0, λ_1x_1 is uniform on a subgroup of index ≤ 2^{s+1}R, so the event has probability ≤ C_R/n; there are at most (2L+1)^{2R} ≤ C_Rn^{2Rη} = C_Rn^{1/2} vectors λ. By (5) the x_i are not real and the pairs are different.

Let 𝓔 be the set of all m ≠ 0 lying in some l-fold sumset lS_j = S_j+…+S_j with j small, 1 ≤ l ≤ R. It contains the small sets, and |𝓔| ≤ kRn^{ηR} = kRn^{1/4}. Consequences of (5):

(a) For each m ∈ 𝓔 there is exactly one small j with m ∈ lS_j for some l ≤ R. *Proof:* an element of lS_j is a sum Σλ_ix_i over representatives belonging to S_j, Σ|λ_i| ≤ l, plus 0 or r_j. If it equals such an expression for i ≠ j, the difference of the two Σ's lies in Λ and has length ≤ 2R, so by (5) all λ's are 0 and m ∈ {0,r_i}∩{0,r_j} = {0}.
(b) If m ≠ 0, j small and m = x+y = x'+y' with x, y, x', y' ∈ S_j, then {x,y} = {x',y'}. *Proof:* the same with length ≤ 4: the parts from representatives agree as integer combinations, hence also the real parts. If that part is ±x_i±x_{i'} with i ≠ i', or ±2x_i, or ±x_i (then the other element is r_j), the pair is determined; if it is 0, then m ∈ {0, r_j}; m = 0 is excluded, and m = r_j = x+y with zero nonreal part is impossible for two elements of S_j.

*Big sets.* The remaining pairs, a set Π of (n−O(n^η))/2 pairs, are distributed at random among the big j, with prescribed numbers n_j of pairs (n_j = a_j/2+O(1)). Put p_j = a_j/n, r_j(m) = |{x ∈ S_j : m−x ∈ S_j}|, and δ_n = K(log n)(n^{−1/2}+n^{−η}), K = K(k,s,R) large.

**Claim.** With positive probability, for all big j, all m ∈ Ĝ∖{0} and all z ∈ Ĝ:
(Q1) |r_j(m) − p_ja_j| ≤ δ_na_j; (Q2) |(z+𝓔)∩S_j| ≤ δ_na_j; (Q3) |Σ_{x∈S_j}χ_x(g)| ≤ K√(n log n) for all g ≠ 0.
If all a_j ≥ cn (so that no small j exist and 𝓔 = ∅), (Q1) holds with δ_n = K√(log n/n), K depending also on c.

*Proof.* First assign the pairs independently, pair by pair, to j with probability q_j = n_j/|Π| = p_j(1+O(n^{η−1})) + O(1/n). The probability that all n_j are attained is at least (n+1)^{−k}, because a multinomial distribution whose means are integers has its mode there. So events of probability ≥ 1−n^{−k−5} may be used after conditioning.
(Q1): apart from O(1) terms (x or m−x real; x and m−x in the same pair, which forces 2x = m) and O(n^η) terms that vanish (x or m−x in a small set), r_j(m) is a sum of n−O(n^η) indicators I_x = [the pairs of x and of m−x are both assigned to j], each of probability q_j². I_x shares a pair with I_y only if y ∈ {−x, ±(m−x)}. So the x can be split into 4 classes within
which the I_x are independent. By Bernstein's inequality r_j(m) = nq_j² + O(√(nq_j²log n)+log n+1+n^ηq_j²) with the required probability. Divide by a_j ≥ n^η and use √(p_ja_j log n)/a_j = √(log n/n), log n/a_j ≤ n^{−η}log n.
(Q2): |(z+𝓔)∩S_j| is, up to O(1), a sum of at most |𝓔| indicators (at most two for each pair) of probability q_j, so it is O(|𝓔|p_j+log n+1), and |𝓔|/n ≤ Cn^{−3/4}. (Q3): Hoeffding's inequality for Σ_{pairs}([pair in S_j]−q_j)2Re χ_x(g); the mean is q_j(Σ_{x≠0}χ_x(g)+O(n^η)) = O(n^η). ∎

For large n fix such sets. All O(·) below have constants depending on k and s only; θ ∈ (0,½], δ = δ_n, and we use 1/a_j ≤ n^{−η} ≤ δ for big j.

### 3.2 Expansion for big sets

Let M_0 = Ĝ∖({0}∪𝓔), S_j* = S_j∖𝓔. Consider weights v with values in [0,2] on 𝓔 and |v_m−1| ≤ θ on M_0. Let w = v−1 on M_0. For big j let W_j = Σ_{S_j*}w. Let m ≠ 0. We claim, for big j,

  V_jν_j^{*2}(m) = p_j − W_j/n + (2/a_j)Σ_{x∈S_j*, m−x∈S_j*}w_x + O(θ²+δ), (6)
  V_jν_j^{*l}(m) = p_j + W_j/n + O(θ²+δ) for l ≥ 3, uniformly in l. (7)

*Proof.* By (Q2) S_j contains at most δa_j elements of 𝓔 and, for every m, at most δa_j elements x with m−x ∈ 𝓔. Extend w by v−1 ∈ [−1,1] to 𝓔. Then V_j = a_j+W_j+O(δa_j), |W_j| ≤ θa_j. For l = 2,
V_j²ν_j^{*2}(m) = Σ(1+w_x)(1+w_{m−x}) over x ∈ S_j∩(m−S_j) = r_j(m)+2Σ_{x,m−x∈S_j*}w_x+O((θ²+δ)a_j). Divide by V_j, use r_j(m) = (p_j+O(δ))a_j and p_jW_j/a_j = W_j/n; this is (6).
For l = 3, V_j³ν_j^{*3}(m) = (1_{S_j}(1+w))^{*3}(m). The part without w is Σ_{y∈S_j}r_j(m−y) = a_j²(p_j+O(δ)), where y = m contributes r_j(0) = a_j ≤ δa_j². The part linear in w is 3Σ_{x∈S_j}w_xr_j(m−x) = 3W_jp_ja_j+O(δa_j²); again x = m contributes O(a_j), and the x ∈ 𝓔 contribute O(δa_j²).
The parts quadratic and cubic in w: split w into its parts on M_0 and on 𝓔. Terms with a factor from 𝓔 are at most C·δa_j·a_j; the others are at most Cθ²Σ_{x∈S_j}r_j(m−x) ≤ Cθ²a_j². Dividing by V_j² = a_j²(1+2W_j/a_j+O(θ²+δ)) gives p_j+3W_j/n−2W_j/n+O(θ²+δ). (Here ν_j^{*3} is multiplied by V_j, and V_j·V_j^{−3} = V_j^{−2}.)
For l ≥ 4, V_jν_j^{*l}(m) = Σ_yν_j^{*(l−3)}(y)·V_jν_j^{*3}(m−y). For y ≠ m the second factor is given by the case l = 3; for y = m it is at most max v ≤ 2, and ν_j^{*(l−3)}(m) ≤ max ν_j ≤ 2/V_j = O(δ). ∎

Put ⟨w⟩ = n^{−1}Σ_{M_0}w = Σ_{big}W_j/n + O(0) (each element of M_0 is in exactly one big set). Since Σ_{big}p_j = 1+O(δ) and Σ_{l≥3}b_l = 1−β−b_2, 2b_2 = β(1−β), summing (6), (7) with weights b_l gives, for every m ≠ 0,

  Σ_{j big}h_j(m) = (1−β) + Bw(m) + (1−β)²⟨w⟩ + O(θ²+δ), Bw(m) = β(1−β)Σ_{j big}a_j^{−1}Σ_{x∈S_j*, m−x∈S_j*}w_x. (8)

(The coefficient of ⟨w⟩ is Σ_{l≥3}b_l − b_2 = 1−β−β(1−β) = (1−β)².) In particular the left side is (1−β)+O(θ+δ).

For small j and m ∉ 𝓔, m ≠ 0, or more generally if m ∉ lS_j for 1 ≤ l ≤ R: V_jν_j^{*l}(m) vanishes for l ≤ R and is ≤ max v ≤ 2 otherwise, so by (1)

  0 ≤ h_j(m) ≤ 4R^{−1/2}. (9)

### 3.3 The linear operator

On functions w : M_0 → R with sup norm ‖·‖ let 𝓛w = βw + Bw + (1−β)²⟨w⟩. *For large n, 𝓛 is invertible and ‖𝓛^{−1}‖ ≤ 9.*

*Proof.* By (Q1) ‖B‖ ≤ β(1−β)(1+Cδ). The average of Bw over M_0 (divided by n) is β(1−β)n^{−1}Σ_jΣ_{x∈S_j*}w_xa_j^{−1}|{m ∈ M_0 : m−x ∈ S_j*}| = β(1−β)⟨w⟩+O(δ‖w‖), because the cardinality is a_j−O(δa_j) by (Q2). So ⟨𝓛w⟩ = (β+β(1−β)+(1−β)²)⟨w⟩+O(δ‖w‖) = ⟨w⟩+O(δ‖w‖).
Therefore β‖w‖ ≤ ‖𝓛w‖+‖B‖‖w‖+(1−β)²|⟨w⟩| ≤ 2‖𝓛w‖+(β(1−β)+Cδ)‖w‖, i.e. (β²−Cδ)‖w‖ ≤ 2‖𝓛w‖, and β² ≥ ¼. ∎

### 3.4 Existence

Let 𝓚 be the compact convex set of weights v with 0 ≤ v ≤ 1/β on 𝓔 and |v−1| ≤ θ on M_0. Define Ψ : 𝓚 → weights by

  Ψ(v)_m = max(0,(1−H(m))/β) for m ∈ 𝓔; Ψ(v) = 1+𝓛^{−1}e on M_0, where e = 𝓛w + 1 − βv − H on M_0 (w = v−1).

By (8), (9): on M_0, βv+H = β+βw+(1−β)+Bw+(1−β)²⟨w⟩+O(θ²+δ+R^{−1/2}), so |e| ≤ C_1(θ²+δ+R^{−1/2}), and ‖Ψ(v)−1‖ ≤ 9C_1(θ²+δ+R^{−1/2}) on M_0. With θ = 18C_1(δ+R^{−1/2}) this is ≤ θ, provided 162C_1²(δ+R^{−1/2}) ≤ ½. C_1 does not depend on R. So first R, then n is taken large; Ψ maps 𝓚 into itself. Ψ is continuous and preserves the symmetry m ↔ −m.
By Brouwer Ψ has a fixed point v. At it, βv_m+H(m) = 1 on M_0; and on 𝓔 βv_m+H(m) ≥ 1, with equality if v_m > 0.

*v_m > 0 on 𝓔.* Suppose m ∈ 𝓔 and v_m = 0. Then H(m) ≥ 1, and Σ_ih_i(m) = H(m). Lemma 3 applies to v. The big j contribute (1−β)+O(θ+δ) by (8). By (a) all small j but one satisfy (9). For the remaining small j =: i we show

  h_i(m) = f_i(m) ≤ (11/12)(1−β). (10)

Then H(m) ≤ (23/12)(1−β)+O(θ+δ+R^{−1/2}) ≤ 23/24+O(θ+δ+R^{−1/2}) < 1 for R and then n large, a contradiction.

*Proof of (10).* We may assume V_i > 0. Let S⁺ = {x ∈ S_i : v_x > 0}. By Lemma 3 f_i ≤ 1, and f_i ≤ 1−β off S⁺. Let A = Σ g_i(x)f_i(m−x) over the x with x ∈ S⁺ and m−x ∈ S⁺. By (b) there are at most two such x, say x and y = m−x. If x ≠ y, then x ≠ −y (m ≠ 0) and not both are real (S_i has at most one real element); say x is not real. Then 2g_i(x)+g_i(y) ≤ 1 since x, −x, y are different, so
min(g_i(x),g_i(y)) ≤ 1/3 and A = 2V_ig_i(x)g_i(y) ≤ 2min(g_i(x),g_i(y)) ≤ 2/3 (using V_ig_i = f_i ≤ 1). If x = y, x is not real (m ≠ 0) and A ≤ g_i(x) ≤ ½. So A ≤ 2/3 always. The g_i-mass of the set of x occurring in A is at least A (f_i ≤ 1). For the other x at least one of x, m−x is not in S⁺. We need V_ig_i^{*2}(m) = Σ_xg_i(x)f_i(m−x), and for the terms
with m−x ∈ S⁺, x ∉ S⁺ we write g_i(x)f_i(m−x) = f_i(x)g_i(m−x) ≤ (1−β)g_i(m−x).

Let T be the set of the remaining x; it is invariant under x ↦ m−x. Its terms are ≤ (1−β)g_i(x) if m−x ∉ S⁺, and ≤ (1−β)g_i(m−x) if x ∉ S⁺. For a pair {x,m−x} ⊂ T, x ≠ m−x, the two terms are equal, and their sum 2V_ig_i(x)g_i(m−x) is at most 2(1−β)min(g_i(x),g_i(m−x)) if neither element is in S⁺, and at most 2(1−β)g_i(x) if x ∈ S⁺, m−x ∉ S⁺.
In the second case this could exceed (1−β)(g_i(x)+g_i(m−x)), so we argue as follows. In the second case the sum is 2f_i(m−x)g_i(x), f_i(m−x) ≤ 1−β. Hence the total of the terms from T is at most (1−β)·2g_i(S⁺∩T) + (1−β)g_i(T∖S⁺). This is only useful with a better constant, which is supplied by Lemma 6 below.
