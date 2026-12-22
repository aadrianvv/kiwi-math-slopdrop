# Equidistant points in l_p sums of Euclidean spaces, 1 ≤ p < 2, by characters of finite abelian groups

AI-generated research draft. It has not been peer reviewed.

## 0. Question, verdict, results

**Question.** Petty's conjecture says that every d-dimensional normed space contains d+1 equidistant points. R. Karasev asked about the l_1 sum of two Euclidean
spaces as a possible counterexample (K. Swanepoel, *Combinatorial distance geometry in normed spaces*, [arXiv:1702.00066](https://arxiv.org/abs/1702.00066),
section 3; A. Lin, [arXiv:1811.04783](https://arxiv.org/abs/1811.04783)). The task here: do E^{a_1} ⊕_p … ⊕_p E^{a_k} (norm (Σ|x_j|^p)^{1/p}, Euclidean |·|)
contain d+1 equidistant points, d = a_1+…+a_k, for all k and all a_j ≥ 1, first for p = 1, then for all 1 ≤ p ≤ ∞?

**Verdict: PARTIAL.** Two summands are settled for every p, by a short proof without computer. For three summands only finitely many triples can remain, but the
proof gives no usable bound, so the case k = 3 is not finished either. For four or more summands and p < 2 the general case is open.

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
> **Computation 6** (computer-assisted, ball arithmetic, a separate check for each triple). For p = 1 and three summands: all triples with d ≤ 57, and all with d ≤ 72 except possibly 15 (section 7).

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
If all a_j ≥ cn (so that for large n no small j exist and 𝓔 = ∅), (Q1) holds with δ_n = K√(log n/n), K depending also on c, and one can have in addition, for i ≠ j and m ≠ 0,
(Q4) |{x ∈ S_i : m−x ∈ S_j}| = p_ip_jn + O(√(n log n)).

*Proof.* First assign the pairs independently, pair by pair, to j with probability q_j = n_j/|Π| = p_j(1+O(n^{η−1})) + O(1/n). The probability that all n_j are attained is at least (n+1)^{−k}, because a multinomial distribution whose means are integers has its mode there. So events of probability ≥ 1−n^{−k−5} may be used after conditioning.
(Q1): apart from O(1) terms (x or m−x real; x and m−x in the same pair, which forces 2x = m) and O(n^η) terms that vanish (x or m−x in a small set), r_j(m) is a sum of n−O(n^η) indicators I_x = [the pairs of x and of m−x are both assigned to j], each of probability q_j². For y ≠ x, I_x and I_y involve a common pair only if y ∈ {m−x, −x, m+x, x−m, 2m−x}. A graph of maximal degree 5 has a proper colouring with 6 colours, so the x can be split into 6 classes within
each of which the I_x are independent. By Bernstein's inequality r_j(m) = nq_j² + O(√(nq_j²log n)+log n+1+n^ηq_j²) with the required probability. Divide by a_j ≥ n^η and use √(p_ja_j log n)/a_j = √(log n/n), log n/a_j ≤ n^{−η}log n.
(Q2): |(z+𝓔)∩S_j| is, up to O(1), a sum of at most |𝓔| indicators (at most two for each pair) of probability q_j, so it is O(|𝓔|p_j+log n+1), and |𝓔|/n ≤ Cn^{−3/4}. (Q3): Hoeffding's inequality for Σ_{pairs}([pair in S_j]−q_j)2Re χ_x(g); the mean is q_j(Σ_{x≠0}χ_x(g)+O(n^η)) = O(n^η). (Q4): as (Q1), with I_x = [pair of x assigned to i, pair of m−x assigned to j], of probability q_iq_j up to O(1) exceptions. ∎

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

Put ⟨w⟩ = n^{−1}Σ_{M_0}w = Σ_{big}W_j/n (each element of M_0 is in exactly one big set). Since Σ_{big}p_j = 1+O(δ) and Σ_{l≥3}b_l = 1−β−b_2, 2b_2 = β(1−β), summing (6), (7) with weights b_l gives, for every m ≠ 0,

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
By Brouwer Ψ has a fixed point v. At it 𝓛w = e, i.e. βv_m+H(m) = 1, on M_0; and on 𝓔 βv_m+H(m) ≥ 1, with equality if v_m > 0.

*v_m > 0 on 𝓔.* First, if x ∈ 𝓔 and v_x > 0, then βv_x = 1−H(x) ≤ 1−Σ_{j big}h_j(x) = β+O(θ+δ) by (8), so

  v_x ≤ 1+O(θ+δ) for all x ∈ 𝓔. (10)

Suppose now m ∈ 𝓔 and v_m = 0. Then H(m) ≥ 1. The big j contribute (1−β)+O(θ+δ) to H(m), by (8).

Case 1: m ∈ S_i, i small. Let S_i⁺ = {x ∈ S_i : v_x > 0}; it does not contain ±m. No l-fold sum, l ≤ R, of elements of S_i⁺ equals m: if m = ±x_r is not real, equality would give a relation Σλ_ix_i ∈ Λ with λ_r = ±1 and Σ|λ_i| ≤ R+1 ≤ 2R, contradicting (5);
if m = r_i is real, all the λ's must vanish by (5), and since r_i ∉ S_i⁺ the sum is 0 ≠ m. So V_iν_i^{*l}(m) = 0 for l ≤ R, and (9) holds for i; by (a) it also holds for the other small j. So H(m) ≤ (1−β)+O(θ+δ+R^{−1/2}) < 1 for R, then n large. Contradiction.

Case 2: m is in no small set. By (a), (9) holds for all small j except one, i. By (10), V_iν_i ≤ 1+O(θ+δ), hence V_iν_i^{*l}(m) ≤ 1+O(θ+δ) for all l ≥ 1. For l = 2 we need a little more. By (b) V_iν_i^{*2}(m) is 0 or

  2V_iν_i(x)ν_i(y) with x ≠ y, or V_iν_i(x)² (x = y), where m = x+y.

If x ≠ y, then y ≠ −x as m ≠ 0, and x, y are not both real; say x is not real. Then x, −x, y are different, 2ν_i(x)+ν_i(y) ≤ 1, so min(ν_i(x),ν_i(y)) ≤ 1/3 and the value is at most (2/3)(1+O(θ+δ)). If x = y, x is not real, ν_i(x) ≤ ½, and the value is at most ½(1+O(θ+δ)).
So h_i(m) ≤ (1−β) − b_2/3 + O(θ+δ), and

  H(m) ≤ 2(1−β) − β(1−β)/6 + O(θ+δ+R^{−1/2}).

Now 1−2(1−β)+β(1−β)/6 = 2β−1+β(1−β)/6 is increasing in β on [½,1) and equals 1/24 at β = ½. So H(m) < 1 for R, then n large. Contradiction.

This fixes R (depending on k, s). So v > 0 everywhere and (3) holds. By 3.2, V_j = a_j+W_j+O(δa_j) for big j, |W_j| ≤ θa_j, and V_j ≤ 2n^η for small j. For given ε we take R, then n so large that |V_j−a_j| ≤ εn. If all a_j ≥ cn, there are no small sets, the terms R^{−1/2} do not occur,
δ_n = K√(log n/n), and the argument works with θ = 18C_1δ_n; then |v_m−1| ≤ θ, V_j = a_j(1+O(θ)), and by (Q3) |φ_j(g)| ≤ V_j^{−1}(K√(n log n)+θa_j) = O(√(log n/n)). ∎

## 4. Theorem 3

Let N = d+1. At most one odd a_j: G = Z_N, s = 0; there are 0 or 1 odd a_j according to the parity of N, so this is ≤ ρ(G). Proposition 5 and Lemma 1 give N points for d ≥ D(k).
Two odd a_j, say a_1, a_2: N is odd; take G = Z_{N−1}, sizes a_1−1, a_2, a_3,… (one odd). Proposition 5 with ε = 1/(4k) gives (3) with 2^{−β}ΣV_j ≤ 2^{−1/2}(n+n/4) < n, and Lemma 4 with i = 1 gives the N-th point. ∎

*Remark.* In the same way, for fixed k, the parity condition can be replaced by: 2^s divides N and at most 2^s−1 of the a_j are odd (large d; G = Z_2^s×Z_{N/2^s}).

## 5. Theorem 4

Fix c > 0. The assumption gives k ≤ 1/c, so k takes finitely many values and we fix it, k ≥ 2 (k = 1 is trivial). Fix s with 2^s−1 ≥ k. Let N = d+1, n the least multiple of 2^s with n ≥ N, f = n−N < 2^s, G = Z_2^s×Z_{n/2^s}, so ρ(G) ≥ 2^s−1 ≥ k. Let a_1' = a_1+f, a_j' = a_j for j ≥ 2; Σa_j' = n−1. In this section C denotes constants depending only on c (k and s are bounded in terms of c),
and λ_n = √(log n/n). For large n Proposition 5, with a_j' ≥ (c/2)n, gives S_j, v. Put p_j = a_j'/n, q_j = V_j/n = p_j(1+O(λ_n)); Σp_j = 1−1/n; c/2 ≤ p_j ≤ 1−c/2.
Matrices are indexed by G or by a set P ⊂ G of N elements; D = G∖P = {g_1,…,g_f}. Let Φ_j(g,h) = φ_j(g−h). Norms: ‖·‖_op, ‖·‖_2 (vectors), ‖·‖_HS. "off X" is X with the diagonal replaced by 0. 𝒮_0 is the space of real symmetric N×N matrices with zero diagonal, with ‖·‖_HS.
We use ‖X∘Y‖_op ≤ (max row norm of X)(max column norm of Y) for the entrywise product ∘, and ‖X∘Y‖_HS ≤ max|X_{gh}|·‖Y‖_HS.

If f = 0, Lemma 1 gives the claim. The idea for f > 0: delete the f points of D from the solution for n, remove f dimensions from coordinate 1 so that the error is small in the Hilbert–Schmidt norm, and correct the error by an implicit function argument.

### 5.1 Approximate solution

> **Lemma 6.** For large n there are positive semidefinite N×N matrices B_j with diagonal 1 and rank B_j ≤ a_j such that with E_j = off(B_j−Φ_j|_P) and ε = C log n/√n:
> (H1) ‖B_j‖_op ≤ C, ‖Σ_jq_jB_j − I + J/n‖_op ≤ ε (J = all ones matrix);
> (H2) |B_j(g,h)| ≤ ε for g ≠ h; (H3) every row of E_j has 2-norm ≤ ε;
> (H4) the matrix F_0 with F_0(g,h) = Σ_jq_j(1−B_j(g,h))^β − 1 (g ≠ h), zero diagonal, has ‖F_0‖_HS ≤ ε.

*Proof.* Let P_j be the orthogonal projection of R^G onto the span of the characters in S_j: P_j(g,h) = n^{−1}Σ_{S_j}χ_m(g−h), P_j(g,g) = p_j, |P_j(g,h)| ≤ Cλ_n for g ≠ h by (Q3). ΣP_j = I−J/n. Let R_P, R_D be the restrictions R^G → R^P, R^D. A_j = R_PP_jR_P^T, ΣA_j = I−J/n on R^P.

*Rank reduction.* Let w_{j,i} = R_PP_jδ_{g_i} (i ≤ f), W_j their span. Since R_P^TR_P = I−R_D^TR_D and P_j² = P_j:
A_j² = A_j−Σ_iw_{j,i}w_{j,i}^T; A_jw_{j,i} = w_{j,i}−Σ_lP_j(g_l,g_i)w_{j,l}; ⟨w_{j,i},w_{j,l}⟩ = P_j(g_i,g_l)−Σ_rP_j(g_i,g_r)P_j(g_r,g_l) = p_j(1−p_j)δ_{il}+O(λ_n).
So W_j is A_j-invariant, of dimension f, and A_j|_{W_j} = (1−p_j)Id+O(λ_n) is invertible. For x in the range of A_j orthogonal to W_j, A_jx is again such a vector and A_j²x = A_jx, hence A_jx = x. So A_j = Q_j+G_j, Q_j an orthogonal projection of rank ≤ a_j'−f, and
G_j = Σ_{i,l}γ^j_{il}w_{j,i}w_{j,l}^T, γ^j_{il} = δ_{il}/p_j+O(λ_n).
Further Σ_jw_{j,i} = R_P(I−J/n)δ_{g_i} = −n^{−1}1, a vector of norm ≤ n^{−1/2}. Substituting w_{1,i} = −Σ_{j≥2}w_{j,i}+O(n^{−1/2}) we get in operator norm

  Σ_jG_j = Σ_iΣ_{j,l≥2}Θ_{jl}w_{j,i}w_{l,i}^T+O(λ_n), Θ_{jl} = δ_{jl}/p_j+1/p_1.

Θ is positive definite, of bounded norm. Put y_{j,i} = Σ_{l≥2}(Θ^{1/2})_{jl}w_{l,i} for j ≥ 2, and A_1'' = Q_1, A_j'' = Q_j+Σ_iy_{j,i}y_{j,i}^T for j ≥ 2. Then rank A_1'' ≤ a_1'−f = a_1, rank A_j'' ≤ a_j, A_j'' ≥ 0, ‖A_j''‖_op ≤ C, and Σ_{j≥2,i}y_{j,i}y_{j,i}^T is the main term above. So

  Δ := Σ_j(A_j''−A_j) has rank ≤ C and ‖Δ‖_op ≤ Cλ_n, hence ‖Δ‖_HS ≤ Cλ_n. (11)

Each A_j''−A_j is a sum of ≤ C terms γww'^T, |γ| ≤ C, where w, w' are vectors w_{l,i}: norm ≤ 1, entries O(λ_n) (they are P_l(h,g_i), h ≠ g_i).

*Weights.* Let 𝒵 = Σ_m(√v_m−1)·(projection onto χ_m) (m ≠ 0) on R^G; ‖𝒵‖_op ≤ Cλ_n, its entries are ≤ Cλ_n in absolute value, and Φ_j = q_j^{−1}(I+𝒵)P_j(I+𝒵) (both sides have eigenvalue nν_j(m) = v_m/q_j on χ_m, m ∈ S_j, and 0 otherwise). Let X = R_P𝒵R_P^T. Since R_P(I+𝒵) = (I+X)R_P+(R_P𝒵R_D^T)R_D,

  q_jΦ_j|_P = (I+X)A_j(I+X)+Y_j, (12)

where Y_j is a sum of ≤ C terms κzz'^T, |κ| ≤ C, in which at least one factor is a column of R_P𝒵R_D^T (norm ≤ Cλ_n, entries O(λ_n)), the other factor being such a column or a vector (I+X)R_PP_jδ_{g_i} (norm ≤ C, entries O(λ_n), because the rows of X have norm ≤ Cλ_n). Hence ‖Y_j‖_HS ≤ Cλ_n, all rows have norm ≤ Cλ_n, all entries are O(λ_n²).
Define B_j⁰ = q_j^{−1}(I+X)A_j''(I+X). It is positive semidefinite of rank ≤ a_j. By (12) B_j⁰−Φ_j|_P = q_j^{−1}[(I+X)(A_j''−A_j)(I+X)−Y_j]; by the remarks on w, X, Y_j this matrix has HS norm ≤ C, rows of norm ≤ Cλ_n, entries O(λ_n²) (the vectors (I+X)w have norm ≤ C and entries O(λ_n)). In particular the diagonal of B_j⁰ is 1+O(λ_n²).
Let B_j(g,h) = B_j⁰(g,h)/(B_j⁰(g,g)B_j⁰(h,h))^{1/2}. Since ‖B_j⁰‖_op ≤ C, this changes B_j⁰ by at most Cλ_n² in operator norm, rows by at most Cλ_n², and in HS norm by at most Cλ_n²√n = C log n/√n (it multiplies the entry (g,h) by (1+s_g)(1+s_h), |s_g| ≤ Cλ_n², and the rows of B_j⁰ are bounded).

(H1): Σq_jB_j⁰ = (I+X)(I−J/n+Δ)(I+X) = I−J/n+O(λ_n). (H2), (H3): shown above, with |φ_j(g)| ≤ Cλ_n. (H4): for g ≠ h, (3) says Σ_jq_j(1−Φ_j(g,h))^β = 1 (see (2) and the proof of Lemma 1). Since x ↦ (1−x)^β is smooth near 0 with derivative −β at 0, F_0(g,h) = −βΣ_jq_jE_j(g,h)+O(λ_nΣ_j|E_j(g,h)|).
The last term has HS norm ≤ Cλ_nΣ‖E_j‖_HS ≤ Cλ_n. By (12) Σ_jq_j(B_j⁰−Φ_j|_P) = (I+X)Δ(I+X)−ΣY_j has HS norm ≤ Cλ_n by (11), and the normalisation adds C log n/√n. ∎

### 5.2 Correction

Write B_j = U_jU_j^T, U_j an N×a_j matrix. For T ∈ 𝒮_0 with small norm and t ∈ R^k small, let the rows of (I+T)U_j, divided by their lengths, be the unit vectors e_g^j ∈ R^{a_j}, and x_g^j = (α_j/2)^{1/2}e_g^j, α_j^β = q_j(1+t_j) > 0. Then |x_g^j−x_h^j|² = α_j(1−⟨e_g^j,e_h^j⟩), so the points x_g, g ∈ P, have mutual distances 1 if and only if

  F(T,t) := off[Σ_jq_j(1+t_j)(1−C_j(T))^β − 1] = 0, C_j(T)(g,h) = ⟨e_g^j,e_h^j⟩, C_j(0) = B_j, F(0,0) = F_0.

On 𝒮_0×R^k use the norm |||(T,t)||| = ‖T‖_HS+√n|t|+n|Σq_jt_j|. "o(1)" denotes quantities bounded by a function of n (depending on c only) tending to 0.

> **Lemma 7.** There are a constant C and a linear map 𝓜 : 𝒮_0 → 𝒮_0×R^k with |||𝓜S||| ≤ C‖S‖ and ‖F(𝓜S)−F_0−S‖_HS ≤ (o(1)+C‖S‖)‖S‖ for ‖S‖ ≤ 1/C.

*Theorem 4 follows:* let r = 2‖F_0‖_HS = o(1). The continuous map S ↦ S−F(𝓜S) = −F_0−(F(𝓜S)−F_0−S) sends the ball ‖S‖ ≤ r of 𝒮_0 into itself for large n. By Brouwer it has a fixed point, F(𝓜S) = 0. (If r = 0 nothing is to be done.) This gives N = d+1 points in E^{a_1} ⊕_p … ⊕_p E^{a_k} at mutual distance 1. ∎

*Proof of Lemma 7.* **(i) Linearisation in T.** Let τ_j(g) = (TB_j)(g,g) = Σ_{h≠g}T_{gh}B_j(g,h); ‖τ_j‖_2 ≤ C‖T‖ since rows of B_j have norm ≤ C. The Gram matrix (I+T)B_j(I+T) = B_j+TB_j+B_jT+TB_jT has diagonal 1+2τ_j+(diagonal of TB_jT), and ‖TB_jT‖_HS ≤ C‖T‖². Hence for ‖T‖ ≤ 1/C

  C_j(T) = B_j+δ_jT+Rem, off δ_jT = off(TB_j+B_jT)−[(τ_j(g)+τ_j(h))B_j(g,h)]_{g≠h}, ‖Rem‖_HS ≤ C‖T‖², ‖δ_jT‖_HS ≤ C‖T‖.

(The normalising factors are 1−τ_j(g)+ρ_j(g) with ‖ρ_j‖_2 ≤ C‖T‖²; use that rows of B_j are bounded and |τ_j(g)| ≤ C‖T‖.) Since |B_j(g,h)| ≤ ε and |C_j(T)−B_j| ≤ C‖T‖ entrywise, (1−C_j(T))^β = (1−B_j)^β−β(C_j(T)−B_j)+Rem', ‖Rem'‖_HS ≤ C(ε+‖T‖)‖T‖.
The product terms t_j·[(1−C_j(T))^β−(1−B_j)^β] are ≤ C|t|‖T‖ in HS norm. Finally off(1−B_j)^β = off(J−βΦ_j)+Rem'' with ‖Rem''‖_HS ≤ C√n·ε (rows of B_j∘B_j have norm ≤ Cε, rows of E_j ≤ ε), and |t| ≤ n^{−1/2}|||(T,t)|||. Altogether

  F(T,t)−F_0 = 𝓛_1T+𝓛_2t+Rem*, 𝓛_1T = −βΣ_jq_j off δ_jT, 𝓛_2t = off Σ_jq_jt_j(J−βΦ_j), ‖Rem*‖_HS ≤ C(ε+|||(T,t)|||)·|||(T,t)|||. (13)

So it suffices to find a linear 𝓜 with |||𝓜S||| ≤ C‖S‖ and ‖(𝓛_1,𝓛_2)𝓜S−S‖ ≤ o(1)‖S‖.

**(ii) The operator 𝓛_1.** For g ∈ P let b_j^g ∈ R^P be the vector B_j(g,·) with the entry at g replaced by 0 (1 ≤ j ≤ k), and b_0^g = n^{−1/2}1 with the entry at g replaced by 0; q_0 = 1. For a matrix T with zero diagonal let RT be the matrix with rows (RT)_g = Σ_{j=0}^kq_jb_j^g⟨b_j^g,T_g⟩, T_g the g-th row. By (H1) Σq_j(TB_j+B_jT) = 2T−(TJ+JT)/n+O(ε‖T‖), and off(TJ)/n is
the part j = 0 of (RT)^T up to transposition: (TJ/n)(g,h) = n^{−1}⟨1,T_g⟩ = b_0^g(h)⟨b_0^g,T_g⟩. Therefore

  𝓛_1T = −2β𝖫T+o(1)‖T‖, 𝖫T = T−½(RT+(RT)^T). (14)

R acts row by row through the symmetric matrices R_g = Σ_jq_jb_j^g(b_j^g)^T ≥ 0. *R_g is almost a projection:* ‖R_g²−R_g‖_op = o(1). Indeed, for i, j ≥ 1, by (H3) ⟨b_i^g,b_j^g⟩ = Σ_{h∈G, h≠0}φ_iφ_j(h)+o(1) (the f missing terms are O(λ_n²)), and

  Σ_{h≠0}φ_i(h)φ_j(h) = nΣ_mν_i(m)ν_j(m)−1 = δ_{ij}/q_j−1+o(1), Σ_{h≠0}φ_j(h) = −1; (15)

so ⟨b_0^g,b_j^g⟩ = o(1), |b_0^g|² = 1+o(1). Hence R_g² = Σ_{i,j}q_iq_j⟨b_i^g,b_j^g⟩b_i^g(b_j^g)^T = R_g−z_gz_g^T+o(1), z_g = Σ_{j≥1}q_jb_j^g, and |z_g| = o(1) because z_g is, off the diagonal, the g-th row of Σq_jB_j = I−J/n+O(ε). So ‖R‖ ≤ 1+o(1) and ‖RT‖² = ⟨RT,T⟩+o(1)‖T‖².

**(iii) Lower bound.** Let 𝒞 ⊂ 𝒮_0 be the span of the k matrices off J and off Φ_j|_P, 1 ≤ j ≤ k−1. *If T ∈ 𝒮_0 is orthogonal to 𝒞, then ⟨𝖫T,T⟩ ≥ (½−o(1))‖T‖².*

Let A = RT; its rows are Σ_{j≥0}q_jc_j(g)b_j^g, c_j(g) = ⟨b_j^g,T_g⟩, ‖c_j‖_2 ≤ C‖T‖. We have ⟨𝖫T,T⟩ = ‖T‖²−⟨A,T⟩, and

  ⟨A,A^T⟩ = Σ_{i,j≥0}q_iq_jΣ_{g≠h}c_i(g)c_j(h)b_i^g(h)b_j^h(g) = Σ_{i,j}q_iq_j c_i^TM_{ij}c_j, M_{ij} = off(B_i∘B_j), B_0 := n^{−1/2}J.

*Claim:* M_{ij} = μ_{ij}J/n+o(1) in operator norm, |μ_{ij}| ≤ C. For i, j ≥ 1 replace B by Φ; the error is off(E_i∘B_j+Φ_i∘E_j), of operator norm ≤ Cε. The matrix off(Φ_i∘Φ_j) on all of G is a convolution with eigenvalues Σ_{h≠0}φ_iφ_j(h)χ_m(h) = n(ν_i*ν_j)(m)−1. For m = 0 this is bounded, by (15). For m ≠ 0
(ν_i*ν_j)(m) = (V_iV_j)^{−1}(1+O(λ_n))·|{x ∈ S_i : m−x ∈ S_j}| = (V_iV_j)^{−1}(p_ip_jn+O(√(n log n)))(1+O(λ_n)) = n^{−1}(1+O(λ_n)) by (Q1), (Q4), so the eigenvalue is O(λ_n). Restriction to P×P preserves the claim. For i = 0, j ≥ 1 ‖M_{0j}‖_op ≤ n^{−1/2}·C, and M_{00} = off J/n.

Further, |Σ_gc_j(g)| = |⟨T,off B_j⟩| ≤ |⟨T,off Φ_j⟩|+‖T‖‖E_j‖_HS ≤ |⟨T,off Φ_j⟩|+ε√n‖T‖ for j ≥ 1. The first term is 0 for j < k. For j = k: q_kΦ_k = Σ_{j≤k}q_jΦ_j−Σ_{j<k}q_jΦ_j, and Σ_{j≤k}q_jΦ_j has the entries n^{−1}Σ_{m≠0}v_mχ_m(g−h) = −1/n+n^{−1}Σ_{m≠0}(v_m−1)χ_m(g−h) off the diagonal. The second part has HS norm ≤ (Σ|v_m−1|²)^{1/2} ≤ Cλ_n√n,
and T ⊥ off J. So |⟨T,off Φ_k⟩| ≤ Cλ_n√n‖T‖. Also Σ_gc_0(g) = n^{−1/2}⟨T,J⟩ = 0. Hence n^{−1/2}|Σ_gc_j(g)| = o(1)‖T‖ for all j ≥ 0, and with the claim ⟨A,A^T⟩ = o(1)‖T‖².
Since T is symmetric, ⟨A,T⟩ = ½⟨A+A^T,T⟩ ≤ ½‖A+A^T‖‖T‖ = ½(2‖A‖²+2⟨A,A^T⟩)^{1/2}‖T‖. With ‖A‖² = ⟨A,T⟩+o(1)‖T‖² and a = ‖A‖/‖T‖ this reads a² ≤ (a²/2+o(1))^{1/2}+o(1), so a² ≤ ½+o(1), and ⟨A,T⟩ ≤ (½+o(1))‖T‖². ∎(iii)

**(iv) The remaining directions.** By (15) (deleting f rows and columns changes these numbers by o(1)) the Gram matrix of off J/n, off Φ_j/√n (1 ≤ j < k) in HS inner product is diag(1,Γ)+o(1), Γ = (δ_{ij}/q_j−1)_{i,j<k}. For x ∈ R^{k−1}, x^TΓx = Σx_j²/q_j−(Σx_j)² ≥ (1−Σ_{j<k}q_j)Σx_j²/q_j ≥ (q_k−o(1))|x|² ≥ (c/3)|x|². So every
S' ∈ 𝒞 is S' = κ off J+Σ_{j<k}c_j off Φ_j with n|κ|+√n|c| ≤ C‖S'‖, coefficients depending linearly on S'. Put t_j = −c_j/(βq_j)+μ (j < k), t_k = μ, with μ chosen so that Σ_jq_jt_j = κ; then |μ| ≤ C(|c|+|κ|), √n|t|+n|Σq_jt_j| ≤ C‖S'‖, and
𝓛_2t = κ off J+Σ_{j<k}c_j off Φ_j−βμ off Σ_jq_jΦ_j = S'+o(1)‖S'‖, since ‖off Σq_jΦ_j‖_HS ≤ 1+Cλ_n√n by (iii), and |μ| ≤ Cn^{−1/2}‖S'‖.

**(v) The map 𝓜.** Let Π be the orthogonal projection of 𝒮_0 onto 𝒞^⊥. By (iii) the symmetric operator Π𝖫Π on 𝒞^⊥ is ≥ ¼ for large n, so for S ∈ 𝒮_0 there is a unique T ∈ 𝒞^⊥ with −2βΠ𝖫T = ΠS, ‖T‖ ≤ 4‖S‖ (2β ≥ 1). Then S' := S+2β𝖫T ∈ 𝒞, ‖S'‖ ≤ C‖S‖. Take t from (iv) for S' and 𝓜S = (T,t). By (14) and (iv) 𝓛_1T+𝓛_2t = −2β𝖫T+S'+o(1)‖S‖ = S+o(1)‖S‖. ∎

## 6. Theorem 5

Let N = d+1 be large. If at most two of a_1, a_2, a_3 are odd, use Theorem 3. Let all three be odd; then N is even.

*N ≡ 0 mod 4.* G = Z_2×Z_{N/2} has ρ(G) = 3. Proposition 5 (s = 1) and Lemma 1.

*N ≡ 2 mod 4, min a_j ≥ 0.02d.* Theorem 4 with c = 0.02.

*N ≡ 2 mod 4, min a_j < 0.02d.* Let a_3 be the largest; a_3 ≥ 0.49d. Let n = N−2 ≡ 0 mod 4, G = Z_2×Z_{n/2}, sizes a_1, a_2, a_3−2 (all odd, sum n−1, ρ(G) = 3). Proposition 5 with ε = 10^{−3} gives n points x_g in E^{a_1} ⊕_p E^{a_2} ⊕_p E^{a_3−2}. In E^{a_3} = E^{a_3−2} ⊕ R² add the two points with coordinates 0 in E^{a_1}, E^{a_2}
and (0; ±½, ζ) in E^{a_3}, ζ ≥ 0. Their distance is 1. The p-th power of their distances to every x_g is, with P = V_3/n,

  2^{−β}(V_1+V_2)/n + (P^{1/β}/2+¼+ζ²)^β,

continuous and increasing to ∞ in ζ. It remains to see that it is < 1 at ζ = 0. For large n P ≥ 0.48 and (V_1+V_2)/n ≤ 1−P+3ε. The function u(P) = 2^{−β}(1−P)+(P^{1/β}/2+¼)^β is nonincreasing: u' = −2^{−β}+½P^{1/β−1}(P^{1/β}/2+¼)^{β−1} ≤ −2^{−β}+½·2^{1−β} = 0. And

  2^{−β}·0.52+(0.48^{1/β}/2+¼)^β ≤ 0.98 for ½ ≤ β ≤ 1 (20)

(interval arithmetic, `check_constants.py`; the maximum found is about 0.972). So the value at ζ = 0 is ≤ 0.98+0.003 < 1. ∎

## 7. Computation 6 (p = 1, three summands)

> **Computation 6.** E^{a_1} ⊕_1 E^{a_2} ⊕_1 E^{a_3} contains d+1 equidistant points for all a_1 ≤ a_2 ≤ a_3 with d ≤ 57, and for all with d ≤ 72 except possibly these 15 triples: (15,23,23), (17,21,23), (19,19,23), (19,21,21) (d = 61); (15,25,25), (17,23,25), (19,21,25), (19,23,23), (21,21,23) (d = 65); (15,27,27), (17,25,27), (19,25,25), (21,21,27), (21,23,25), (23,23,23) (d = 69).

`certify_triples.py 72` (log `certify_triples.log`; ball arithmetic, python-flint, 128 bits). For p = 1 the square of the j-th distance is A_j(g) = Σ_{m∈S_j}t_m(1−Re χ_m(g)), t_m = t_{−m} (for S_j as in section 1, the coordinate vector of g having squared norm Σt_m/2). The script takes a random
partition of the characters of the group G of the proof (Z_N; Z_{N−1} for two odd entries; Z_2×Z_{N/2} for three odd entries and 4 | N; Z_2×Z_{(N−2)/2} for three odd entries and N ≡ 2 mod 4), solves the square system Σ_jA_j(g)^{1/2} = 1 (one g ≠ 0 from each pair ±g, one unknown t_m for each pair ±m)
in floating point, and proves with the Krawczyk test that a small box around the solution contains an exact solution with all t_m > 0. It then checks rigorously the strict inequality for the extra point (Lemma 4) or the extra two points at distance 1 (section 6). In this way 10541 of the 10578 triples with d ≤ 72 are certified, among them (1,1,1), (1,1,2), (2,2,2), (1,2,3).
In the other 37 cases (all odd, N ≡ 2 mod 4, nearly balanced) the two extra points did not fit for the partitions tried. For those with d ≤ 57 `certify_general.py` (arguments `49` and `57 50`; log `certify_general.log`) proves the claim without symmetry: N points in R^d, the N(N−1)/2 distance equations, as many variables chosen by a pivoted QR factorisation, the others fixed at doubles, Krawczyk test (22 triples; the others of these were certified by the first method with another random partition).
This is a check for each triple and not a uniform argument.

## 8. Literature (searched 22 December 2026)

arXiv, web, Zenodo, OpenAlex, Crossref, zbMATH Open and hexagonmath.org, for Petty's conjecture, equilateral/equidistant sets in direct sums, l_1 and l_p sums of Euclidean spaces, Karasev, Kusner. We found no paper that settles l_1 or l_p sums (1 ≤ p < 2) of k Euclidean spaces.
Related: Lin arXiv:1811.04783 (l_1 sums, partial results); Swanepoel's survey arXiv:1702.00066; K. Yang arXiv:2610.39967 and L. Chalmers, Zenodo 23683864 (dimension 5); L. Chalmers, Zenodo 23565543 (subspaces of L_p, 2 ≤ p ≤ 4); arXiv:2009.12512 (few-distance sets in l_p products, upper bounds); arXiv:2612.20038 (Kusner's conjecture for p = 1).
Not searched: MathSciNet, Google Scholar; for hexagonmath.org only the beginning of the hit list was read this time. Priority is provisional.

## 9. Steps most likely to be wrong

1. Lemma 3 (the estimate f_j(m) ≤ 1−β where the weight vanishes). It carries Theorems 1 and 2. It is three lines; the point to check is the inversion φ_j = 1−(1−ĝ_j)^{1/β}, with nonnegative coefficients c_l, l ≥ 2, and that the maximum of f_j is attained at a character where Σf_i = 1.
2. Section 3: the order of choice of R and n, and the treatment of the exceptional set 𝓔 (cases 1 and 2 at the end of 3.4). At p = 1 the margin in case 2 is only 1/24, and it comes only from the term l = 2.
3. Section 5: Lemma 6, (H4) (the error must be small in the Hilbert–Schmidt norm, not only entrywise), and the lower bound in 5.2(iii).

Theorem 1 does not depend on sections 3–7. Theorem 5 depends on Theorems 3, 4 and the interval check (20).

## 10. Checks

- `check_float.py` (floating point, evidence only): builds the points of Theorems 1 and 2 and measures all distances: 1036 cases (a ≤ 14, a ≤ b ≤ 25, p = 1, 1.2, 1.5, 1.9) and (28,40), (29,39), (45,46), (31,113), (3,200) for p = 1; 260 cases with k = 3, p = 4/3, 1.6; largest error 1.1·10^{−8} (the stopping tolerance of the slow iteration). For p = 1, k = 3
  one random partition for each of 308 triples: solved in all cases.
- `check_constants.py` (interval arithmetic): inequality (20). Part of the proof of Theorem 5.
- `check_coercive.py` (floating point, evidence only): smallest eigenvalue of 𝖫 on 𝒞^⊥ (5.2(iii)) for k = 3, n = 21, 61, 201, 401, 801: 0.19, 0.25, 0.35, 0.38, 0.41: positive and increasing, consistent with a lower limit ≥ ½.
- `certify_triples.py`, `certify_general.py`: section 7.
- Not tested numerically: Theorems 3 and 4 as such (the bounds are beyond computation), in particular the small sets of 3.1.

## 11. What is missing for the full statement, and dead ends

- *Three summands:* an explicit D_3 small enough for a finite computation. The losses are in Bernstein's inequality and in the constants of sections 3 and 5; we did not try to optimise them.
- *k ≥ 4, many odd a_j, some of them small:* the group method needs as many real characters as there are odd a_j, that is 2^s | N or a neighbouring multiple with few points added. The correction of section 5 needs all a_j of order d, because the change made in a coordinate of dimension a_j has relative size about a_j^{−1/2}.
- *Uniformity in k at p = 1:* where a weight vanishes each summand can contribute up to about ½, so the argument of Theorem 2 stops at k(1−p/2) ≤ 1.
- A matrix version of Lemma 2 (semidefinite complementarity, no group) would remove the parity condition, but the analogue of Lemma 3 is false there: it uses that all points have the same total weight in each coordinate.
- Adding one summand at a time to an equilateral set of the sum of the others was not carried out: the solutions of Lemma 1 have fixed radii, and we found no free parameter that survives for unbalanced sizes.

---

## Remarks added after the review

An independent AI referee rederived every step and reports ([report](../pettysum-l1-review/REPORT.md)): Theorem 1
(p < 2; p ≥ 2; p = ∞) correct; Theorem 2 correct; Theorems 3–5 correct (every step of Sections 3–6 rederived by hand, no
gap); Computation 6 correct in method, scripts read in full and partly rerun. This is not human peer review.

1. **Flagged steps.** Lemma 3 is complete, including where the maximum is attained; the Brouwer map of Lemma 2 is
   continuous at V_j = 0; the partition parity, a_j = 1, empty S_j and two odd entries all work. In Section 3 the
   constant C₁ does not depend on R, and the margin 1/24 is a fixed number that R is chosen against. (H4) holds. In
   5.2(iii) the proof needs only a positive lower bound independent of n, and the limit ½ is also proved; an exact
   block reduction gives smallest eigenvalues 0.411 (n = 801), 0.472 (10⁴), 0.496 (10⁶).
2. **Numerics (referee's code).** 246 cases of (a, b, p), some with k ≥ 3; the largest |distance − 1| is 1.3·10⁻¹⁵.
   Agreement with [pettysum](../pettysum/PROOF.md) at p = 1 by a disjoint method.
3. **Documentation fix for Computation 6.** The triples (9,9,11) and (11,21,21) fail in `certify_triples.log` and are
   absent from `certify_general.log`, because `certify_general.py` silently skips triples that the first method
   certifies on a second try. The referee certified both; the script should log them.
4. **Suggestion.** Newton's method started from the Lemma 6 configuration reached d+1 points for 4 of the 15 open
   triples (floating point only); the same start could feed the Krawczyk test.
5. **Priority.** Neither Theorem 1 (p < 2, or p > 4) nor Theorem 2 was found in the literature. A. Lin
   (arXiv:1811.04783), p = 1 only, proves a = 1; a = b; b ≡ 0, 1, a mod (a+1); b ≥ a² + a; a ≤ 27 and some further
   pairs; the first pairs open there are (28,40) and (29,39). L. Chalmers (Zenodo 23565543) contains 2 ≤ p ≤ 4.
   Not searched: MathSciNet, Google Scholar; one preprint page was blocked.
