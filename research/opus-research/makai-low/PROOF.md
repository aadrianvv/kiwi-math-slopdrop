# Antipodal simplices, continued: the strict conjecture fails too; mixed families in R³; growth rates

AI-generated research draft. It has not been peer reviewed.

## Source questions

Makai–Martini 1993 (also Bárány–Soltan; Question 1 of https://www.cas.mcmaster.ca/~deza/fic2013b.pdf; arXiv:2103.13182, pp. 8–9): a k-antipodal family of
k-simplices in R^d has at most 2^{d−k} members. [../makai/PROOF.md](../makai/PROOF.md) disproves this for k ≥ 2, d ≥ k+4. Definitions (arXiv:2103.13182, p. 9): for i ≠ j there are
different parallel supporting hyperplanes H′, H″ of P = conv(∪ s_l) with s_i ⊂ H′, s_j ⊂ H″ (*k-antipodal*), or with s_i = P∩H′, s_j = P∩H″ (*strictly k-antipodal*);
the simplices together span R^d affinely.

**What is printed about the strict notion.** arXiv:2103.13182 states the bound 2^{d−k} for k-antipodal families only; it therefore was also a conjectured bound for strictly
k-antipodal ones, which are k-antipodal. No separate strict conjecture for general k is stated there. Known: for (k,d) = (1,3) the strict maximum is 3 (Theorem 4.1), and
2^{d−k−1}+1 strictly antipodal k-simplices exist (p. 9, from Gerencsér–Harangi).

Notation: t = d−k is the codimension; N(k,t) and N_s(k,t) are the largest sizes of a k-antipodal and of a strictly k-antipodal family of k-simplices in R^{k+t}.
A *mixed family* consists of compact convex sets of possibly different dimensions; its weight is W = Σ 2^{−codim}.

## Verdicts

* **(A) Codimension three: PARTIAL.** Every antipodal mixed family in R³ has W ≤ 1 (Theorem 1), so the mechanism of ../makai gives nothing from R³. This does **not** decide whether
  N(k,3) = 8; see the end of Section 1. New: N(k,t) is bounded by a function of t alone (Theorem 5).
* **(B) Segments: NOT SOLVED.** New: eight *strictly* antipodal segments exist in R⁴ (Theorem 4), so N_s(1,3) ≥ 8 = 2³, while N_s(1,2) = 3 < 2².
* **(C) Strict version: SOLVED (disproved).** N_s(k,t) > 2^t for all k ≥ 21, t ≥ 36, and N_s(k,t)/2^t is unbounded (Theorems 2, 3).
* **(D) Constants: PARTIAL.** R⁴ is the first dimension with a mixed family of weight > 1 (Theorem 1 and ../makai). The rate L = lim_t (sup_k N(k,t))^{1/t} exists in [2,∞] and L ≥ 2.04747…, also for
  strict families (Theorem 6); the products in ../makai give 2·(17/16)^{1/4} = 2.0305….

**Not claimed.** Nothing is claimed about N(k,3) beyond 8 ≤ N(k,3) < ∞, about N(1,t) for t ≥ 3 beyond the trivial bounds, about strict families for k ≤ 20, or about the optimality of any constant.
Numerical remarks are in [STATUS.md](STATUS.md) and prove nothing.

---

## 1. Mixed families in R³ (Parts A, D)

**Theorem 1.** Let n ≤ 3 and let 𝒜 be a finite antipodal family of nonempty compact convex sets in R^n. Then Σ_{A∈𝒜} 2^{−(n−dim A)} ≤ 1.

Antipodal families of convex sets are as in ../makai/PROOF.md, Section 0: for i ≠ j a linear functional f_ij is constant on A_i and on A_j, with f_ij(A_i) < f_ij(A_j), and lies between these values on all members.

Cited results, for finite sets of points or segments (antipodal always in the non-strict sense):
* (DG) Danzer–Grünbaum: an antipodal point set in R^n has at most 2^n points, with equality only for the vertices of a parallelepiped.
* (T) arXiv:2103.13182, Theorem 4.1: antipodal segments spanning R³ are at most 4; four of them lie on four parallel edges of a parallelepiped, or on two parallel edges of a facet and two
  parallel edges of the opposite facet not parallel to the first two.
* (S6) Schürmann–Swanepoel, arXiv:math/0506240, Theorem 5: an antipodal set of 6 points in R³ is contained in two parallel planes, three points in each.
* (S7) ibid., Theorem 6: an antipodal set of 7 points in R³ is, up to an affine map, the vertex set of a cube with two adjacent vertices replaced by one point of the edge joining them.

**Proof.** A single set has weight ≤ 1. Let |𝒜| ≥ 2. Then no member has dimension n, as a functional constant on it would be constant.

*Members of dimension n−1.* Let dim A_1 = n−1. Up to a factor the only functional constant on A_1 is one g, with g(A_1) = 0. If f_{1j} is a positive multiple of g then g ≥ 0 on all members, so all
f_{1j} are positive multiples of the same one of ±g, and every other member lies in the one hyperplane H′ where that functional is maximal. For two others A_i, A_l the functional
f_il takes different values on A_i, A_l ⊂ H′, so it is not constant on H′; hence the others form an antipodal family in H′ ≅ R^{n−1}, and W ≤ 1/2 + W′/2 with W′ their weight in H′.

*n = 1:* two points at most, or one interval. *n = 2:* if a segment occurs, W ≤ 1/2 + 1/2; if not, (DG) gives W ≤ 4/4.

*n = 3:* If a two-dimensional member occurs, W ≤ 1/2+1/2 by the case n = 2. So let there be s nondegenerate segments and p points; we must show p+2s ≤ 8. Suppose p+2s ≥ 9.
By (T), and by the case n = 2 if the segments lie in a plane, s ≤ 4. Deleting points we may assume p = 9−2s, so (s,p) is one of (0,9), (1,7), (2,5), (3,3), (4,1).
Selecting one point in each member always gives an antipodal point set.

(0,9) contradicts (DG).

(1,7). For every a in the segment, a and the seven points q_1,…,q_7 are the vertices of a parallelepiped by (DG). Every vertex of a parallelepiped is u+v−w for three other vertices u, v, w. So a lies in
the finite set {u+v−w : u,v,w ∈ {q_i}}, although a varies in a segment. Contradiction.

(2,5). Let A, B be the segments. For a ∈ A, b ∈ B apply (S7) to S = {q_1,…,q_5,a,b}: S = T ∪ {e}, where T is the vertex set of a parallelepiped without two adjacent vertices. With the missing vertices 000 and 001,
T = {010,011,100,101,110,111}, and 010 = 011+110−111, 011 = 010+111−110, 100 = 101+110−111, 101 = 100+111−110, 110 = 111+100−101, 111 = 110+101−100. So each x ∈ T is u+v−w with u,v,w ∈ T∖{x}.
At least one of a, b is in T. If a ∈ T, then a ∈ Φ(b) = {u+v−w : u,v,w ∈ {q_1,…,q_5,b}}, a set of at most 6³ = 216 points; if b ∈ T, then b ∈ Φ(a), likewise. Take 433 points in each of A and B.
Of the 433² pairs at most 433·216 satisfy a ∈ Φ(b) and at most 433·216 satisfy b ∈ Φ(a), together 433·432 < 433². Contradiction.

(3,3). Let A_1, A_2, A_3 be the segments and q_1, q_2, q_3 the points. For every (a_1,a_2,a_3) ∈ A_1×A_2×A_3, (S6) splits the six points into two triples in parallel planes. A triple of antipodal points is
never collinear (the middle one could not be extreme), so the planes are determined by the triples. For each of the ten splittings the set of (a_1,a_2,a_3) for which it works is closed.
So one of them has interior, and after shortening the segments one fixed splitting works for all choices.
 *Splitting {a_1,a_2,a_3 | q_1,q_2,q_3}.* Keep a_2, a_3 fixed and move a_1: it stays in the plane through a_2 parallel to aff(q_1,q_2,q_3). The same holds for a_2, a_3. So the three segments lie in one plane, where their
weight is 3/2 > 1, contradicting the case n = 2.
 *Splitting {a_1,a_2,q_1 | a_3,q_2,q_3}* (all others are like this after renumbering). For fixed a_1, a_2 the plane aff(a_3,q_2,q_3) has a fixed direction and contains the line q_2q_3, so it is one plane G containing A_3; as G is
spanned by A_3 ∪ {q_2,q_3}, it does not depend on a_1, a_2. Hence aff(a_1,a_2,q_1) is always the plane through q_1 parallel to G. It contains A_1, A_2 and q_1, whose weight in it is 1/2+1/2+1/4 > 1. Contradiction.

(4,1). Let q be the point. In the first case of (T) the segments are parallel, say to e_3. The functionals of all pairs containing a segment annihilate e_3; all pairs contain one. Projecting along e_3 gives five
different pairwise antipodal points in R², contradicting (DG).
In the second case apply an affine map so that A_1 ⊂ {y=0, z=0}, A_2 ⊂ {y=1, z=0}, A_3 = {x=0, z=1, y_1 ≤ y ≤ y_2} with y_1 < y_2, A_4 ⊂ {x=1, z=1}. The functional of (A_1,A_3) annihilates e_1 and e_2, so it is ±z and
0 ≤ z_q ≤ 1. The map z → 1−z, x ↔ y exchanges the pairs {A_1,A_2} and {A_3,A_4}, so we may assume z_q < 1. Let f = by+cz be the functional of (A_1,q), zero on A_1, maximal at q, with M = f(q) = by_q+cz_q > 0. The
values on A_2 and A_3 give 0 ≤ b ≤ M and by+c ≤ M for y_1 ≤ y ≤ y_2. If b = 0, then cz_q > 0 and c ≤ cz_q, so z_q ≥ 1, excluded. So let b = 1. Then
 c(1−z_q) ≤ y_q−y_2 and 1−y_q ≤ cz_q.
Multiply the first by z_q ≥ 0 and the second by 1−z_q > 0: (1−y_q)(1−z_q) ≤ z_q(y_q−y_2), that is, y_q ≥ 1−z_q(1−y_2). The reflection y → 1−y exchanges A_1 and A_2 and replaces [y_1,y_2] by [1−y_2,1−y_1]; the same
argument gives 1−y_q ≥ 1−z_q y_1. Adding, 1 ≥ 2−z_q(1−(y_2−y_1)), so 1 ≤ z_q(1−(y_2−y_1)) < 1. Contradiction. ∎

**What this does not give.** For a k-antipodal family in R^{k+3} with direction spaces V_i, all functionals f_ij lie in U = ΣV_i^⊥, and dividing by U^⊥ = ∩V_i one gets an equivalent family of sets of
dimension dim U − 3 in R^{dim U}. Only if dim U = 3 is this a family in R³ (of points). In general dim U > 3: the eight segments of Theorem 4 have codimension three and dim U = 4. So Theorem 1 does not imply N(k,3) ≤ 8,
and no reduction of that kind was found.

---

## 2. Two lemmas on strict families (Part C)

A *frame* is a pair (p,V) of a point and a linear subspace. A family of frames (p_l,V_l), l ∈ Λ, in R^n is called *antipodal* (*strictly antipodal*) if for all l ≠ m there is a linear f with f = 0 on V_l+V_m and
f(p_l) < f(p_m), such that all other p's satisfy f(p_l) ≤ f(p) ≤ f(p_m) (respectively f(p_l) < f(p) < f(p_m)).

**(2.1)** Strictly antipodal frames with dim V_l = k give strictly k-antipodal k-simplices: put s_l = conv{p_l, p_l+ρv : v in a basis of V_l}. Only finitely many strict inequalities are involved, so for small ρ > 0 each f is
constant on s_l and s_m and strictly between these values on the other simplices. A point of P where f attains its minimum is a convex combination of points of the simplices where f is minimal, all in s_l; so
P ∩ {f = min} = s_l, and similarly for s_m. Moving the p_l slightly keeps strictness (f still vanishes on V_l+V_m), so if there are at least n+1 frames we may assume that the simplices span R^n.

**Lemma 1 (one extra dimension).** Let (p_1,V_1),…,(p_M,V_M) be antipodal frames in R^n, M ≥ 2. Suppose that for all i < j there are affine functions f, g on R^n, constant along V_i+V_j, with
f(p_j) = 0 ≤ f(p_l) ≤ 1 = f(p_i) for all l, and g(p_l) > g(p_j) for every l ≠ j with f(p_l) = 0. Then there are points q_l ∈ R^{n+1} such that the frames (q_l, V_l×{0}) are strictly antipodal.

*Proof.* (The device is that of Gerencsér–Harangi, arXiv:1709.03411, for acute sets.) Let c be the centroid of the p_l; as f takes the values 0 and 1, φ = f(c) ∈ (0,1) for each of the finitely many f. Put b_l = θκ^l with 0 < θ, κ < 1, and
 q_l = (p_l + b_l²(c−p_l), b_l).
Write g(p−p′) for g(p)−g(p′), and let G ≥ |g(p−p′)| for all p, p′ in conv{p_l} and all g, let γ > 0 be a lower bound for all the numbers g(p_l)−g(p_j) in the hypothesis, and C = 4(2+3G). For i < j let, with h the last coordinate,
 F = f + b_i² g + C(b_i−b_j) h.
F is constant along V_i×0 and V_j×0. We show F(q_j) < F(q_l) < F(q_i) for l ≠ i, j, if first κ and then θ is small. As θ → 0, F(q_l) → f(p_l); so F(q_j) < F(q_i), and only the l with f(p_l) = 0 (lower inequality) or f(p_l) = 1 (upper inequality) need care.

*Lower ties.* f(p_l) = 0, l ≠ j. Here F(q_l)−F(q_j) = φ(b_l²−b_j²) + b_i²[g(p_l−p_j) + b_l² g(c−p_l) − b_j² g(c−p_j)] + C(b_i−b_j)(b_l−b_j). The bracket is ≥ γ−2θ²G ≥ γ/2. If l < j, all three terms are nonnegative and the second is positive.
If l > j, the sum is ≥ b_i²γ/2 − b_j² − C b_i b_j > 0, since b_j ≤ κ b_i and κ is small.

*Upper ties.* f(p_l) = 1, l ≠ i. Since f(q_l) = 1−b_l²(1−φ) (f does not involve the last coordinate), F(q_i)−F(q_l) = (1−φ)(b_l²−b_i²) + b_i²[g(p_i−p_l) + b_i² g(c−p_i) − b_l² g(c−p_l)] + C(b_i−b_j)(b_i−b_l); the bracket is ≥ −3G.
If l > i, this is ≥ b_i²(−1−3G+C(1−κ)²) > 0, for κ ≤ 1/2. If l < i, it is ≥ (1−φ)(b_l²−b_i²) − 3G b_i² − C b_i b_l > 0, since b_i ≤ κ b_l and κ is small.
All conditions on κ depend only on the finitely many numbers φ, γ, G; the conditions on θ then only on these and κ. ∎

**The base family.** Let (p_i,V_i), i = 0,…,6, be the seven frames of ../makai/PROOF.md in R⁴ with functionals f_ij (f_ji = −f_ij), for which f_ij(p_i) < f_ij(p_l) < f_ij(p_j) strictly for l ≠ i, j. The dimensions a_i = dim V_i are 2, 2, 1, 1, 1, 1, 0.
Write V_i = ⟨v_i⟩ ⊕ V_i′ for i ≤ 5, where V_0′ = V_1′ = ⟨e_4⟩ and V_i′ = 0 for 2 ≤ i ≤ 5. The following integer vectors are added to the table there:

| i | v_i | w_i | g_i |
|---|---|---|---|
| 0 | (0, 0, 1, 0) | (3, 322, −191, −191) | (322, −3, 0, 0) |
| 1 | (0, 1, 0, 0) | (−1, −706, 1193, −706) | (−1193, 0, −1, 0) |
| 2 | (−275, −30000, 136, 1000000) | (0, 5, −39, 51) | (−6624, 3897, 650, 115) |
| 3 | (−480, −83, −6200, 10000) | (6, −7, 6, −10) | (56, 40, 129, 83) |
| 4 | (1000, 160, 569, −12) | (12, −6, −8, 12) | (89, 202, −216, −132) |
| 5 | (100, −3, −41, −90) | (−5, −5, 0, 2) | (−10, 8, −14, −5) |
| 6 | – | – | (63, 61, −123, 124) |

**Check (integers; `verify_strict.py`, `check2.py`).** (a) g_i(p_l) > g_i(p_i) for l ≠ i; (b) g_i vanishes on V_i and, for i ≤ 5, g_i(w_i) = 0; (c) f_ij(w_i) > 0 for i ≤ 5 and all j ≠ i.
(Such g_i, w_i exist for every strict family with codimensions ≥ 2: the functionals satisfying (a) and vanishing on V_i form an open convex cone, which is not equal to the closed cone generated by the f_ij; take g_i in the difference and separate.)

For real τ put p_i(τ) = p_i + τv_i + (τ²/2)w_i and V_i(τ) = ⟨v_i+τw_i⟩ ⊕ V_i′ for i ≤ 5, and p_6(τ) = p_6, V_6(τ) = 0.

**Lemma 2 (curves).** There is δ > 0 such that for i ≠ j and τ, σ ∈ [0,δ] there is a linear functional f = f_ij^{τσ}, vanishing on V_i(τ)+V_j(σ), with the following properties for all l and all ρ ∈ [0,δ]:
f(p_i(τ)) ≤ f(p_l(ρ)) ≤ f(p_j(σ)); equality on the left holds exactly if l = i and (i = 6 or ρ = τ); equality on the right exactly if l = j and (j = 6 or ρ = σ). Moreover, for every i: g_i vanishes on all V_i(τ), g_i(p_i(τ)) = g_i(p_i), and
g_i(p_l(ρ)) > g_i(p_i) for l ≠ i.

*Proof.* The statement on g_i follows from (b), and from (a) by continuity. The dimension of V_i(τ)+V_j(σ) is constant near (0,0): it cannot drop near (0,0), and it does not exceed its value at (0,0), which is a_i+a_j, except for {i,j} = {0,1},
where it is 3 and both spaces contain e_4. So the orthogonal projection f_ij^{τσ} of f_ij to the annihilator of V_i(τ)+V_j(σ) is continuous in (τ,σ) near (0,0) and equals f_ij at (0,0).
For l ≠ i, j the strict inequalities hold by continuity for small δ, and so does f(p_i(τ)) < f(p_j(σ)). For l = i ≤ 5 we use the identity
 p_i(ρ) − p_i(τ) = (ρ−τ)(v_i+τw_i) + ((ρ−τ)²/2) w_i.
Since f vanishes on v_i+τw_i, f(p_i(ρ)) − f(p_i(τ)) = ((ρ−τ)²/2) f(w_i), and f(w_i) > 0 for small δ by (c) and continuity. So the left statement holds for l = i; also f(p_i(ρ)) < f(p_j(σ)) by continuity.
The case l = j is the same with −f, which is close to f_ji. ∎

## 3. Strictly antipodal families larger than 2^{d−k} (Part C)

For r ≥ 1 and 0 ≤ m ≤ k define
 S(r;m,k) = Σ_{a=m}^{k} 2^{a−m} [x^a](1+4x+2x²)^r.

**Theorem 2.** Let r ≥ 1, 0 ≤ m ≤ k ≤ 2r.
(i) N_s(k, 4r−k) ≥ [x^k](1+4x+2x²)^r, if this number is at least 4r+1.
(ii) If m < k, then N_s(k, 4r−m+1) ≥ S(r;m,k), if this number is at least 4r+k−m+2.

*Proof.* Let c = k−m. For a word I = (i_1,…,i_r) ∈ {0,…,6}^r put a(I) = Σ a_{i_s}; there are [x^a](1+4x+2x²)^r words with a(I) = a. The members of the family are the pairs (I,x) with m ≤ a(I) ≤ k and x ∈ {0,1}^{a(I)−m}; their number is S(r;m,k).
Give the members pairwise different parameters τ ∈ (0,δ]. To (I,x) belongs the frame in R^{4r} × R^c with
 p = (p_{i_1}(τ),…,p_{i_r}(τ); x_1,…,x_{a(I)−m}, ½,…,½), V = V_{i_1}(τ) × … × V_{i_r}(τ) × ⟨the last k−a(I) coordinate directions of R^c⟩.
Here dim V = a(I)+k−a(I) = k. Write ξ_e for the e-th coordinate of R^c (it is *fixed* for (I,x) if e ≤ a(I)−m), and number the members so that a(I) is nonincreasing. Consider two members, the earlier (I,x) with parameter τ and the later
(J,y) with parameter σ; so a(I) ≥ a(J). Let D = {s : i_s ≠ j_s}.

*Case 1: D ≠ ∅.* Let f = Σ_{s∈D} f^{στ}_{j_s i_s}, the s-th summand acting on the s-th block. By Lemma 2 f vanishes on both direction spaces, and every member (K,z) with parameter ρ satisfies f(p_{(J,y)}) ≤ f(p_{(K,z)}) ≤ f(p_{(I,x)}), with f(p_{(J,y)}) < f(p_{(I,x)}).
Equality on the left holds exactly if for every s ∈ D we have k_s = j_s and (j_s = 6 or ρ = σ).
 – If some j_s ≠ 6, s ∈ D, then ρ = σ, so (K,z) = (J,y): there is no other tie at the later member.
 – If j_s = 6 for all s ∈ D, the ties are the (K,z) with k_s = 6 for all s ∈ D. Let g = Σ_{s∉D} g_{j_s} + Σ_{e ≤ a(J)−m} ε_e ξ_e, where ε_e = 1 if y_e = 0 and ε_e = −1 if y_e = 1. For s ∉ D we have i_s = j_s, so g_{j_s} vanishes on the s-th block of both direction spaces; the
 coordinates ξ_e, e ≤ a(J)−m ≤ a(I)−m, are fixed for both members. So g vanishes on both direction spaces. For a tie (K,z), each summand of g is at least its value at (J,y): for the g_{j_s} by Lemma 2, for the ε_eξ_e because ξ_e ∈ {0,½,1}. If g(p_{(K,z)}) = g(p_{(J,y)}), then k_s = j_s for all
 s ∉ D, so K = J, and z_e = y_e for all e ≤ a(J)−m, so z = y.

*Case 2: D = ∅.* Then I = J and x_e ≠ y_e for some e ≤ a(I)−m. Let f = ε_e(ξ_e−y_e), with ε_e as above: f is 0 at (J,y), 1 at (I,x), lies in {0,½,1} on all members, and its linear part vanishes on both direction spaces. The g of Case 1 with D = ∅ again vanishes on both direction spaces, and the same argument shows
that g(p_{(K,z)}) > g(p_{(J,y)}) for every member (K,z) ≠ (J,y).

So the hypotheses of Lemma 1 hold (after normalising f; g = 0 will do where there are no ties), and Lemma 1 with (2.1) gives (ii): the dimension of the space is 4r+c+1 and the codimension is 4r+c+1−k = 4r−m+1.

For (i) let m = k. Then c = 0, all members have a(I) = k, and only Case 1 occurs. If j_s = 6 for all s ∈ D, then i_s ≠ 6 for s ∈ D, hence a(I) − a(J) = Σ_{s∈D} a_{i_s} > 0, a contradiction. So there is no tie at the later member, and by symmetry none at the earlier one: the frames
are already strictly antipodal in R^{4r}. ∎

**Theorem 3.** N_s(k,t) > 2^t for all k ≥ 21 and t ≥ 36. Moreover N_s(k,t) ≥ ½(17/16)^r·2^t whenever r = min(⌊k/2⌋, ⌊(t−1)/4⌋) ≥ 1, so N_s(k,t)/2^t is unbounded.

*Proof.* Two monotonicity remarks. (1) N_s(k+1,t) ≥ N_s(k,t): multiply all sets by [0,1], lift the functionals, and choose (k+1)-simplices inside. (Shrinking the members of a strict family keeps it strict, by the argument in (2.1).)
(2) In Theorem 2(ii) one may add u further cube coordinates that are fixed for *all* members: use words with m ≤ a(I) ≤ k, points x ∈ {0,1}^{a(I)−m+u} in R^{k−m+u}, and the same direction spaces. The proof is unchanged
(the first a(I)−m+u coordinates are fixed for (I,x), and the order is the same). So N_s(k, 4r−m+1+u) ≥ 2^u S(r;m,k).
Exact computation gives S(12;13,21) = 69 141 616 640 > 68 719 476 736 = 2^36, where 4r−m+1 = 48−13+1 = 36. So N_s(21,36+u) ≥ 2^u S(12;13,21) > 2^{36+u}, and (1) gives all k ≥ 21.
For the second statement take m = 0 and k = 2r: S(r;0,2r) = (1+8+8)^r = 17^r, so N_s(2r,4r+1+u) ≥ 17^r 2^u = ½(17/16)^r 2^{4r+1+u}; then use (1). ∎

The smallest dimension reached is d = 57 (k = 21, t = 36). For k ≤ 20 this method gives nothing for r ≤ 60 (computed; the family sizes S were compared for all m ≤ k).

**Explicit instances.** `verify_strict.py` carries the whole construction out in exact arithmetic for small parameters and checks the resulting simplices vertex by vertex, for example 17 strictly antipodal triangles in R⁷ (r = 1, m = 0, k = 2) and 17 strictly antipodal
segments in R^{10}. These are below 2^t; they test Lemmas 1 and 2 and the case distinction, not the final inequality, which rests on the count.

---

## 4. Eight strictly antipodal segments in R⁴ (Part B)

**Theorem 4.** N_s(1,3) ≥ 8. Hence N_s(k,3) ≥ 8 for every k ≥ 1, and N_s(r,3r) ≥ 2^{3r} for every r ≥ 1.

*Proof.* Take the frames (p_i, ⟨v_i⟩) and the functionals h_ij, i < j, of the following tables.

| i | p_i | v_i |
|---|---|---|
| 0 | (-1238, 236, 647, -747) | (-161, 808, -229, 150) |
| 1 | (333, 1392, 612, 381) | (-100, -273, -808, 582) |
| 2 | (-619, 766, -1313, -20) | (-808, -56, 241, 279) |
| 3 | (810, 187, -135, -1409) | (-808, 220, -369, -233) |
| 4 | (-341, -1416, -634, -356) | (-808, 25, 288, 245) |
| 5 | (-718, -302, 140, 1380) | (-808, 797, 10, 334) |
| 6 | (476, -697, 1349, 64) | (-808, 666, 78, 348) |
| 7 | (1297, -167, -667, 706) | (-425, -300, -808, -138) |

| ij | h_ij |
|---|---|
| 01 | (63422679, 11177022, 59800383, 99162035) |
| 02 | (-7516927, -40164075, -99609607, 56211649) |
| 03 | (12332809, -2316486, -22721003, -8972045) |
| 04 | (-2555135, -7124805, -16037495, 11152529) |
| 05 | (-144452, -434926, -963234, 717219) |
| 06 | (1401069, 218055, 1431639, 2514860) |
| 07 | (37102, -7449, -24116, 43131) |
| 12 | (-59120565, -11684394, -70121985, -112990481) |
| 13 | (1846927, -3653984, -2845978, -5347758) |
| 14 | (-172829, -445756, -111439, -393500) |
| 15 | (-47628514, -52827150, 30882898, 9911887) |
| 16 | (-2463786, -3729166, 2225748, 917463) |
| 17 | (15921792, -15247040, -1583859, -6615156) |
| 23 | (-340479, -1713331, 1240354, -2401358) |
| 24 | (-97409, -494884, 355076, -688148) |
| 25 | (46460173, 8886240, 54139675, 89569131) |
| 26 | (82437, 65852, 291688, 0) |
| 27 | (9557798, -29200407, 2449271, 19703239) |
| 34 | (-537444, -6120207, -6778919, 6820731) |
| 35 | (-23980, -106484, -137389, 200197) |
| 36 | (-992382, -1550801, 966021, 447239) |
| 37 | (353822, 2055965, -1468711, 3040251) |
| 45 | (80451001, 15498656, 92619356, 154867624) |
| 46 | (5379273, 14665865, 33448243, -23074645) |
| 47 | (14814798, 73928057, -52922337, 103525667) |
| 56 | (65439, 178392, 401188, -279388) |
| 57 | (20743338, 23581366, -18722028, -5528477) |
| 67 | (257364, 343007, -262725, 0) |


**Check (integers).** For each i < j: h_ij·v_i = h_ij·v_j = 0, and h_ij(p_i) < h_ij(p_l) < h_ij(p_j) for all l ≠ i, j. So these are strictly antipodal frames in R⁴ and (2.1) applies. The second claim follows from remark (1) in the proof of Theorem 3.
For the third, replace the base family in Section 2 by this one. Vectors w_i, g_i as in (a)–(c) exist by the remark after the check there, since all codimensions are 3 ≥ 2, and dim(⟨v_i(τ)⟩+⟨v_j(σ)⟩) = 2 is constant near 0, since the v_i are pairwise independent; so Lemma 2 holds, without an exceptional
index 6. All words in {0,…,7}^r have a(I) = r, and the proof of Theorem 2(i) gives 8^r strictly antipodal r-dimensional sets in R^{4r}. (For the remark: in the space 𝒴 of linear functionals vanishing on V_i, let 𝒞 be the set of those with f(p_l−p_i) > 0 for all l ≠ i. It is open, convex and contains the f_ij. The
convex cone 𝒦 generated by the f_ij is closed, and 𝒦∖{0} ⊂ 𝒞. If they were equal, 𝒞 would be open and closed in 𝒴∖{0}, which is connected because dim 𝒴, the codimension, is ≥ 2; but f ∈ 𝒞 implies −f ∉ 𝒞. Take g_i ∈ 𝒞∖𝒦 and w with g_i(w) < 0 ≤ f_ij(w) for all j. With u = Σ_l(p_l−p_i), where g_i(u) > 0 and f_ij(u) > 0,
the vector w_i = w − (g_i(w)/g_i(u)) u satisfies g_i(w_i) = 0 and f_ij(w_i) > 0.) ∎

So the bound 2^t, which strict families cannot reach for t = 2 (there the maximum for segments is 3), is reached by strict families for t = 3.

---

## 5. A bound that does not depend on k, and the growth rate (Parts A, D)

**Theorem 5.** For every t there is a finite R(t) with N(k,t) ≤ R(t) for all k. (One may take the Ramsey number for 3-uniform hypergraphs with (2t+3)³ colours and homogeneous sets of size 2t+3.)

*Proof.* Let m sets of codimension t be antipodal, choose p_l in the l-th set and normalise f_ij(p_i) = 0, f_ij(p_j) = 1, f_ji = 1−f_ij (as affine functions). Put M_{ijl} = f_ij(p_l) ∈ [0,1]. For fixed i the linear parts of the f_ij lie in the t-dimensional
space V_i^⊥, and f_ij(p_l) is the linear part applied to p_l−p_i. So (∗) for each i the matrix (M_{ijl})_{j,l≠i} has rank ≤ t.
Let q = 2t+3, and colour each triple i < j < l by the triple of indices of the intervals of length 1/q (a partition of [0,1]) containing M_{ijl}, M_{ilj}, M_{jli}. If m ≥ R(t) there is H ⊂ {1,…,m}, |H| = 2t+3, all of whose triples have the same colour. Let β be the left end of the interval of the middle entry,
so that M_{ilj} ∈ [β,β+1/q] for all i < j < l in H.
 *Case β ≤ ½.* Let i = min H and consider the rows and columns j, l ∈ H∖{i}. The diagonal entries are 1, the entries with j < l lie in one interval of length 1/q, and so do those with j > l, namely in [β,β+1/q]. Order H∖{i} increasingly and group it into t+1 consecutive pairs (j′_u,j″_u). In the matrix of row differences
 row(j″_u) − row(j′_u), restricted to the columns j′_1,…,j′_{t+1}, the u-th diagonal entry is M_{i j″ j′} − 1 ≤ β+1/q−1 ≤ −½+1/q, and all other entries have absolute value ≤ 1/q.
 *Case β > ½.* Let i = max H. For j < l < i, M_{ijl} = 1−M_{jil} ∈ [1−β−1/q, 1−β] with 1−β < ½, and for l < j < i, M_{ijl} = 1−M_{jil} lies in one interval of length 1/q, by the third entry of the colour. Now restrict the same row differences to the columns j″_u: the u-th diagonal entry is
 1 − M_{i j′ j″} ≥ β > ½, the others have absolute value ≤ 1/q.
In both cases the (t+1)×(t+1) matrix is strictly diagonally dominant, because ½−1/q > t/q. So it is invertible and the i-th matrix has rank ≥ t+1, contradicting (∗). Hence m < R(t). ∎

Let N*(t) = sup_k N(k,t) < ∞. By products (../makai/PROOF.md, 0(b)) N*(t+t′) ≥ N*(t)N*(t′), so by Fekete's lemma L = lim N*(t)^{1/t} = sup_t N*(t)^{1/t} exists in [2,∞]. We do not know whether L is finite.

**Theorem 6.** L ≥ λ, where λ = 2.04747… is the positive root of λ⁴ = 2λ²+4λ+1. The same lower bound holds for liminf_t (sup_k N_s(k,t))^{1/t}.

*Proof.* The codimensions of the base family are t_i = 2, 2, 3, 3, 3, 3, 4, and Σ λ^{−t_i} = 1. Let q_i be positive rationals with Σq_i = 1 close to λ^{−t_i}. For r divisible by the denominators consider the words in which the symbol i occurs exactly q_i r times. They all have the same a(I) = k and the
same codimension 4r−k = t = rΣq_it_i, so by the proof of Theorem 2(i) they give a strict (hence antipodal) family, of size at least (r+1)^{−7}·exp(r·Σ q_i log(1/q_i)) by Stirling's (type class) estimate. So along these t the limit of N_s^{1/t} is at least exp(Σq_i log(1/q_i)/Σq_it_i), which tends
to λ as q_i → λ^{−t_i}. For the other t use that sup_k N_s(k,t) is nondecreasing in t up to the requirement on the affine span, which is harmless: embed a family of M ≥ d+2 members of R^d in R^{d+1} and move the simplices slightly as in (2.1); the gaps between the t above are bounded. ∎

In the same way every strict mixed family with codimensions t_i ≥ 2, for which the dimension condition used in Lemma 2 holds and which contains at most one point, gives the root of Σλ^{−t_i} = 1 as a lower bound for the rate; the root exceeds 2 exactly if W > 1.

---

## 6. What was checked, and what to check first

* `python3 verify_strict.py` (standard library, exact, about 10 s; with the argument `big` it adds a family of 48 triangles in R^{10}, a few minutes): the base data and (a)–(c); the counts of Theorem 3; explicit strict instances, vertex by vertex.
* `python3 check2.py` (separate code; reads the tables from this file and from ../makai/PROOF.md): (a)–(c), the coefficient counts by direct enumeration of dimension vectors, and the eight segments of Theorem 4 at all 16 endpoints.
* Look first at: Case 1 of Theorem 2 (ties when all j_s = 6, and the ordering by a(I)); the upper ties in Lemma 1; the case (3,3) of Theorem 1 and the use of the classifications (S6), (S7), (T), which are quoted, not reproved.

## 7. Credits and novelty search (23 December 2026)

The conjecture is due to Makai–Martini and Bárány–Soltan; the seven-set family is from ../makai; the scale trick in Lemma 1 is that of Gerencsér–Harangi; bent segments (arcs) that become strictly antipodal pointwise were used by Harangi, by Csikós–Kiss–Swanepoel–de Wet and in
Section 5 of arXiv:2103.13182, and Lemma 2 is a version for direction spaces; the classification results are those of Schürmann–Swanepoel and Makai–Martini–Nguyên–Soltan–Talata; Danzer–Grünbaum.
Searched for strict or non-strict counterexamples and for mixed families: general web search, arXiv, OpenAlex, Zenodo. None found. Not reached: the 1993 paper itself (renyi.hu refuses automated access), MathSciNet, Google Scholar.

## Remarks added after the review

An independent AI referee found **no mathematical gap** ([report](../makai-low-review/REPORT.md)); every theorem is
marked correct. Two repairs to wording and citation are required. This is not human peer review.

1. **Required repair (wording).** The title phrase "the strict conjecture fails too" and the verdict "Strict
   version: SOLVED (disproved)" should read: *the bound 2^{d−k} fails even for strictly antipodal families*.
   arXiv:2103.13182 states the bound for the non-strict notion only, and no separate strict conjecture was found in
   print. There is no conflict with the classical point case.
2. **Required repair (citation).** Cite A. Barvinok, S. J. Lee and I. Novik, arXiv:1203.6867 (p. 7 and Theorem 4.2):
   they print Makai and Martini's question about the maximum number of strictly antipodal simplices and give an
   earlier lower bound. This does not anticipate the theorem on strict families.
3. **Small repair.** For codimension t = 2 the text supports "the strict maximum is 3" only for k = 1. The referee
   gives a short computer-assisted proof that N_s(k, 2) ≤ 3 for every k (`strict_dim2.py` in the review folder);
   either add it or restrict the sentence to k = 1.
4. **Limits of the statements.** For strict families the growth-rate theorem proves only a liminf bound, not the
   existence of the limit. The theorem "W ≤ 1 for n ≤ 3" is correct given the quoted classifications (Schürmann–
   Swanepoel, Theorems 5 and 6; Theorem 4.1 of arXiv:2103.13182), which the referee compared with the sources but
   did not re-prove; this is the weakest remaining point.
5. **The step flagged by the author** (Case 1 of the tie-breaking theorem, where all differing symbols of the later
   member are the point) is correct as written, and can be avoided: ordering the members by *nondecreasing* dimension
   means no such tie occurs. The referee checked that variant exactly on two instances. In the theorem on 8 segments
   one can take w_i = Σ_l (p_l − p_i), with no g_i.
6. **Exact checks by the referee, with code written from the text.** The count, by enumerating all 7⁶ half-words:
   69,141,616,640, exceeding 2³⁶ by 422,139,904 (ratio 1.00614). The 28 printed functionals for the 8 segments, plus
   a separate witness for every pair at all 16 endpoints. Explicit families checked for every pair at every vertex:
   17 triangles in R⁷, 34 triangles in R⁸, 52 and 112 3-simplices in R¹⁰ and R¹¹, 68 4-simplices in R¹¹, 64
   6-simplices in R¹⁴, 25 segments in R¹⁴, 20 and 64 triangles in R⁸. These are at or below 2^t, so they test the
   lemmas, not the final inequality; the family of 6.9·10¹⁰ members was not built, and the theorem rests on the proof
   and the count. Negative controls (no bending; one table entry changed; the cube part of g dropped) fail as they
   should. The coordinating session reran the count, the segment check and the codimension-two check.
7. **Priority.** No earlier strict family above 2^{d−k} and no earlier set of 8 strictly antipodal segments in R⁴
   was found (arXiv, OpenAlex including works citing the 1993 and 2021 papers by title, Zenodo, the web). Not
   checked: the 1993 paper itself, zbMATH, MathSciNet, the numerical evidence in STATUS.md.
