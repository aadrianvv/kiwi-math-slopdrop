# Equidistant points in sums of several Euclidean spaces

AI-generated research draft. It has not been peer reviewed.

## 0. Question, results, scope

**Question.** For the l_1 sum of two Euclidean spaces, a + b + 1 equidistant points exist for all a, b
([`../pettysum/PROOF.md`](../pettysum/PROOF.md), refereed in [`../pettysum-review/REPORT.md`](../pettysum-review/REPORT.md); called **[P]** below).
This settles the case asked by Karasev and left open by Lin ([arXiv:1811.04783](https://arxiv.org/abs/1811.04783); Swanepoel's survey
[arXiv:1702.00066](https://arxiv.org/abs/1702.00066), section 3). What about k summands, l_p sums, and a general summand X?

**Notation.** E^{a_1} ⊕_p … ⊕_p E^{a_k} has the norm (|x_1|^p + … + |x_k|^p)^{1/p} with Euclidean |·|. Its dimension is d = a_1+…+a_k. "Equidistant" means all mutual
distances are 1. A *normed plane* is any 2-dimensional normed space. All a_i, b are integers ≥ 1.

**Verdict.** l_p sums with p ≥ 2: solved for all k. l_1 sums of k ≥ 3 summands: **partial** (large explicit families, but not all).

> **Theorem A.** For all 2 ≤ p < ∞, all k ≥ 1 and all a_1,…,a_k, the space E^{a_1} ⊕_p … ⊕_p E^{a_k} contains d+1 equidistant points.
>
> **Theorem B.** The l_1 sum E^{a_1} ⊕_1 … ⊕_1 E^{a_k} contains d+1 equidistant points in each of these cases:
> (i) all a_i ≤ 2; (ii) all a_i except at most one are 1; (iii) a_1=…=a_k=a and ka+1 is a prime power, with a even or ka+1 even
> (in case (iii) the same points are equidistant for every norm on the product of the form N(|x_1|,…,|x_k|), N a norm on R^k that is invariant under cyclic shifts and monotone on the positive orthant).
>
> **Theorem C.** Let a ≤ b.
> (i) X ⊕_1 E^b contains b+3 equidistant points for every normed plane X.
> (ii) E^1 ⊕_1 E^a ⊕_1 E^b contains a+b+2 equidistant points.
> (iii) X ⊕_1 E^a ⊕_1 E^b contains a+b+3 equidistant points for every normed plane X, if a = 1 or b ≥ a+2 or a ≥ 12.
> (iv) For X = E^2 and X = l_1^2 the conclusion of (iii) holds for all a, b.
>
> **Corollary.** E^{a_1} ⊕_1 E^{a_2} ⊕_1 E^{a_3} contains d+1 equidistant points whenever min a_i ≤ 2. So does E^1 ⊕_1 E^1 ⊕_1 E^a ⊕_1 E^b for all a, b.
>
> **Theorem D.** (i) If a_j ≥ 32·1000^{j−2}(a_1+…+a_{j−1})² for j = 2,…,k, then E^{a_1} ⊕_1 … ⊕_1 E^{a_k} contains d+1 equidistant points.
> (ii) If a_1,…,a_m satisfy the condition in (i) (no condition for m = 1), there is a number C(a_1,…,a_m) such that E^{a_1} ⊕_1 … ⊕_1 E^{a_m} ⊕_1 E^a ⊕_1 E^b
> contains d+1 equidistant points for **all** a, b ≥ C. In particular, for each a_1 there is C(a_1) such that the statement for three summands holds for all a_2, a_3 ≥ C(a_1).
>
> **Theorem E.** There is p_0 > 1 such that E^a ⊕_p E^b contains a+b+1 equidistant points for all 1 ≤ p ≤ p_0 and **all** a, b.
>
> **Computation F.** E^a ⊕_1 E^b ⊕_1 E^c contains d+1 equidistant points for all 3 ≤ a ≤ b ≤ c with a+b+c ≤ 24 (certified case by case).

The proofs of A, B, D(i) are by hand. C(i), and C(iii) for a = 1 or b = a+2, are by hand. The rest uses rigorous ball arithmetic: the special blocks of [P], five "balanced
blocks" (`certify_blocks.py`), finitely many inequalities (`check_triangles.py`), and 43 single cases (`certify_direct.py`).

**Not claimed / open.** (1) Three or more summands in general for p = 1. The first case not covered here has three summands, all ≥ 3, with sum > 24. (2) An explicit C in Theorem D(ii). (3) An explicit p_0 in Theorem E,
and all p in (p_0, 2) for all a, b (for *given* a, b and p close to 2 the Brass–Dekster theorem applies). (4) Theorem C(iii) for general planes X with 2 ≤ a ≤ 11, b ∈ {a, a+1}. (5) Upper bounds.

## 1. What was known (search of 22 December 2026)

- **p = 1.** Two summands: Lin's partial results, then [P]. For three or more summands we found no statement in Lin's paper or in Swanepoel's survey, except l_1^k (all a_i = 1), where the points ±e_i/2 give 2k.
  For E^1 ⊕_1 E^{d−1}: d+1 points (Swanepoel 2004), at most d+2 (Ling 2006), as quoted in the survey.
- **2 ≤ p ≤ 4.** Every d-dimensional subspace of L_p, 2 ≤ p ≤ 4, has d+1 equidistant points and no more: L. Chalmers, Zenodo record [23565543](https://zenodo.org/records/23565543) (Lean; we read the
  abstract). The l_p sums considered here embed in L_p, so for 2 ≤ p ≤ 4 Theorem A is contained in that result, and d+1 is the maximum. For p > 4 we found no statement of Theorem A, but its proof is so short that it may be folklore.
- **p = ∞.** Products give ∏(a_i+1) points. **Upper bounds** for l_p sums of Euclidean spaces: Chen, Gui, Tang, Xiong, [arXiv:2009.12512](https://arxiv.org/abs/2009.12512); they give no lower bounds for finite p.
- **p near 2.** Brass (1999) and Dekster (2000): spaces close enough to E^d, depending on d, have d+1 equidistant points. The distance of the l_p sums to E^d does not depend on the a_i, the threshold does, so this gives no uniform p-interval.
- **Other recent work.** Petty's conjecture in dimension 5 (K. Yang, [arXiv:2610.39967](https://arxiv.org/abs/2610.39967); Chalmers, Zenodo [23683864](https://zenodo.org/records/23683864)); permutation-invariant norms (Kobos, arXiv:1305.6288);
  Kusner-type results for l_p^n (arXiv:2606.03987, 2608.14013, 2610.13983; hexagonmath.org 2612.02163, 2612.02371, 2612.04059). The three arXiv texts were searched for sums of spaces, and the three hexagonmath.org texts were searched by the referee of [P]: none treats sums of Euclidean spaces.
- **Searched:** web, arXiv listings, Zenodo phrase searches, hexagonmath.org search ("equilateral", 29 works, titles only). **Not reached:** the preprints.org paper of Chalmers (blocked), MathSciNet, zbMATH, Google Scholar. Priority is therefore provisional.

## 2. Theorem A (p ≥ 2)

A regular simplex with n vertices and side 1 has circumradius ρ_n = √((1−1/n)/2) < 1/√2.

Let 2 ≤ p < ∞ and s = 2^{−1/p} ≥ 1/√2. In E^{a_j} let P_j be the a_j vertices of a regular simplex of side 1 placed so that all have norm s: the centre is at ζ_j e_j, e_j a unit vector orthogonal to the simplex, ζ_j = √(s²−ρ_{a_j}²) > 0. Regard P_j as a subset of the sum
(other coordinates 0). Distances inside P_j are 1, and points of P_i, P_j (i ≠ j) are at distance (s^p+s^p)^{1/p} = 1. That is d points.

One more point: q = (−t_1e_1,…,−t_ke_k) with t_j ≥ 0. With T = Σ t_i^p, the p-th power of its distance to a point of P_j is F_j(t_j) + T, where
F_j(t) = (s² + 2ζ_j t + t²)^{p/2} − t^p. Here F_j(0) = 1/2, and F_j'(t) = p[(s²+2ζ_jt+t²)^{p/2−1}(ζ_j+t) − t^{p−1}] > 0 because p ≥ 2 and ζ_j > 0; and F_j(t) ≥ (t²+2ζ_jt)^{p/2} − t^p ≥ pζ_j t^{p−1} → ∞ by Bernoulli's inequality.
So F_j maps [0,∞) increasingly onto [1/2,∞). For v ≥ 1/2 put t_j(v) = F_j^{−1}(v) and ψ(v) = v + Σ t_i(v)^p. Then ψ is continuous, ψ(1/2) = 1/2, ψ(1) > 1. Choose v with ψ(v) = 1. Then F_j(t_j)+T = v+T = 1 for every j. ∎

*Remark (1 ≤ p < 2).* For k = 2 the simplices with a and b+1 vertices, at suitable height, give a+b+1 points as soon as ρ_a^p + ρ_{b+1}^p ≤ 1. For p < 2 this fails when a and b are large; that is where [P] and the rest of this paper start.

## 3. Theorem B (p = 1, small or equal summands)

**(i)** If some a_i = 1, the 2k points ±u_i/2 (u_i a unit vector of the i-th summand) are equidistant and 2k ≥ d+1. If all a_i = 2, let v_i ⟂ u_i be a unit vector and add q = (tv_1,…,tv_k), where t > 0 solves √(1/4+t²) + (k−1)t = 1 (it exists by continuity). The distance of q to ±u_i/2 is √(1/4+t²)+(k−1)t = 1. For k = 1 this is a regular triangle. ∎
(The first argument gives more: 2k ≥ d+1 whenever the number of i with a_i = 1 exceeds Σ_{a_i ≥ 3}(a_i−2).)

**(ii)** The space is l_1^m ⊕_1 E^b; let N = m+b+1. If b ≤ m−1 then N ≤ 2m and the points ±e_i/2 suffice. Let b ≥ m, so N ≥ 2m+1. For c ≥ 1 write h_c = √(1−1/c) and w_c = 1−h_c.

*Construction.* Let c ≥ 2, m ≤ s ≤ 2m−1, 1 ≤ c_0 ≤ 2/w_c², and sc + c_0 = N. Take s+1 ≤ 2m different points among the ±λe_i ∈ l_1^m, with λ = w_c/2 for s of them and λ_0 = 1 − w_c/2 − √((h_c²+h_{c_0}²)/2) for the last one. In mutually orthogonal subspaces of E^b take s regular simplices with c vertices and
one with c_0 vertices, side 1, all centred at 0; put the j-th simplex over the j-th point. The dimension used is s(c−1)+c_0−1 = N−s−1 ≤ b. Two c-simplices are at distance 2λ + h_c = 1, a c-simplex and the c_0-simplex at λ+λ_0+√((h_c²+h_{c_0}²)/2) = 1. Finally λ_0 ≥ 0: h_c²+h_{c_0}² ≤ (1−w_c)² + 1 − w_c²/2 = 2(1−w_c/2)².

*All N ≥ 2m+1 occur.* Let M_c = ⌊2/w_c²⌋. Since 1/w_c = c(1+h_c) ≥ c, M_c ≥ 2c² ≥ c. For fixed c the values sc+c_0 fill the whole interval [cm+1, c(2m−1)+M_c]. The next interval begins at (c+1)m+1 ≤ c(2m−1)+M_c+1, because c ≤ (c−1)m+M_c. The first interval (c = 2) begins at 2m+1. ∎

**(iii)** Let q = ka+1 be a prime power, F_q the field, ψ a nontrivial additive character, H the subgroup of F_q^* of order a, g a generator of F_q^*, H_j = g^jH (0 ≤ j < k). Since a is even or q is even, −1 ∈ H. For x ∈ F_q put z_j(x) = (ψ(ux))_{u∈H_j}. These vectors satisfy z_{−u} = conjugate of z_u, which defines a real
subspace of C^{H_j} of dimension a; it is a Euclidean space E^a. Now |z_j(x)−z_j(y)|² = Σ_{u∈H_j}|1−ψ(u(x−y))|² = S(g^j(x−y)) with S(t) = Σ_{u∈H}|1−ψ(ut)|², and S(t) depends only on the coset tH. So for t = x−y ≠ 0 the vector (S(g^jt))_{0≤j<k} is, up to a cyclic shift, always the same nonzero vector. Hence all distances are equal for
any N invariant under cyclic shifts. ∎

## 4. Tools for p = 1

**Good blocks.** Fix h ∈ (0,1), w = 1−h. An *h-good block of type (A,B)* is a set of A+B points (x,y) ∈ R^{A−1} × R^B at l_1-sum distance 1, with all |y| = h/√2 exactly and all |x| = r for some r < w/√2. Its *weight* is e = 1/(1−2r²/w²) ≥ 1.
Example: a *c-cluster*, x = 0 ∈ R^0 and y a regular simplex with c vertices; it is h_c-good of type (1,c−1) and weight 1.

**Lemma 1 (join).** h-good blocks of types (A_i,B_i) and weights e_i (1 ≤ i ≤ m) can be joined to a set of Σ(A_i+B_i) equidistant points in R^{ΣA_i−1} × R^{ΣB_i} with |y| = h/√2 and |x|² = (w²/2)(1−1/n), n = Σe_i. We call this set a *group of size n*.

*Proof.* As in [P], Lemma 1: put the y-parts in orthogonal subspaces and send x of the i-th block to x+ζ_iε_i ∈ ⊕R^{A_i−1} ⊕ R^m, where ζ_i² = w²/2 − r_i² = w²/(2e_i). Different blocks have x-distance √(w²/2+w²/2) = w and y-distance h. The x-parts lie in ⊕R^{A_i−1} plus the affine hull of the ζ_iε_i, of dimension ΣA_i−1.
The point of this hull next to 0 is at squared distance 1/Σζ_i^{−2} = w²/(2n) and is orthogonal to all directions of the hull, so from it all x-parts have squared norm w²/2 − w²/(2n). ∎

**Lemma 2 (placing groups).** Let X be a normed space and G_1,…,G_m finite sets of equidistant points in R^{a_i} × R^{b_i}, with |x| = r_i and |y| = s_i on G_i. Suppose there are z_i ∈ X with ‖z_i−z_j‖ = ℓ_ij := 1 − √(r_i²+r_j²) − √(s_i²+s_j²) for i ≠ j. Then X ⊕_1 E^{Σa_i} ⊕_1 E^{Σb_i} contains Σ|G_i| equidistant points.

*Proof.* Put the G_i in mutually orthogonal subspaces in both Euclidean factors and add z_i as X-coordinate. ∎

A group of blocks as in Lemma 1 has (dimension used)+1 points. So m groups have (total dimension)+m points, which is the number we want if m = dim X + 1.

**Lemma 3.** Let X be a normed plane and ℓ_12, ℓ_13, ℓ_23 ≥ 0 numbers satisfying the three triangle inequalities (equality allowed). There are z_i ∈ X with ‖z_i−z_j‖ = ℓ_ij. If dim X = 1, two points at any distance ≥ 0 exist.

*Proof.* z_1 = 0, z_2 = ℓ_12u with ‖u‖ = 1. On the connected set {‖z‖ = ℓ_13} (connected also for ℓ_13 = 0) the function ‖z−z_2‖ takes the values |ℓ_12−ℓ_13| at ℓ_13u and ℓ_12+ℓ_13 at −ℓ_13u, hence the value ℓ_23. ∎

**Distances between groups.** For groups of sizes n_i, n_j for the same h, with u = 1/n,

  ℓ_ij = w f(u_i+u_j), f(t) = 1 − √(1−t/2), 0 ≤ t ≤ 2.  (1)

f is increasing and convex, f(0) = 0, f(t) ≥ t/4.

**Lemma 4.** Three groups for the same h satisfy the triangle inequalities if u_min ≥ (u'+u'')²/8, where u', u'' are the two larger ones of u_1,u_2,u_3. This holds if n_max ≤ 2n_min².

*Proof.* Let t = u'+u''. The largest distance is wf(t), so we need f(t) ≤ f(u'+u_min)+f(u''+u_min); by convexity it suffices that f(t) ≤ 2f(t/2+u_min). With τ = √(1−t/2), 2f(q) ≥ f(t) means √(1−q/2) ≤ (1+τ)/2, i.e. q ≥ 2−(1+τ)²/2 = t/2 + (1−τ)²/2 (use t/2 = 1−τ²). And 1−τ = (t/2)/(1+τ) ≤ t/2,
so u_min ≥ t²/8 suffices. If n_max ≤ 2n_min², then u_min ≥ 1/(2·n_min²) ≥ (2/n_min)²/8 ≥ t²/8. ∎

**Mixed distances.** Let c ≥ 2, h = h_c, w = w_c, h' = h_{c+1}, w' = w_{c+1}, g = 1−√((h²+h'²)/2). An *S-group* is a group for h_c, a *T-group of size β* is the join of β clusters of size c+1. By Lemma 1 the distance between an S-group with u = 1/n and a T-group of size β is

  ℓ_ST = g − √( w²(1−u)/2 + w'²(1−1/β)/2 ).  (2)

Two T-groups: (1) with w'. Obviously w' ≤ g ≤ w.

**Lemma 5.** Let P ≥ w²/2, and let n_1, n_2 satisfy 2 ≤ n_1 ≤ n_2 ≤ 4n_1, or (n_1,n_2) = (1,2). Then with u_i = 1/n_i: 0 ≤ √(P−w²u_2/2) − √(P−w²u_1/2) ≤ w f(u_1+u_2).

*Proof.* The difference decreases in P, so let P = w²/2. Let p = √((1−u_1)/2) ≤ q = √((1−u_2)/2). We need q−p ≤ 1−√(p²+q²), equivalently (as q ≤ 1+p) p²+q² ≤ (1+p−q)², i.e. 1+2p−2q−2pq ≥ 0. For (1,2): p = 0, q = 1/2, equality. Otherwise put u = u_1 ≤ 1/2; since u_2 ≥ u/4 and the
expression decreases in q, it is at least φ(u) = 1+√2(√(1−u) − √(1−u/4)) − √((1−u)(1−u/4)). Now φ(0) = 0, φ(1/2) = 0.0156… > 0, and φ is concave on [0,1/2]: with Q = (1−u)(1−u/4),
φ'' = √2(−¼(1−u)^{−3/2} + (1/64)(1−u/4)^{−3/2}) + (9/64)Q^{−3/2}, and after division by (1−u)^{−3/2} this is at most −0.3535+0.0221+0.1407·1.2218 < 0. So φ ≥ 0. ∎
(For the last term: (√Q)'' = −(9/64)Q^{−3/2} since Q = 1−5u/4+u²/4 has discriminant 9/16.)

**Special blocks of [P].** For c ≥ 2 there is an h_c-good block of type α_0(1,c−1)+β_0(1,c), where (α_0,β_0) = (0,5) for c = 2, (0,3) for odd c, (−1,4) for c = 4, (−3,6) for even c ≥ 6. Let e_c be its weight.

**Lemma 6.** 2 < e_c < 8 for all c ≥ 2; e_2 = 6.063….

*Proof.* For c = 2, 3, 4, 6 the enclosures of the x-radius R in [P] give e_c = 6.063…, 3.328…, 3.311…, 3.295… (`check_triangles.py`). For c = 5 and c ≥ 7 use the notation of [P], section 3. There 1/c = 1−2s² = 1/(6q)+(σ+2√3)R/3−2R², with q ≥ (c+1)/2 and σ ≤ 4, so 2/(3c) < (4+2√3)R/3 and R > 0.2679/c; since cw_c = 1/(1+h_c) < 0.528
for c ≥ 5, R/w > 0.507 and e_c > 2. Also [P] shows 1/c ≥ R(√3+(|ζ|+σ)/3−R) with |ζ|+σ ≥ 5 and R ≤ 1/9, so 1/c ≥ 3.28R; as 1/c = 2w−w² ≤ 2w we get R/w ≤ 0.61 and e_c ≤ 1/(1−2·0.3721) < 4. ∎

**Lemma 7 (computer).** (`check_triangles.py`, ball arithmetic; all lengths are divided by ν = 1/c, which removes the singularity, and ν runs over [0,1/3], i.e. all c ≥ 3 at once, or ν = 1/2.)
(a) For c ≥ 3, β ≤ 6, and for c = 2, β ≤ 4: if S-groups have sizes n_1,n_2 ≥ 2, then ℓ_1T, ℓ_2T > 0 and ℓ_1T+ℓ_2T > ℓ_12. (Checked for β = 6 resp. 4 and all real u_i ∈ [0,1/2]; (2) increases with 1/β.)
(b) For c ≥ 3 the strict triangle inequalities hold for the groups S_α, T_i, T_j with (α;i,j) = (1; 2,2), (1; 2,3), (1; 3,3), (2; 1,2), (2; 2,2), (2; 2,3), (2; 3,3), (3; 1,2), (3; 2,2), (3; 2,3), (3; 3,3).
(c) For c = 2 they hold for (1; 2,2), (1; 2,3), (1; 3,3), (1; 3,4), (1; 4,4), (1; 4,5), (1; 5,5), (2; 1,2), (2; 2,2), (2; 2,3), (3; 1,2), (3; 2,2), (3; 2,3).
(d) For all c ≥ 2: ℓ(S_1,T_2)+ℓ(S_2,T_2) > ℓ(S_1,S_2). (S_α: α clusters of size c; T_i: i clusters of size c+1.)
(e) g² − w²/2 − w'²(1−1/β)/2 ≥ w²/1000 for c ≥ 3, β ≤ 6 and for c = 2, β ≤ 4.

## 5. Theorem C, the cases without balanced blocks

**5.1. Proof of C(i).** Write b+3 = c_1+c_2+c_3 with c_i ∈ {c,c+1}, c ≥ 1. Put simplices with c_i vertices, centred at 0, in orthogonal subspaces of E^b (dimension Σ(c_i−1) = b) over points z_i ∈ X with ℓ_ij = 1−√((h_{c_i}²+h_{c_j}²)/2) ∈ [0,1]. If the c_i are not all equal, the three distances are w, g, g or w', g, g, where w' ≤ g ≤ w;
the only inequality to check is w ≤ 2g. For c = 1: w = 1, g = 1/2. For c ≥ 2: w'/w = c(1+h)/((c+1)(1+h')) ≥ (2/3)(1+h_2)/2 > 1/2 and g ≥ w'. Use Lemma 3. ∎

**5.2. C(iii) for a = 1.** Let X be a normed plane and N = b+4. *b = 1:* the sets {±½} ⊂ E^a, {±½} ⊂ E^b, {0} are groups with (r_i,s_i) = (½,0), (0,½), (0,0), so ℓ = 0, ½, ½; Lemma 3 applies and gives 5 points.
*b = 2:* write X ⊕_1 E^1 ⊕_1 E^2 ∋ (z,x,y) and let e ∈ X be a unit vector, γ = (1−1/√2)/4, and y_1 ⟂ y_2 unit vectors of E^2. The six points ±(e/4, 1/4, 0), (γe, −γ, ±y_1/2), (−γe, γ, ±y_2/2) are equidistant: 1/2+1/2 for the first two; |1/4∓γ|+|1/4±γ|+1/2 = 1 between the first two and the others (γ < 1/4); 4γ+1/√2 = 1 between the last two pairs.
*b ≥ 3:* then N ≥ 7, and N = 3c+c_0 with c ≥ 2, 1 ≤ c_0 ≤ 2/w_c² (for c = 2 this gives 7 ≤ N ≤ 29; for c ≥ 3 the values c_0 = 1,2,3 give the rest). Let g_0 = 1−√((h_c²+h_{c_0}²)/2). Take three groups: G_1 one c-cluster (x = 0); G_2 two c-clusters at x = ±w_c/2 (with orthogonal y-parts); G_3 one simplex with c_0 vertices, x = 0.
Then ℓ_12 = w_c/2, ℓ_13 = g_0, ℓ_23 = g_0−w_c/2 ≥ 0 (shown in section 3(ii)). The triangle inequalities hold: ℓ_13 = ℓ_12+ℓ_23, and ℓ_12 ≤ ℓ_13 because g_0 ≥ w_c/2. The y-dimension is 3(c−1)+c_0−1 = N−4 = b. ∎

**5.3. C(iii) for a ≥ 2, b ≥ a+3.** Let c = ⌊b/(a+3)⌋+1 ≥ 2, β = b−(c−1)(a+3) ∈ [0,a+2], α = a+3−β ≥ 1; so

  (a+3, b) = α(1,c−1)+β(1,c), α+β ≥ 5.

We split the set into three groups of total type (a+3,b); by Lemmas 1–3 only the triangle inequalities have to be checked. All groups below are S- or T-groups; sizes of S-groups are sums of weights.

*(1) β = 0.* Three S-groups of α ≥ 5 clusters, numbers differing by at most 1: Lemma 4 (sizes q, q+1 with q ≥ 1, q+1 ≤ 2q²).

*(2) Not (1), and either c ≥ 3, or c = 2 and 5 ∤ β.* Write β = lβ_0+β' with l ≥ 0 and 1 ≤ β' ≤ β_0 (for c = 2 then β' ≤ 4). Put α' = α+l|α_0| ≥ 1. The type is α'(1,c−1) + l·(special type) + β'(1,c).

 (2a) l = 0 and α ≥ 4, or l ≥ 1 and (α' ≥ 2 or l ≥ 2). Take the T-group of size β' and two S-groups containing the α' clusters and l special blocks, with sizes 2 ≤ n_1 ≤ n_2 ≤ 4n_1, chosen as follows. If l = 0, halve the clusters. If l ≥ 1, divide the special blocks into ⌈l/2⌉ and ⌊l/2⌋ and then add the clusters one at a time to the
 currently smaller group. For l = 1 the sizes are first e_c and 0; the second receives at least 2 clusters because e_c > 2 and α' ≥ 2, and since e_c < 8 the ratio ends below 4. For l ≥ 2 the ratio is at most 2 at the start and stays at most 2. Now ℓ_12 ≤ ℓ_1T+ℓ_2T is Lemma 7(a), and |ℓ_1T−ℓ_2T| ≤ ℓ_12 is Lemma 5 with P = w²/2+w'²(1−1/β')/2.

 (2b) l = 0 and α ≤ 3. Then β = β' ≤ β_0, so β ≤ 6 (β ≤ 4 for c = 2), and β ≥ 5−α. For (α,β) = (3,2) take S-groups with 1 and 2 clusters and T_2: Lemma 7(d) and Lemma 5 for (1,2). Otherwise take S_α and T_{⌊β/2⌋}, T_{⌈β/2⌉}: Lemma 7(b), (c); the pairs that occur are α = 1: β = 4,5,6; α = 2, 3: β = 3,…,6.

 (2c) l = 1 and α' = 1. Then α = 1, α_0 = 0, so c = 2 or c is odd. Do not use the special block: take S_1 and the β clusters of size c+1 in two T-groups with ⌊β/2⌋, ⌈β/2⌉ clusters. For odd c, β ∈ {4,5,6}; for c = 2, β ∈ {6,7,8,9}. Lemma 7(b), (c).

*(3) c = 2, β = 5l, l ≥ 1.* The type is α(1,1)+l(5,10). If l = 1 and α ≤ 3 take S_α, T_2, T_3; if l = 2 and α = 1 take S_1, T_5, T_5: Lemma 7(c). Otherwise take three S-groups: divide the special blocks as evenly as possible, then add the clusters one at a time to the currently smallest group. The condition n_max ≤ 2n_min² of Lemma 4 holds:
 for l = 1, α ≥ 4, all sizes are ≥ 2, and either n_max = e_2 < 8 or n_max ≤ n_min+1; for l = 2, α ≥ 2 the same is true; for l ≥ 3, n_max ≤ n_min+e_2 ≤ 2n_min. ∎

**5.4. C(iii) for a ≥ 2, b = a+2.** Let c = 2, w = 1−1/√2. Take S-groups of ⌊(a+2)/2⌋ ≥ 2 and ⌈(a+2)/2⌉ clusters of size 2, and as third group a single point (r = s = 0). The dimensions are (a+2)−2 = a and a+2 = b, the number of points 2(a+2)+1 = a+b+3. With r_i² = (w²/2)(1−u_i) the distances to the third group are
ℓ_i3 = 1/2−r_i ≥ 1/2−w/√2 > 0.29, so ℓ_13+ℓ_23 > 0.58 > w ≥ ℓ_12; and |ℓ_13−ℓ_23| = |r_1−r_2| ≤ ℓ_12 is Lemma 5 with P = w²/2. ∎

**5.5. C(ii) for b ≥ a+1.** Two groups suffice, at any distance ≥ 0. *b = a+1:* one S-group of a+1 clusters of size 2 (x-dimension a) and a single point; ℓ = 1/2−r > 0; 2a+3 points. *b ≥ a+2:* as in 5.3 with a+2 in place of a+3: (a+2,b) = α(1,c−1)+β(1,c), c ≥ 2, α ≥ 1. If β = 0, or c = 2 and 5 | β, we get only good blocks for h_c, and at least two of
them (α = a+2 ≥ 3, or α ≥ 1 and l ≥ 1); divide them into two S-groups. Otherwise write β = lβ_0+β' as in (2) and take one S-group and the T-group of size β'; by Lemma 7(e), g² > w²/2+w'²(1−1/β')/2, so ℓ_ST > 0. ∎

## 6. Balanced blocks; the cases b = a and b = a+1

Here b < a+3 = the number of simplices needed, so clusters of size ≥ 2 alone use too many y-dimensions. We use another h. Put ρ_1 = 69/200, ρ_2 = 1/√2−ρ_1, h = √2ρ_2, w = √2ρ_1.

**Lemma 8 (computer).** There are h-good blocks of types (5,4), (6,5), (7,6), (5,5), (6,6), with weights 5.911…, 7.203…, 8.511…, 6.528…, 7.827….

*Certificate* (`certify_blocks.py`, `kraw.py`). For each type (A,B) the unknowns are the N(A−1+B) coordinates, N = A+B, and the equations are: all distances equal 1; |y_i|² = ρ_2²; |x_i|² = |x_1|². A floating-point search gives an approximate solution, which is then taken as an exact centre (its coordinates are dyadic rationals). As many coordinates as there are equations are
kept as variables, the others are frozen. The Krawczyk operator of this square system, evaluated in ball arithmetic with 106 bits, maps the box of radius 2^{−30} around the centre strictly into itself, so there is an exact solution in the box. No difference vector contains 0 in the box, so the equations are smooth there. The weight is enclosed on the whole box; in particular |x| < ρ_1. ∎

**6.1. C(iii) for a ≥ 12.** Let δ = a+3−b ∈ {2,3} (b = a+1, a). We write (a+3,b) as a sum of δ types from D = {(5,4),(6,5),(7,6)} and i copies of (5,5): the D-types have total y-dimension any integer in [4δ,6δ]. For δ = 2, b ≥ 13, and [b−12,b−8] contains a multiple 5i of 5 with i ≥ 1. For δ = 3, b ≥ 12, and [b−18,b−12] contains a multiple 5i ≥ 0 of 5.
Distribute: one D-block in each of δ groups (for δ = 2 one block (5,5) in the third), and the remaining (5,5) one at a time to the smallest group. All sizes are ≥ 5.9 and n_max ≤ n_min+8.6 ≤ 2n_min². Lemmas 1, 4, 3, 2 give the points. ∎

**6.2. C(ii) for b = a.** For a = 1, 2 the points ±u_i/2 suffice (6 ≥ d+1). For 3 ≤ a ≤ 7: certificates (6.3). For a ≥ 8, (a+2,a) is the sum of two D-types and i copies of (5,5), since [a−12,a−8] contains a multiple 5i ≥ 0 of 5. Two groups, each with one D-block, suffice (ℓ_12 > 0 by (1)). ∎

**6.3. C(iv), certificates.** It remains to treat X = E^2 and X = l_1^2 for 2 ≤ a ≤ 11, b ∈ {a,a+1}. For X = l_1^2, a = 2 the 8 points ±u_i/2 suffice (d+1 ≤ 8). In the other 20+18 cases, and for E^1 ⊕_1 E^a ⊕_1 E^a with 3 ≤ a ≤ 7, `certify_direct.py` finds d+1 points numerically and proves by the same Krawczyk test that there is an exact solution
nearby (unknowns: all coordinates; equations: all distances 1). Every case is reported as certified. ∎

*Corollary.* Three summands with least dimension 1: C(ii); 2: C(iv) with X = E^2. Four summands 1, 1, a, b: C(iv) with X = l_1^2 = E^1 ⊕_1 E^1 (for a = 1 included in C(iii)). ∎

**Computation F** is the same certificate for all 174 triples 3 ≤ a ≤ b ≤ c, a+b+c ≤ 24.

## 7. Theorem D

**Definition.** Let X be a normed space of dimension A and 0 < ε ≤ 1/(4A). X has *property P(ε)* if for every real L ≥ 1 and all symmetric d_ij ∈ [1−ε,1+ε] (1 ≤ i < j ≤ A) and d_i ∈ [L−ε,L+ε] there are p_1,…,p_A,q ∈ X with ‖p_i−p_j‖ = d_ij and ‖q−p_i‖ = d_i.
With all d_ij = 1, d_i = L = 1 this gives A+1 equidistant points. P(ε) implies P(ε') for ε' < ε.

**Lemma 9.** E^m has P(1/(4m)). Every normed plane has P(1/8).

*Proof.* The plane: Lemma 3. For E^m let M_ij = ½(d_i²+d_j²−d_ij²), d_ii = 0. If M ≥ 0, vectors p_i ∈ R^m with Gram matrix M and q = 0 do it (|p_i|² = M_ii = d_i², |p_i−p_j|² = d_ij²). For v ∈ R^m, since M_ij = d_id_j+½(d_i−d_j)²−½d_ij²,

  v^TMv = (Σv_id_i)² + ½Σ_{i≠j}v_iv_j[(d_i−d_j)²−d_ij²] ≥ (Σv_id_i)² − ½(Σv_i)² + ½|v|² − ½(m−1)(2ε+5ε²)|v|²,

because (d_i−d_j)² ≤ 4ε², |d_ij²−1| ≤ 2ε+ε² and Σ_{i≠j}|v_iv_j| ≤ (m−1)|v|². Further Σv_id_i = LΣv_i + y with |y| ≤ ε√m|v|, so (Σv_id_i)² ≥ ½L²(Σv_i)² − ε²m|v|² ≥ ½(Σv_i)² − ε²m|v|². With ε = 1/(4m) the coefficient of |v|² is at least ½ − 1/16 − 1/4 − 5/128 > 0. ∎

**Proposition 10 (inheritance).** Let X have P(ε), dim X = A, and let b ≥ 8A/ε. Then X ⊕_1 E^b has P(ε') with ε' = εA/(1000b).

*Proof.* Let N = A+b and c = 1+⌊b/A⌋, so 8/ε ≤ b/A ≤ c ≤ 2b/A, N ≤ 2b, and w = w_c ≥ 1/(2c) ≥ A/(4b). Then

  Nε' ≤ εA/500 ≤ 1/2000, 35ε' ≤ εA/(16b) ≤ εw/4 =: ρ. (3)

ε' ≤ 1/(4N) holds since Nε' ≤ 1/2000. Let L ≥ 1 and data d_pr ∈ [1−ε',1+ε'], d_p ∈ [L−ε',L+ε'] (1 ≤ p < r ≤ N) be given; d_pp = 0. Divide {1,…,N} into A classes I_1,…,I_A of sizes c_i ∈ {c,c+1} (possible: Ac ≤ N < A(c+1)); Σ(c_i−1) = b. Put h_i = h_{c_i} ≥ 1/√2. All points of a class will have the same X-coordinate.

*Unknowns:* τ_i (1 ≤ i ≤ A) and t_ij = t_ji (i ≠ j), t_ii = 0, in the box |τ_i − (L−h_i/√2)| ≤ ρ, |t_ij − (1−√((h_i²+h_j²)/2))| ≤ ρ. For p ∈ I_i, r ∈ I_j let

  M_pr = ½[(d_p−τ_i)² + (d_r−τ_j)² − (d_pr−t_ij)²].

*Aim:* a point of the box at which M is positive semidefinite of rank b. Then there are y_p ∈ E^b with Gram matrix M: |y_p|² = (d_p−τ_i)², |y_p−y_r|² = (d_pr−t_ij)²; the numbers d_p−τ_i and d_pr−t_ij (p ≠ r) are positive, being within 2ρ of h_i/√2 ≥ 1/2, of √((h_i²+h_j²)/2) ≥ 1/√2, or (same class) of 1, and ρ ≤ 1/16. If moreover
ξ_1,…,ξ_A,ξ_q ∈ X have ‖ξ_i−ξ_j‖ = t_ij, ‖ξ_q−ξ_i‖ = τ_i, then the points (ξ_i,y_p), p ∈ I_i, and (ξ_q,0) have the prescribed distances. The ξ exist by P(ε) scaled by w: we check that t_ij/w ∈ [1−ε,1+ε] and |τ_i/w−L'| ≤ ε for some L' ≥ 1.
 – 1−√((h_i²+h_j²)/2) lies in [w_{c+1},w_c]; and h_{c+1}−h_c = 1/(c(c+1)(h_c+h_{c+1})) ≤ 1/(√2c(c+1)), so w_{c+1}/w_c = (c/(c+1))·(1+h_c)/(1+h_{c+1}) ≥ (1−1/(c+1))² ≥ 1−2/c ≥ 1−ε/4. With ρ/w = ε/4 this gives the first claim.
 – Let L' = (L−h_c/√2)/w ≥ (1−h_c)/w = 1. Then |τ_i/w−L'| ≤ ρ/w + (h_{c+1}−h_c)/(√2w) ≤ ε/4 + 2c/(2c(c+1)) ≤ ε/4+1/c ≤ ε.

*Structure of M.* Let U be the space of vectors constant on classes (dimension A), Z the space of vectors with sum 0 on every class (dimension b). For fixed (τ,t) in the box let M⁰ be the matrix obtained by replacing every d_p by L and every d_pr, p ≠ r, by 1. Then M⁰ = (constant on I_i×I_j blocks) + ½Id, so M⁰ maps U to U and Z to Z, and equals ½ on Z.
Each square in M changes by at most ε'(2+ε') ≤ 3ε' (the numbers squared are at most 1+ε' in absolute value, those in M⁰ at most 1), so E = M−M⁰ has entries |E_pr| ≤ 5ε', and ‖E‖ ≤ 5ε'N ≤ 1/400. Hence M|_Z ≥ ¼. So M is positive semidefinite of rank b if and only if its Schur complement on U vanishes:
u^TMu' = S(u,u') := (P_ZMu)^T(M|_Z)^{−1}(P_ZMu') for u,u' ∈ U. For f_i = c_i^{−1}1_{I_i}: P_ZMf_i = P_ZEf_i has norm ≤ 5ε'√N, so S_ij = S(f_i,f_j) satisfies |S_ij| ≤ 4·25ε'²N ≤ ε'.

*Fixed point.* Let a_i, a_ij be the averages of d_p over I_i and of d_pr over I_i×I_j, V_i, V_ij the corresponding variances (≤ 4ε'² ≤ ε'), and D_i = ½·(average of d_pr² over I_i×I_i, including the zeros p = r). Since the average of (1−δ_pr) is 1−1/c_i = h_i², |D_i−½h_i²| ≤ 1.5ε'. Then
f_i^TMf_i = (a_i−τ_i)²+V_i−D_i, and for i ≠ j 2f_i^TMf_j = (a_i−τ_i)²+V_i+(a_j−τ_j)²+V_j−(a_ij−t_ij)²−V_ij. So the Schur complement vanishes if (τ,t) is a fixed point of

  τ_i ↦ a_i − √(D_i+S_ii−V_i), t_ij ↦ a_ij − √(D_i+S_ii+D_j+S_jj−2S_ij−V_ij).

S depends continuously on (τ,t) in the box. The first radicand differs from ½h_i² ≥ ¼ by at most 3.5ε', so the root differs from h_i/√2 by at most 7ε'; the second differs from ½(h_i²+h_j²) ≥ ½ by at most 8ε', and the root by at most 12ε'. As |a_i−L|, |a_ij−1| ≤ ε', the map sends the box into itself by (3). Brouwer's theorem gives a fixed point. ∎

**7.1. Proof of D(i).** Let A_j = a_1+…+a_j. By Lemma 9 the first summand has P(ε_1), ε_1 = 1/(4a_1). Put ε_j = ε_{j−1}A_{j−1}/(1000a_j). Then A_jε_j ≥ A_{j−1}ε_{j−1}/1000, so 4A_jε_j ≥ 1000^{−(j−1)}. The condition of Proposition 10 at step j is a_j ≥ 8A_{j−1}/ε_{j−1}, and 8A_{j−1}/ε_{j−1} = 32A_{j−1}²/(4A_{j−1}ε_{j−1}) ≤ 32·1000^{j−2}A_{j−1}². So the sum of
all k summands has P(ε_k), in particular d+1 equidistant points. ∎ (By Lemma 9 the first summand may also be an arbitrary normed plane.)

**7.2. Two more summands of arbitrary ratio.** Let X have P(ε), dim X = A. *Claim:* there is C = C(X) such that X ⊕_1 E^a ⊕_1 E^b has A+a+b+1 equidistant points for all b ≥ a ≥ C. With 7.1 this proves D(ii).

*Proof.* We use A+1 groups. *Case b ≥ a+A+1.* As in 5.3, (a+A+1,b) = α(1,c−1)+β(1,c), c ≥ 2, α ≥ 1. If β = 0, or c = 2 and 5 | β, all blocks are h_c-good; divide them into A+1 S-groups. Otherwise β = lβ_0+β' as in 5.3 (2); take a T-group of size β' as the (A+1)-st group and divide the remaining α'+l good blocks into A S-groups. *Case a ≤ b ≤ a+A.*
Let δ = a+A+1−b ∈ [1,A+1]. For b ≥ 4(A+1)+20 we have b−4δ = 5i+6j with i,j ≥ 0; use δ blocks (5,4), i blocks (5,5), j blocks (6,6), divided into A+1 groups. The dimensions and numbers of points are right in all cases (Lemmas 1, 2).

In every case add the blocks one at a time to the currently smallest group. The number of blocks tends to infinity with a, uniformly in b (each block has A-type at most 6), and weights are ≥ 1 and < 9; so for any M, if a ≥ C(M,A), all sizes satisfy n_min ≥ M, n_max ≤ n_min+9. Let u_− = 1/n_max, u_+ = 1/n_min, so u_+−u_− ≤ 9u_+u_− and u_+ ≤ 1/M. Let h,w belong to the S-groups (or balanced
blocks) and ℓ = wf(2u_−). By (1), and since f(t)/t increases from 1/4 and is ≤ ¼(1+t) for t ≤ 1, the distances between these groups satisfy 1 ≤ ℓ_ij/ℓ ≤ (u_+/u_−)(1+2u_+) ≤ 1+ε for M large (depending on ε only).
If there is no T-group, P(ε) with L = 1 gives the points of X (scaled by ℓ). If there is one, then by (2) and Lemma 7(e) ℓ_iT = g−√(r_i²+r'²) ≥ (g²−r_i²−r'²)/(2g) ≥ w²/(2000w) = w/2000 > ℓ for large M, since g ≤ w and r_i² < w²/2. Moreover, with P as in Lemma 5 (so P−w²u/2 ≥ w²/4 for u ≤ ½),
|ℓ_iT−ℓ_jT| ≤ w²(u_+−u_−)/2 /(2·w/2) = w(u_+−u_−)/2 ≤ (9/2)wu_+u_− ≤ 9u_+ℓ ≤ εℓ (as ℓ ≥ wu_−/2). So P(ε) with L = ℓ_1T/ℓ ≥ 1 gives the points of X. All bounds are uniform in c. ∎

## 8. Theorem E (two summands, p slightly larger than 1)

We follow [P] with the norm (|x|^p+|y|^p)^{1/p} and check that only strict inequalities and nondegenerate equations are used, uniformly in a, b. Notation of [P]; now w = w(p,c) = (1−h_c^p)^{1/p}, and "c-good" means |y| = h_c/√2, |x| = r ≤ w/√2, with distances 1 in the new norm.

*Join (Lemma 1 of [P]).* Different blocks have x-distance w and y-distance h_c, and w^p+h_c^p = 1. Unchanged. *Reduction (section 2 of [P]).* Unchanged, given (E1), (E2) below; for b = a one takes a pairs and the point y = 0, |x| = (1−2^{−p})^{1/p}, which works as r² ≤ w²/2 < (1−2^{−p})^{2/p} (because w^p = 1−2^{−p/2} < 1−2^{−p}).

*(E1) Lemma 2 of [P].* Let g = (1−((h²+h'²)/2)^{p/2})^{1/p}, w' = w(p,c+1). We need g² − w²/2 − w'²(β−1)/(2β) ≥ 0 for β ≤ 5 if c ≥ 3 and β ≤ 4 if c = 2. For p = 1 the left side is ≥ w²/1000 (Lemma 7(e)). With ν = 1/c, w^p/ν = (1−(1−ν)^{p/2})/ν extends continuously and positively to ν = 0, and likewise w'^p/ν, g^p/ν. So (left side)/w² extends to a continuous function of
(ν,p) ∈ [0,½]×[1,2], positive on the compact set {(ν,1): ν ∈ [0,1/3] ∪ {½}}, hence positive for all these ν and p ∈ [1,p_1].

*(E2) Special blocks for c = 2, 3, 4, 6.* Replace (1−|x_i−x_j|)² by (1−|x_i−x_j|^p)^{2/p}. The symmetry reductions are the same. The two equations in (shape parameter, R) are, near the certified solution for p = 1, continuously differentiable in the two variables, with derivatives continuous in p (the positions are distinct there; |B_1| ≠ 0, since otherwise
A_1 = 0, against A_1−|B_1| < 0). The strict Krawczyk inclusion of [P] shows that the Jacobian is invertible at the solution. By the implicit function theorem there is a solution for p near 1, and the finitely many strict inequalities persist. The types are the same.

*(E3) Special blocks for c = 5 and c ≥ 7.* As in [P], q = (c+1)/2 ≥ 3 for odd c, q = (c+2)/2 ≥ 5 for even c, and the 6 positions with angles 2πλ/3 ± θ. Let ν = 1/q ∈ (0,1/3] and write R^p = Uν, 0 ≤ U ≤ 1/3. For p ∈ [1,2] and 0 ≤ d ≤ 2, Uνd^p ≤ 4/9. Put Y(d) = (1−(1−Uνd^p)^{2/p})/ν; it extends to ν = 0 by (2/p)Ud^p, is continuous in (U,θ,ν,p), and
twice continuously differentiable in U with continuous derivatives. Let Y_k = Y(d_k), Y_* = Y(√3), ẑ = Y_0+ωY_1+ω²Y_2. The matrix D has the same invariant subspaces as in [P]. Its eigenvalues on 1^⊥ are: −1 (vectors with sum 0 on every position); q−1−qy_* ± q|z| = −1+Y_* ± |ẑ| (each for both characters ω^{±λ}); −1−2Y_*+ΣY_k (the vector ε).
The row sums give 1−2s² = νΛ with Λ = (1+ΣY_k+2Y_*)/6.
So the equation to solve is Ĥ := |ẑ|+Y_* = 1. As Y = 0 for U = 0, ẑ = Uz̃ with z̃ continuous and C¹ in U.
 At p = 1 we have R = Uν, z̃ = 2ζ+3Re^{−2iθ}, |z̃| ≥ 2−3R > 0, and [P] shows ∂Ĥ/∂U ≥ 2√3+2−12R > 4 and Ĥ(1/3) > 1.5, for all θ ∈ [0,π/6] and ν ∈ [0,1/3] (ν = 0 as a limit). By compactness there is p_2 > 1 such that for 1 ≤ p ≤ p_2, uniformly in θ, ν: z̃ ≠ 0, ∂Ĥ/∂U > 0, Ĥ(1/3) > 1. So there is a unique solution U = U(θ,ν,p) ∈ (0,1/3), continuous in all variables.
 At p = 1 the ε-eigenvalue at the solution is −1+U(2σ−4√3) < −0.64; so (smaller p_2) it is negative for all p ≤ p_2. Also −2|ẑ| < 0. So D is negative semidefinite on 1^⊥ with a kernel of dimension exactly 2, as in [P], and we get blocks of type (3,6q−3), with s continuous in θ.
 *Intermediate value argument.* We need θ with 1−2s² = 1/c, i.e. Λ = q/c. At θ = 0: Y_0 = 0, Y_1 = Y_2 = Y_*, ẑ = −Y_*, so Y_* = ½ and Λ = ½ exactly, for every p; and ½ < q/c. At θ = π/6 and p = 1: (6) and the line after it in [P] read (2+2√3)U−6νU² = 1, Λ = ½+2U/3. So U > 0.1830 and Λ > 0.6219, while q/c ≤ 0.6 for odd c and for even c ≥ 10; for c = 8,
q = 5: U > 0.19 and Λ > 0.6266 > 0.625 = q/c. The difference Λ−q/c at θ = π/6 is thus ≥ 0.0016 for p = 1, uniformly in c, and by uniform continuity of Λ(π/6,ν,p) positive for p ≤ p_3. So θ exists.
 *Radius.* We need R ≤ w/√2, i.e. U^{1/p}/(w^p/ν)^{1/p} ≤ 1/√2, where w^p/ν (a function of ν, p and the parity of c, since 1/c = ν/(2−ν) or ν/(2−2ν)) is continuous and positive up to ν = 0. If this failed for p_n → 1 with some ν_n and solutions θ_n of Λ = q/c, a limit point (θ,ν) would satisfy Λ = q/c at p = 1 and R/w ≥ 1/√2 (R/w meaning U/(w/ν)). But the computation in [P]
(see Lemma 6) gives U/(w/ν) ≤ 0.61 for all such (θ,ν), including ν = 0, where it reads: Y(d) = 2Ud, 1 = Ĥ = U(2√3+2|ζ|), ½ = Λ = 1/6+U(σ+2√3)/3 = U(√3+(|ζ|+σ)/3) ≥ 3.39U, and w/ν = ¼, so U/(w/ν) ≤ 0.6. This is a contradiction.

Let p_0 be the least of the finitely many thresholds. ∎

*Why this stops before p = 2.* At p = 2 every equidistant set with a+b+1 points is a regular simplex, and there an h_c-good block must have type proportional to (1,c−1). So blocks with a different ratio, on which the method rests, need ever larger x-dimension as p → 2, while the number of leftover clusters allowed in (E1) grows. We did not find a family that covers all p < 2.

## 9. More than d+1 points for p = 1 (small cases, certified)

`certify_direct.py extras` proves the following lower bounds for the maximal number of equidistant points (upper bounds are not discussed; a failed search for one point more is no evidence).

| space (l_1 sum) | certified | d+1 | | space | certified | d+1 |
|---|---|---|---|---|---|---|
| E^1⊕E^b, b = 2,3,4 | b+3 | b+2 | | E^2⊕E^2⊕E^2 | 10 | 7 |
| E^2⊕E^b, b = 2,3,4 | b+4 | b+3 | | E^3⊕E^3⊕E^3 | 13 | 10 |
| E^a⊕E^a, a = 3,4,5,6,8 | 2a+2 | 2a+1 | | E^4⊕E^4⊕E^4 | 16 | 13 |
| | | | | E^5⊕E^5⊕E^5 | 20 | 16 |

The first line agrees with Ling's result for E^1 ⊕_1 E^{d−1} quoted in Swanepoel's survey.

## 10. Checks, weak points, obstructions

**Scripts** (python-flint, numpy, scipy; shared environment). `check_triangles.py` (seconds; ends with `ALL TRUE`); `certify_blocks.py` (seconds; `ALL CERTIFIED`); `certify_direct.py planes`, `line`, `extras`, `triples 24` (minutes; each ends with `ALL CERTIFIED`; log in `certify_direct.log`). `kraw.py` holds the Krawczyk test. The numbers in the scripts are doubles only as exact
centres and preconditioners; every inclusion is tested in ball arithmetic. A deliberately perturbed centre (one coordinate moved by 10^{−6}) is rejected.

**Evidence only:** `float_assembly.py` builds the points for Theorem A (25 cases), Theorem B(ii) (m ≤ 8, b < 70), Theorem C(iii) with b ≥ a+2 (1896 cases, four different planes X, following the case distinction of 5.3) and with b ∈ {a,a+1} (12 ≤ a ≤ 30), and checks all dimensions and distances; the worst error is 3.4·10^{−14}. Theorems D and E were not tested numerically.

**Steps most worth refereeing.** (1) Proposition 10: the reduction to the Schur complement and the constants in the fixed-point step. (2) The case list in 5.3 and its match with the pairs in Lemma 7(b), (c); some inequalities there are equalities in excluded neighbouring cases, e.g. S_1,S_2,T_1. (3) The uniformity in c (up to c = ∞) in 7.2 and in (E3).
(4) The ball-arithmetic code. (5) The results depend on the special blocks of [P].

**Obstructions met.**
- *Orthogonal joins need equal radius vectors.* If two types of blocks with radii r, r' (vectors over the k summands) are both used at least twice in orthogonal position, then Σ√2r_j = Σ√2r'_j = 1 and Σ√(r_j²+r'_j²) = 1; since √(s²+t²) ≥ (s+t)/√2 with equality only for s = t, r = r'. So for E^n ⊕_1 E^n ⊕_1 E^n with n large, clusters in one summand
 do not suffice; one needs blocks that are spherical with prescribed radii in all three summands. Numerically such blocks exist (for instance 6, 7, 8, 9 points in dimensions (2,2,2), (3,2,2), (3,3,2), (3,3,3), all radii 1/(3√2)), so any *fixed* range of ratios a_1:a_2:a_3 looks accessible by finitely many certificates. What is missing for k = 3
 is a family of blocks for all ratios, i.e. two-parameter families uniform up to the degenerate ratios.
- *Adding one dimension and one point at a time fails:* from a given equidistant set of full size there is often no further point (seen numerically already in dimension 5 and more; compare the small maximal equilateral sets in the literature).
- *Simplices of maximal volume among those of diameter 1* are not always equidistant (numerically, for E^2 ⊕_1 E^4 and E^1 ⊕_1 E^1 ⊕_1 E^2), so that variational approach does not work directly.
- *The argument for 2 ≤ p ≤ 4 by conditional positive definiteness* gives, for p < 2, only a lower bound for circumradii, not the upper bound needed.
