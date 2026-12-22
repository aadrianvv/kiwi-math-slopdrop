# The regular triangle has the largest perimeter among reduced spherical polygons of given thickness below π/2

*AI-generated research draft. It has not been peer reviewed.*

**Source question.** M. Lassak, *Spherical geometry: a survey on width and thickness of convex bodies*, [arXiv:2012.13652v3](https://arxiv.org/abs/2012.13652), Problem 5, p. 24 (first posed as a conjecture in *Reduced spherical polygons*, Colloq. Math. 138 (2015), 205–216):

> "Is it true that the perimeter of every reduced spherical polygon of thickness below π/2 is less than or equal to that of the regular spherical triangle of the same thickness? Is the maximum value attained only for this regular spherical triangle?"

**Verdict: SOLVED (both quoted questions: yes), with one computer-assisted step.** Two elementary inequalities in four real variables (Lemmas 10 and 11) are certified by a short interval-arithmetic script (`verify_boxes.py`, under a second). Everything else is written out below.

**Theorem.** Let 0 < ω < π/2 and let V be a reduced spherical polygon of thickness ω that is not a regular triangle. Then perim(V) is strictly less than the perimeter of the regular spherical triangle of thickness ω.

**Not claimed.** The third question of Problem 5 (the minimum) is due to Liu and Chang, [arXiv:2204.06317](https://arxiv.org/abs/2204.06317). Thickness exactly π/2 is due to Chang, Liu and Su (Results Math. 75 (2020), 135). Nothing is claimed about reduced bodies that are not polygons, or about the hyperbolic plane.

---

## 0. Definitions, facts used, notation

A *lune* is the intersection of two hemispheres with different, non-antipodal centres; its thickness is the distance between the midpoints of its two bounding semicircles. The thickness Δ(C) of a convex body C is the least thickness of a lune containing C. C is *reduced* if every convex body properly contained in C has smaller thickness.

**Facts from Lassak 2015** (Theorem 3.2, Corollaries 3.6 and 3.8; quoted in arXiv:2204.06317 as Lemmas 2.1, 2.3, 2.5 and in the survey as Theorem 13, Corollaries 6, 8, 10).

- (L1) A reduced spherical polygon of thickness ω < π/2 has an odd number n of vertices v_1,…,v_n (counterclockwise). The projection t_i of v_i on the great circle of the opposite side v_{i+(n−1)/2}v_{i+(n+1)/2} lies in the relative interior of that side, and |v_i t_i| = ω.
- (L2) With i' = i+(n+1)/2, the arcs v_i t_i and v_{i'} t_{i'} cross at a point o, and the right triangles v_i o t_{i'} and v_{i'} o t_i are congruent.
- (L3) Each arc v_i t_i halves the perimeter of V.
- (L4) The only reduced triangles are the regular ones.

So for n ≥ 5 we must show a strict inequality.

**Chain notation.** Order the *chords* v_i t_i by L_j = chord of the vertex number j(n+1)/2 (mod n), j = 1,…,n; consecutive chords are the pairs in (L2). Indices j are mod n. Let o_j be the crossing point of L_j and L_{j+1} and φ_j the angle ∠v_i o_j t_{i'} there. The right triangle v_i o_j t_{i'} (right angle at t_{i'}) has angle φ_j at o_j, adjacent leg b_j, hypotenuse c_j and opposite leg F_j; b_j + c_j = ω because |o_j t_{i'}| = |o_j t_i|. Here b_j, c_j, F_j > 0 and cos φ_j = tan b_j / tan c_j > 0, so 0 < φ_j < π/2.

Every side of V is cut by the foot t on it into two arcs, and by (L2) each such arc is a leg opposite to the crossing angle in one of these triangles. The j-th pair of triangles accounts for two of the 2n arcs, both of length F_j. So

 perim(V) = 2 Σ_j F_j. (0.1)

Put s_j = (c_j − b_j)/2, so c_j = ω/2 + s_j, b_j = ω/2 − s_j. Put T = tan(φ/2). From tan b/tan c = (sin(c+b) − sin(c−b))/(sin(c+b) + sin(c−b)) and cos F = cos c/cos b,

 sin 2s = sin ω · tan²(φ/2), tan²(F/2) = tan(ω/2) · tan s. (0.2)

So s = s(φ) and F = F_ω(φ) are functions of φ (and ω), increasing in φ.

For φ ∈ [0, π/3] define

 x(φ) = 3 tan²(φ/2) ∈ [0,1], S(φ) = φ − (4/3) arccos √(cos φ).

x is convex (x'' = (3/2)(1+T²)(1+3T²)), with x(0)=0, x(π/3)=1, so x(φ) ≤ 3φ/π. Constants:

 s₀ = ½ arcsin(1/3) = 0.16991845…, s₁ = √2/8 = 0.17677669….

Write Φ = Σφ_j, E = Φ − π, X = Σ_j x(φ_j).

**Position of the crossing points on a chord.** On L_j, the point o_j is at distance c_j from the vertex end, and o_{j−1} is at distance c_{j−1} from the vertex end (by the congruence in (L2)). Let N be the pole and d the unit direction of a line that starts at L_1 and turns counterclockwise about o_1 by φ_1 until it is L_2, then about o_2 by φ_2 until it is L_3, and so on. The turn about o_j carries the vertex end of L_j to the foot end of L_{j+1}. So d_j = σ_j·(direction vertex→foot) with σ_{j+1} = −σ_j, and the signed displacement from o_{j−1} to o_j in direction d_j is

 δ_j = σ_j (s_j − s_{j−1}). (0.3)

After the n turns the line is L_1 again, with d and N reversed (n is odd). We extend all sequences by d_{j+n} = −d_j, σ_{j+n} = −σ_j, s_{j+n}=s_j, o_{j+n} = o_j.

---

## 1. φ_j ≤ π/3

**Lemma 1.** φ_j ≤ π/3 for all j.

*Proof.* (Compare Lemma 2.9 of arXiv:2204.06317.) Let v = v_i, v' = v_{i'}, t = t_i, t' = t_{i'}, o = o_j. Let α = ∠t'vt, β = ∠tvv' and a = |vt'| = |tv'| = F_j. The triangle v o v' is isosceles, so the angle at v' between v'v and v't is η = α+β too. In the right triangle v t v', cos η = cos ω sin β > 0, so η < π/2. Hence the lines vt' and v't meet at a point u on the side of vv' containing t and t', and u v v' is isosceles with base angles η and legs |uv| = |uv'| < π/2. By convexity the boundary arc of V from t' to t lies in the triangle t'ut, so its length is at most 2z, z = |ut| = |ut'|. The boundary arc from v' to v has length at least c' = |vv'|. By (L3) applied to both chords, these two arcs have equal length (each is half the perimeter minus a). So c' ≤ 2z.

Suppose α < β. In the right triangles vtu and vtv' with common leg ω we get tan z = sin ω tan α < sin ω tan β = tan a, so z < a, and cos|uv| = cos ω cos z > cos ω cos a = cos c', so z + a = |uv| < c' ≤ 2z < z + a, a contradiction. So α ≥ β.

In the right triangle v o t', cos c_j = cot α cot φ_j. In half of the isosceles triangle v o v' (apex angle π − φ_j), cos c_j = cot β tan(φ_j/2). As cot α ≤ cot β and cos c_j>0, cot φ_j ≥ tan(φ_j/2), i.e. 3T² ≤ 1. ∎

## 2. Reduction to an inequality between E and ΣS

For the regular triangle of thickness ω the three φ's are equal to π/3 (three concurrent altitudes), so its perimeter is 6F_ω(π/3).

**Lemma 2.** For 0<ω<π/2 and 0 ≤ φ ≤ π/3, F_ω(φ)/F_ω(π/3) ≤ F_{π/2}(φ)/F_{π/2}(π/3) = arccos√(cos φ)/(π/4).

*Proof.* Put u = tan(F/2), U = u², τ = tan²(ω/2) ∈ (0,1]. Eliminating s from (0.2): tan s = U/√τ, sin 2s = 2U√τ/(τ+U²), sin ω = 2√τ/(1+τ), so

 T² = U(1+τ)/(τ+U²). (2.1)

For ω = π/2 we have b+c = π/2, so cos φ = tan²b and cos F = cos c/cos b = tan b. So F_{π/2}(φ) = arccos√cos φ and F_{π/2}(π/3) = π/4.

Fix T and differentiate (2.1) in τ. One gets T²(1+2U U') = U'(1+τ)+U, and with T² − U = U(1−U²)/(τ+U²), (1+τ) − 2T²U = (1+τ)(τ−U²)/(τ+U²):

 U' = U(1−U²)/((1+τ)(τ−U²)), ∂_τ log F = (1/(2(1+τ))) · G(u), G(u) = u(1−u²)/(arctan u · (τ−u⁴)).

(F = 2 arctan u, F' = 2u'/(1+u²), u'/u = U'/(2U).) Let U* be the value of U at φ = π/3: 3U*(1+τ) = τ + U*², so U* < 1/3 and τ = (3U*−U*²)/(1−3U*) ≥ (3U−U²)/(1−3U) for 0<U≤U*. In particular τ > U². We claim G is decreasing on (0, √U*]. Divide its logarithmic derivative by u:

 (1/U)(1 − u/((1+U) arctan u)) − 2/(1−U) + 4U/(τ−U²).

- arctan u ≤ u(1 − U/3 + U²/5) gives (1+U)arctan u/u ≤ 1+UQ with Q = 2/3 − 2U/15 + U²/5 ≤ 2/3. So the first term is ≤ Q/(1+UQ) ≤ 2/3.
- τ − U² ≥ U(3−2U+3U²)/(1−3U), so the last term is ≤ 4(1−3U)/(3−2U+3U²) ≤ 4/3.

The sum is ≤ 2 − 2/(1−U) < 0. So ∂_τ log(F_ω(φ)/F_ω(π/3)) > 0 for 0<φ<π/3, and the ratio is largest at τ = 1. ∎

**Corollary 3.** Suppose n ≥ 5 and perim(V) ≥ 6F_ω(π/3). Then E ≥ Σ_j S(φ_j).

*Proof.* Let κ = F_ω(π/3)/(π/3). By (0.1), ΣF_j ≥ 3F_ω(π/3) = πκ. By Lemma 2, F_j/κ ≤ (π/3)(4/π) arccos√cos φ_j = φ_j − S(φ_j). So π ≤ Σ(φ_j − S(φ_j)) = π + E − ΣS(φ_j). ∎

**Properties of S.** With f(φ) = arccos√cos φ and c = sec φ: f' = ½√(1+c), f'' = ¼ c√(c−1) ≥ 0. So S is concave on [0,π/3], S(0) = S(π/3) = 0, S > 0 in between, and S(φ)/φ is decreasing.

The rest of the proof shows that **E < ΣS(φ_j) whenever n ≥ 5**.

## 3. Size of s

**Lemma 4.** With s* = s(π/3) = ½ arcsin(sin ω/3): (a) s_j ≤ s* x_j ≤ s₀ x_j, x_j = x(φ_j). (b) |s_i − s_k| ≤ s₁|x_i − x_k|, and s_j ≤ s₁x_j. (c) x_j ≤ s_j/(sin ω/6) ≤ K x_j with K = 3 arcsin(1/3) = 1.0195….

*Proof.* s = ½ arcsin(q x), q = sin ω/3 < 1/3, 0≤x≤1. As a function of x it is convex and vanishes at 0, which gives (a). Its derivative is ½q/√(1−q²x²) ≤ ½·(1/3)/√(8/9) = √2/8, which gives (b). For (c): arcsin y ≥ y gives the left part; s ≤ s*x and s*/(sin ω/6) = arcsin(q)/q ≤ 3 arcsin(1/3) give the right part. ∎

## 4. Bounds for the excess E

Let N(θ), 0≤θ≤Φ, be the pole of the turning line of Section 0, parametrised by total angle turned. While the line turns about o_j, N runs along the great circle with pole o_j at unit speed. So N(θ) is a path of length Φ from N(0) to −N(0). (In particular Φ ≥ π, E ≥ 0.)

**Lemma 5.** Let p be a unit vector with p·o_j > 0 for all j. Put n(θ) = p·N(θ), f(θ) = p·o_j on the j-th interval. Then n² < 1 and ∫₀^Φ f/(1−n²) dθ = π. Hence Σ_j φ_j (p·o_j) ≤ π. Moreover, the longitude of N about the axis p changes by Λ_j ∈ [φ_j cos r_j, φ_j/cos r_j] on the j-th interval, r_j = |p o_j|, and ΣΛ_j = π.

*Proof.* N(θ) ⊥ o_j on the j-th interval, so N = ±p is impossible and n² < 1. The derivative of the longitude is p·(N×N')/(1−n²), and N×N' = ±o_j with a sign that does not depend on j or θ (the line always turns counterclockwise about its pivot). So, up to a global sign, the total longitude change is I(p) = ∫ f/(1−n²) dθ > 0. As N(Φ) = −N(0), I(p) is an odd multiple of π. The set D = {p : p·o_j>0 ∀j} is the intersection of S² with a convex cone, hence connected, and I is continuous on D. So I is constant on D.

To compute it, take p₀ with V in the open hemisphere centred at p₀; then p₀ ∈ D since o_j ∈ V. In the gnomonic (central) projection to the tangent plane at p₀, V is a bounded convex polygon and the line with pole N has normal direction equal to the component of N orthogonal to p₀. So I(p₀) is the total turning of the planar direction d̄ of the line. The line always meets the interior of V; let P, Q be its two intersection points with ∂V, d̄ pointing from P to Q. During the turn about o_j from L_j to L_{j+1} the endpoints move counterclockwise, one from v_i to t_{i'} along the side v_iv_{i+1}, the other from t_i to v_{i'}. After n turns P and Q have been exchanged; after 2n turns each has gone once around ∂V. (The end that starts at v_1 passes v_1 → next foot → next vertex …, i.e. all 2n points v_i, t_i in their cyclic order: it moves from v_i to t_{i'}, which is the next marked point after v_i, and from t_i to v_{i'}, the next marked point after t_i.) At every moment arg d̄ lies strictly between arg e(P) and arg e(P)+π, where e(P) is the counterclockwise direction of the edge at P. Over 2n turns arg e(P) increases by 2π, so arg d̄ increases by a multiple of 2π that differs from 2π by less than π, i.e. by 2π. The second n turns repeat the first with d̄ reversed. So I(p₀) = π.

Finally f ≤ f/(1−n²), and |n| = sin h, where h is the distance from p to the line; h ≤ r_j since the line passes through o_j. So cos r_j ≤ f/(1−n²) = cos r_j/cos²h ≤ 1/cos r_j. ∎

**Lemma 6 (centroid bound).** Let d_{jk} = |o_jo_k| and assume all d_{jk} < π/2. Then Φ² − π² ≤ Σ_{j<k} φ_jφ_k d_{jk}².

*Proof.* Let m = Σφ_jo_j. Then m·o_k > 0, so Lemma 5 applies to p = m/|m| and gives |m| = Σφ_j p·o_j ≤ π. So π² ≥ |m|² = Σ_{j,k}φ_jφ_k cos d_{jk} = Φ² − 2Σ_{j<k}φ_jφ_k(1−cos d_{jk}) ≥ Φ² − Σ_{j<k}φ_jφ_kd_{jk}². ∎

**Lemma 7 (cap bound and a priori bound).** (a) All o_j lie in a cap of radius R ≤ ½Σs_j ≤ ½s₀X, with R < π/2. If p is its centre, E ≤ Φ(1 − cos R). (b) Φ < 1.036π. So E < 0.1132, X ≤ 3Φ/π < 3.11, ½s₀X < 0.265, and d_{jk} < 0.53.

*Proof.* The closed polygon o_1o_2…o_n has length Σ|δ_j| = Σ|s_j−s_{j−1}| ≤ 2Σs_j =: P. By Lemma 4(a) and x ≤ 3φ/π, Σs_j ≤ s₀X ≤ 3s₀Φ/π.

*First bound for Φ.* The interior angle of V at each vertex is the sum of the angles, at that vertex, of the two right triangles of (L2) with a hypotenuse there. Let θ_j be the acute angle at the vertex in the triangles of the j-th pair and T_j = φ_j + θ_j − π/2 the area of that triangle. Each pair contributes θ_j at two vertices, so 0 < area(V) = 2Σθ_j − (n−2)π = 2ΣT_j − 2Φ + 2π, i.e. Φ < π + ΣT_j. The right triangle lies in the circular sector of angle φ_j and radius c_j about o_j, so T_j ≤ φ_j(1−cos c_j). Also c_j ≤ ω/2 + s* ≤ π/4 + s₀ = arccos(1/√3) (ω/2+½arcsin(sin ω/3) is increasing in ω; at ω=π/2 it is the circumradius of the octant). So Φ/√3 < π, Φ < √3π.

*Cap.* So P ≤ 6√3 s₀ < 1.77. A closed curve of length P < π on S² lies in a cap of radius P/4: let a, b halve the curve, m the midpoint of ab; for x on the curve let x' be its image under the half-turn about m. Then 2|xm| = |xx'| ≤ |xa| + |ax'| = |xa| + |xb| ≤ P/2 (all these distances are < π/2, so 2|xm| = |xx'| is correct). This gives R ≤ P/4 ≤ ½Σs_j, and p·o_j ≥ cos R > 0. Lemma 5 gives Φcos R ≤ π, which is (a).

*Iteration.* With ρ = Φ/π and R ≤ (3s₀/2)ρ, we have ρ ≤ 1/cos(0.254878ρ). Starting from ρ ≤ √3 and iterating the increasing right-hand side: ρ ≤ 1.1061, 1.0412, 1.0363, 1.0360, 1.0360 (rounded up; the limit is 1.03590). So E < 0.0360π < 0.1132. The rest follows; d_{jk} ≤ P/2 ≤ s₀X < 0.53. ∎

## 5. The case X ≤ 2.12

**Lemma 8.** (a) S(φ) ≥ λ(3φ/π − x(φ)) on [0,π/3] with λ = 0.0598. (b) If X ≤ 2.12, then E < ΣS(φ_j).

*Proof.* (a) Let k(φ) = S(φ) − λ(3φ/π − x(φ)); k(0) = k(π/3) = 0 and k'(0) = 1 − (4/3)(1/√2) − 3λ/π = 0.05719… − 0.05710… > 0. With c = sec φ ∈ [1,2]: x'' = 3·2c(2c−1)/(c+1)², (4/3)f'' = c√(c−1)/3, k'' = λx'' − (4/3)f''. The ratio ((4/3)f'')/x'' = √(c−1)(c+1)²/(18(2c−1)) is increasing in c: its logarithmic derivative is 1/(2(c−1)) + 2/(c+1) − 2/(2c−1) = 1/(2(c−1)) − 2(2−c)/((c+1)(2c−1)), positive because (c+1)(2c−1) − 4(c−1)(2−c) = 6c² − 11c + 7 has negative discriminant (−47). So k'' is first positive and then possibly negative: k is convex and then concave. On the convex part k ≥ 0 since k(0)=0, k'(0)>0; on the concave part k is ≥ 0 at both ends. So k ≥ 0.

(b) By Lemma 7, E ≤ (π+E)R²/2 with R ≤ ½s₀·2.12 < 0.180114, so E ≤ 0.016221(π+E) < 0.05097 + 0.01623E. By (a), ΣS ≥ λ(3Φ/π − X) ≥ 0.0598(0.88 + 3E/π) > 0.05262 + 0.0571E. ∎

## 6. Distances between crossing points

Fix i < k < i+n (lifted indices). Put z_i = 0 and z_l = Σ_{i<m≤l}δ_m.

**Lemma 9 (unrolling).** |o_io_k| ≤ |z_k − z_i| + Σ_{i<l<k}φ_l|z_k − z_l|, and the same with |z_l − z_i| in place of |z_k − z_l|. Moreover

 z_k − z_i = σ_is_i + σ_ks_k + 2Σ_{i<l<k}σ_ls_l. (6.1)

*Proof.* For i ≤ m < k let Q_m be the point on the great circle L_{m+1} at signed distance z_k − z_m from o_m in direction d_{m+1}. Then Q_{k−1} = o_k, and Q_i is at distance ≤ |z_k−z_i| from o_i. The point Q_{m−1} lies on L_m at signed distance z_k−z_m from o_m, and Q_m is obtained from it by the rotation about o_m through φ_m. So |Q_{m−1}Q_m| ≤ φ_m|sin(z_k−z_m)| ≤ φ_m|z_k−z_m|. Sum over i<m<k. The second form follows by reading the chain backwards. (6.1) is (0.3) summed by parts, using σ_l − σ_{l+1} = 2σ_l and −σ_{i+1}=σ_i. ∎

**Big and small pivots.** Let n ≥ 5. Let φ_1 ≥ φ_2 ≥ φ_3 denote from now on the *three largest* of the φ's, x_1 ≥ x_2 ≥ x_3 their x-values; call these pivots 1, 2, 3 *big* and all others *small*. Let μ > 0 be the sum of the small φ's, so

 φ_1+φ_2+φ_3+μ = π+E, Σ_{i≤3}(π/3−φ_i) = μ − E ≤ μ. (6.2)

Every small φ_k is ≤ m := min(φ_3, μ). Since x(φ)/φ is increasing and S(φ)/φ decreasing, with r := x(m)/m,

 x_k ≤ rφ_k for small k, Σ_small x_k ≤ rμ, Σ_small S(φ_k) ≥ μS(m)/m. (6.3)

In the cyclic order of the n pivots the three big ones are separated by three *gaps* containing g_1,g_2,g_3 ≥ 0 small ones. As n = 3+g_1+g_2+g_3 is odd, either all three g's are even, or exactly two are odd.

## 7. Two odd gaps are impossible

**Lemma 10 (computer-assisted).** If X ≥ 2.12 and E ≥ ΣS(φ_j), then the three gaps are even.

*Proof.* Let p, R be as in Lemma 7 and project centrally to the tangent plane at p. Let d̄_j be the planar unit direction of L_j and λ_j its argument. By Lemma 5, λ_{j+1} − λ_j = Λ_j ∈ [φ_jcos R, φ_j/cos R], ΣΛ_j = π, d̄_{j+n} = −d̄_j. For arcs inside the cap of radius R, the projection multiplies lengths by a factor in [1, 1/cos²R]. So the planar image of o_{j−1}o_j is the vector δ_j(1+ε_j)d̄_j, 0 ≤ ε_j ≤ tan²R. The image polygon is closed: Σδ_j(1+ε_j)d̄_j = 0, so |Σ_jδ_jd̄_j| ≤ tan²R Σ|δ_j| ≤ 2tan²R Σs_j. Summing by parts (the boundary terms agree because σ and d̄ both change sign after n steps), Σδ_jd̄_j = Σσ_js_j(d̄_j+d̄_{j+1}) = Σ 2σ_js_jcos(Λ_j/2)e(ψ_j), where e(ψ) is the unit vector of argument ψ and ψ_j = λ_j+Λ_j/2. So

 |Σ_jσ_js_jcos(Λ_j/2)e(ψ_j)| ≤ tan²R Σ_js_j. (7.1)

Suppose two gaps are odd. Let Z be the big pivot between the two odd gaps, A and B the next big ones after Z in the order; the gap AB is even. Take σ_Z = +1. Then σ_A = +1 (odd gap) and σ_B = −1 (even gap). Let γ_{ZA}, γ_{AB}, γ_{BZ} be the sums of Λ over the gaps. Then ψ_A − ψ_Z = a := (Λ_Z+Λ_A)/2+γ_{ZA}, ψ_B − ψ_Z = π − b with b := (Λ_B+Λ_Z)/2+γ_{BZ}. Project (7.1) on e(ψ_Z), and divide by sin ω/6. With y_j = s_jcos(Λ_j/2)/(sin ω/6) and Lemma 4(c):

 y_Z + y_Acos a + y_Bcos b ≤ K(Σ_small x_k + tan²R·X) ≤ K(rμ + tan²R·X). (7.2)

Since a + b = π − (Λ_A+Λ_B)/2 − γ_{AB} ≤ C := π − (Λ_A+Λ_B)/2, we have cos b ≥ cos(C−a). The function g(a) = y_Acos a + y_Bcos(C−a) satisfies g'' = −g. The variable a ranges in an interval from a₀ = (Λ_Z+Λ_A)/2 to C − (Λ_B+Λ_Z)/2, whose length is π − Λ_Z − Λ_A − Λ_B, the total Λ of the small pivots. If this length is < π/2 and g is positive at one of the two ends, then g has no interior local minimum with a negative value (such a trough is at distance > π/2 from every point where g > 0), and where g>0 it is concave; so its minimum is at an end. So (7.2) is contradicted if at both ends

 y_Z + g > K(rμ + tan²R·X), (7.3)

the ends being (a,b) = ((Λ_Z+Λ_A)/2, π−Λ_A−(Λ_B+Λ_Z)/2) and the same with A and B exchanged.

Here x_jcos(Λ_j/2) ≤ y_j ≤ Kx_jcos(Λ_j/2), Λ_j ∈ [φ_jcos R, φ_j/cos R], R ≤ ½s₀X, X ≤ min(x_1+x_2+x_3+rμ, 3.11). So (7.3), for each choice of Z and of the end, is an inequality in the four variables φ_1,φ_2,φ_3,μ. The script `verify_boxes.py P` proves it, together with the two side conditions, for all values with 0≤φ_3≤φ_2≤φ_1≤π/3, 0≤μ≤3.5, 0≤E≤0.1132, subject to the necessary conditions x_1+x_2+x_3+rμ ≥ 2.12, E ≤ (π+0.1132)(1−cos(½s₀X)) (Lemma 7) and E ≥ ΣS(φ_i)+μS(m)/m (hypothesis and (6.3)). ∎

## 8. Three even gaps

**Lemma 11 (partly computer-assisted).** If n ≥ 5, X ≥ 2.12 and the three gaps are even, then E < ΣS(φ_j).

*Proof.* Suppose E ≥ ΣS(φ_j).

**8.1 Distances.** Measure all distances in units of s₁ and put D_{jk} = d_{jk}/s₁. By Lemma 4(b) we may replace s_j by x_j and |s_i−s_k| by |x_i−x_k| in upper bounds. Let μ_g be the sum of the φ's in a gap g.

(i) *Two big pivots i<j (x_i ≥ x_j) separated by the gap g not containing the third.* The number of pivots between is even, so by (6.1) |z| ≤ |s_i−s_j|+2Σ_gs_l. The rotation terms, unrolled towards j, are Σ_{l∈g}φ_l(x_j+x_l+2Σ_{l'}x_{l'}) with l' between l and j, at most μ_gx_j + rΣ_l(φ_l²+2φ_lΣφ_{l'}) = μ_gx_j+rμ_g². So

 D_{ij} ≤ (x_i−x_j)+e_g, e_g ≤ μ_g(2r+x_j+rμ_g).

(ii) *A small pivot k in a gap g and a big pivot i at an end of g.* Let M be the sum of the φ's strictly between them. Unrolling towards k, D_{ki} ≤ x_i + x_k + 2rM + Σ_{l between}φ_l(x_k+x_l+2Σx_{l'}) ≤ x_i + r(φ_k+2M) + r(Mφ_k+M²) ≤ x_i+r(1+μ_g/2)(φ_k+2M), because M(M+φ_k) ≤ ½(2M+φ_k)μ_g. Now Σ_{k∈g}φ_k(φ_k+2M_k) = μ_g² and Σ_{k∈g}φ_k(φ_k+2M_k)² ≤ (4/3)μ_g³ (compare with (4/3)((M+φ)³−M³) term by term). With θ := rμ(1+μ/2) and h(c,t) := c²+2ct+(4/3)t²,

 Σ_{k∈g}φ_kD_{ki}² ≤ μ_gh(x_i,θ).

(iii) *A small pivot k in a gap g = (i,j) and the third big pivot l.* Go through one end, say j: D_{kl} ≤ D_{kj}+D_{jl}. By (i) and (ii) D_{kl} ≤ c+e_{(j,l)}+r(1+μ_g/2)(φ_k+2M_k) with c = x_j+|x_j−x_l|. As in (ii), and since e_{(j,l)}+rμ_g(1+μ/2) ≤ τ_{jl} := μ(2r+min(x_j,x_l)+rμ), we get Σ_{k∈g}φ_kD_{kl}² ≤ μ_gh(c,τ_{jl}). We use: gap (1,2), third pivot 3, through 2: c = 2x_2−x_3; gap (2,3), third pivot 1, through 3: c = x_1; gap (1,3), third pivot 2, through 3: c = x_2. In each case min(x_j,x_l) = x_3, so τ := μ(2r+x_3+rμ).

(iv) *Two small pivots.* In the same gap: D ≤ 2rμ_g(1+μ/2) ≤ 2θ, by the argument of (ii). In different gaps, through the common big end i: D ≤ 2x_i + 2θ ≤ 2x_1+2θ (by (ii), since φ_k+2M_k ≤ 2μ_g).

**8.2 Sum.** Sum φ_jφ_kD_{jk}² over all pairs.

- Big–big, by (i): Σ_{i<j}φ_iφ_j(c_{ij}+e_g)² with c_{ij} = x_i−x_j. Here Σ_ge_g ≤ e := μ(2r+x_2+rμ). So the sum is at most B := Σφ_iφ_jc_{ij}² + 2e·max(φ_iφ_jc_{ij}) + φ_1φ_2e².
- Small–big: at most μ·max(G_{12},G_{23},G_{13}), where
 G_{12} = φ_1h(x_1,θ)+φ_2h(x_2,θ)+φ_3h(2x_2−x_3,τ),
 G_{23} = φ_1h(x_1,τ)+φ_2h(x_2,θ)+φ_3h(x_3,θ),
 G_{13} = φ_1h(x_1,θ)+φ_2h(x_2,τ)+φ_3h(x_3,θ).
- Small–small: Σ over pairs in one gap of φφ is ≤ μ²/2, over pairs in different gaps ≤ μ²/3. So at most 2μ²θ² + (4/3)μ²(x_1+θ)².

Let W be the sum of these three bounds. Since s₁² = 1/32, Lemma 6 (applicable by Lemma 7) gives 2πE ≤ Φ²−π² ≤ W/32, i.e.

 E ≤ W/(64π). (8.1)

**8.3 Small μ (0 < μ ≤ 0.2), by hand.** By (6.2) each π/3−φ_i ≤ μ. The slope of x is at most x'(π/3) = 3T(1+T²) = 4/√3 < 2.3095, so x_1−x_3 ≤ 2.3095μ. Also r ≤ x(0.2)/0.2 < 0.15101, θ < 0.0333, e ≤ 1.3325μ, τ ≤ 1.3325μ.

- c_{12}+c_{23} = c_{13}, so Σc² ≤ 2c_{13}². B ≤ (π²/9)(2·2.3095²+2·1.3325·2.3095+1.3325²)μ² ≤ 20.41μ² ≤ 4.09μ.
- h(c,t) ≤ (c+2t/√3)². h(1,θ) < 1.069. In each G the remaining term has c ≤ 1+2.3095μ, so it is at most (1+2.3095μ+1.5387μ)² ≤ (1.7697)² < 3.132. So the small–big part is ≤ (π/3)(1.069·2+3.132)μ < 5.52μ.
- Small–small ≤ μ²(2·0.0333²+(4/3)·1.0333²) < 0.29μ.

So W < 9.9μ and E < 0.0493μ. On the other hand, concavity of S, S(0.2)/0.2 > 0.0555 and S(π/3−0.2)/0.2 > 0.100 give, by (6.2), ΣS(φ_j) ≥ 0.0555μ+0.100(μ−E). With E ≥ ΣS: E ≥ 0.1555μ/1.1 > 0.141μ. This is a contradiction, as μ>0.

**8.4 μ ≥ 0.1875, by computer.** The script `verify_boxes.py I` proves W/(64π) < ΣS(φ_i)+μS(m)/m, or E > W/(64π), for all φ_1≥φ_2≥φ_3 in [0,π/3] and 0.1875 ≤ μ ≤ 3.5 that satisfy the same necessary conditions as in Lemma 10. With (6.3) and (8.1) this contradicts E ≥ ΣS(φ_j). ∎

## 9. Conclusion

Let n ≥ 5 and suppose perim(V) ≥ 6F_ω(π/3). By Corollary 3, E ≥ ΣS(φ_j). By Lemma 8, X > 2.12. By Lemma 10 all three gaps are even. By Lemma 11, E < ΣS(φ_j), a contradiction. So perim(V) < 6F_ω(π/3). For n = 3, V is the regular triangle by (L4). This proves the Theorem and answers both quoted questions affirmatively. ∎

*Where the sign of the curvature enters.* In the bounds of Sections 1–4, which use spherical trigonometry throughout, in particular Lemma 2 and Lemma 5. The argument is not claimed to transfer to the hyperbolic plane, where the notes in this repository report that the extremal polygons change at large width.

---

## 10. The computer-assisted step

`verify_boxes.py` is a bisection over (e_1,e_2,e_3,μ), φ_i = π/3−e_i, with E = μ−e_1−e_2−e_3. Box corners are exact dyadic numbers. Every quantity is bounded by monotonicity from values at box corners, computed in Arb ball arithmetic (python-flint, 64 bits). A box is removed only if a necessary condition fails on the whole box or the wanted inequality is certified on the whole box. The run succeeds only if no box is left. Both inequalities hold with a visible margin (largest value of W/(64π)/ΣS found in floating point: about 0.83; smallest slack in (7.3) found, using only the first two necessary conditions: about 0.18), so few boxes are needed. As a test of the script itself, replacing 64π by 32π in (8.1) makes run `I` fail, as it should.

```
python verify_boxes.py I   ->  I VERIFIED {'discard': 1717, 'accept': 629, 'split': 2345} max depth 29
python verify_boxes.py P   ->  P VERIFIED {'discard': 3053, 'accept': 539, 'split': 3591} max depth 32
```

## 11. Checks (floating point: evidence only, not part of the proof)

- `check_geometry.py SEED COUNT` builds actual reduced 5-, 7- and 9-gons for ω = 0.05, 0.4, 0.9, 1.3, 1.5, 1.5705, confirms thickness and convexity from the vertices, and tests (0.1), Lemmas 1, 2, 4, 5, 6, 7, 9, the closure inequality (7.1) and the bound W of 8.2. Run `check_geometry.py 1 12` (about 3.5 minutes): 321 polygons, half of them started near the regular triangle; no violation. Largest perimeter ratio 0.9992, largest E/ΣS 0.066, largest Σφφd²/(s₁²W) 0.873 (must be ≤ 1). For X ≥ 2.12 all 50 polygons had even gaps, as Lemma 10 says.
- `search_max.py ω SEED n STARTS` maximises the perimeter over closed chains (local optimiser, many starts). For ω = 0.3, 1.0, 1.4, 1.57 (n=5) and ω = 1.57 (n=7) every maximum found is the degenerate limit in which all but three φ's tend to 0, with perimeter ratio → 1 from below. The largest excess E found is 0.0024 (n=5) and 0.0031 (n=7) at ω=1.57, far below what the proof has to exclude.

## 12. Steps most likely to be wrong

1. Lemma 5: that the total longitude is exactly π, and that this persists for every p with p·o_j > 0.
2. Lemma 10: the signs in (7.2), i.e. the parity bookkeeping σ_A = +, σ_B = −, and the endpoint argument for g.
3. 8.1–8.2: the bounds (ii), (iii) for sums over small pivots, and that the script's W is the W of the text.
4. The facts (L1)–(L3), which are quoted from Lassak 2015 (via the survey and arXiv:2204.06317), not reproved. The 2015 paper itself was not opened.

## 13. Literature searched (22 December 2026)

No solution of the maximum question was found. Read: arXiv:2012.13652v3 (Section 8), arXiv:2204.06317 (in full), arXiv:2509.12427 (in full). The journal version of Liu–Chang (Rocky Mountain J. Math. 56 (2026), 727) was seen only as an abstract; it claims the same results as the preprint (minimum perimeter, diameter, covering disk). *Extremal problems for spherical convex polygons* (Arch. Math. 118 (2022), 435) fixes the diameter π/2, not the thickness (abstract only). *Diameter and circumradius of reduced spherical polygons* (Beitr. Algebra Geom., 2023/2025) shows that the regular n-gon minimises diameter and circumradius (zbMATH review). Musielak's *Covering a reduced spherical polygon by a disk* and thesis arXiv:2409.07036 concern covering disks (review and summary). Also searched: web, arXiv listing, zbMATH Open, OpenAlex (including titles of works citing the 2015, 2020, Arch. Math. 2022 and arXiv:2204.06317 papers), Zenodo, hexagonmath.org. Not reached: full texts behind paywalls, MathSciNet.

---

## Remarks added after the review

An independent AI referee rederived every step of Sections 0–9 by hand and found no gap
([report](../lassak5-review/REPORT.md)). Verdict: **the theorem is correct as far as the referee can determine, and the
computer-assisted Lemmas 10 and 11 are correct.** This is not human peer review. The referee's remarks, which are part of
this document:

- **What is imported.** The wording of Problem 5, the facts (L1)–(L4) and the formula 2ΣF(φ_j) were confirmed in the
  survey (arXiv:2012.13652v3) and in Liu–Chang (arXiv:2204.06317). (L2) and (L3) follow from (L1) in two lines, so only
  (L1), and (L4) for n = 3, are really imported. **Lassak's 2015 paper is paywalled and was not opened** by the author or
  the referee, so its corollary numbers and its own proofs of (L1) and (L4) are unverified at source.
- **Lemma 5.** Correct for every reduced polygon, not only near-regular ones. It is global convexity of V that gives edge
  turning 2π and excludes star polygons (the referee's first sampler produced non-convex star polygons with larger
  perimeter, which are not reduced polygons).
- **Lemma 10 and Section 8.** The parity signs and the endpoint claim are correct; the W in `verify_boxes.py` is the W of
  the text. In 8.3 the total before rounding is about 9.89 (the rounded terms sum to exactly 9.90). The docstring of
  `verify_boxes.py` should say Lemmas 10 and 11, not 9 and 10.
- **Second certificate.** The referee's `indep_boxes.py`, written from the text with different variables and its own
  interval code, verifies both inequalities; for Lemma 10 it treats the angle a as a fifth variable, so it does not use
  the endpoint argument. The inequalities still verify when the unfavourable side is multiplied by 1.15 (`I`) and 1.6
  (`P`), and fail at 2 and 3. It is rigorous only if numpy's elementary functions are accurate to 10⁻¹³. The
  coordinating session reran both certificates; all four runs verify.
- **Independent numerics** (floating point, evidence only): reduced 5-, 7- and 9-gons built from vertex equations with
  the perimeter maximised numerically for ω from 0.05 to 1.57; no counterexample; every ascent moved towards the
  degenerate triangle with ratio below 1 (closest 6·10⁻⁵ below); largest E/ΣS was 0.068, where the proof needs less
  than 1.
- **Consistency.** The statement agrees with the planar theorem as ω → 0 and with Chang–Liu–Su at ω = π/2. The argument
  does not carry over to the hyperbolic plane: Lemma 2 / Corollary 3 fails there at large width.
- **Priority.** No earlier solution found (web, arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH, Zenodo,
  hexagonmath.org). The journal version of Liu–Chang (Rocky Mountain J. Math. 56 (2026), 727–739) was readable only as
  an abstract; it claims the minimum perimeter, the maximal diameter and the covering disk, not the maximum perimeter.
  Not reached: paywalled full texts (including Arch. Math. 118 (2022)), MathSciNet, Google Scholar.
- **Not checked:** Lassak's own proofs of (L1) and (L4); the Arb and numpy libraries.
