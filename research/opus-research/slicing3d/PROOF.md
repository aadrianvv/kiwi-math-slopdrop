# Local maximality of the cube, the simplex and the octahedron for the isotropic constant, and the sharp bound for symmetric 3-polytopes with at most 8 facets

**AI-generated research draft. Not peer reviewed.**

**Source question.** Is L_K = (det Cov K)^{1/(2n)}/|K|^{1/n} ≤ 1/√12 = L_cube for every convex body K = −K in R^n?
(Stated e.g. as (1.2) in C. Kipp, *Isotropic constants and regular polytopes*, https://arxiv.org/abs/2407.01353.)

**Verdict on the source question: PARTIAL. It is NOT solved here, for any n ≥ 3.** What is proved is the following.
"Body" means convex body with nonempty interior; all statements are invariant under invertible affine (linear, when symmetric) maps.

* **Theorem 1 (cube, every n ≥ 2, explicit).** Put δ_n = 4/((n+3)((n+2)²+2)) and η_n = δ_n/(2n²).
  Let K = −K and suppose that (1+η_n)^{-1}Q₀ ⊂ K ⊂ Q₀ for some parallelepiped Q₀ = −Q₀. Then L_K ≤ L_cube, with equality only if K is a parallelepiped.
* **Theorem 2 (simplex, every n ≥ 2, explicit).** Put δ'_n = 4/((n+3)(n²+2n+2)) and η'_n = δ'_n/(2n(2n+1)).
  Let K be any body and suppose that S₀ is a simplex with centroid 0 such that, after a translation of K, (1+η'_n)^{-1}S₀ ⊂ K ⊂ S₀. Then L_K ≤ L_simplex, with equality only if K is a simplex.
* **Theorem 3.** A symmetric polytope K ⊂ R³ with at most 8 facets has L_K ≤ 1/√12, with equality only for parallelepipeds. (Computer algebra in exact rational arithmetic, `verify_eight_facets.py`.)
* **Theorem 4.** The regular octahedron O is a strict local maximiser of L_K among symmetric bodies in R³ modulo linear maps:
  there is ε > 0 such that K = −K, d_BM(K,O) < 1+ε implies L_K ≤ L_O, with equality only if K is a linear image of O. But L_O/L_cube = 0.99527… < 1.
  So the cube is **not** the only local maximiser, and no argument that uses only local conditions (first/second variation, shadow systems) can prove the conjecture.
* **Corollary 5 (a non-perturbative criterion).** Let P be a body with Cov P = Id and centroid 0, and let K ⊂ P with ∫_{P∖K}(|x|²−(n+2))dx ≥ 0. Then L_K ≤ L_P.
  In particular, if K = −K and Q∩√(n+2)B ⊂ K ⊂ Q, where Q = [−√3,√3]^n and B is the unit ball, then L_K ≤ L_cube.

**Not claimed.** The conjecture; anything on polytopes with 10 or more facets beyond Theorems 1, 4 and Corollary 5; an explicit ε in Theorem 4.
**Prior work.** An October 2026 OpenAI preprint ("A sharp entropy bound and the simplex inequality for isotropic constants") is reported to prove the global simplex inequality,
which would contain Theorem 2 apart from its short proof; I have not read or assessed it. Kipp (arXiv 2411.08722, Section 7) says that for n ≥ 3 no local maximisers seem to be known, and that it seems unknown
whether simplices are local maximisers. I found no earlier source for Theorems 1, 3, 4, but the search was short.

Notation: M_K = ∫_K xxᵀdx. If K has centroid 0 then L_K^{2n} = det M_K/|K|^{n+2}; in general det Cov K ≤ det(M_K/|K|), so
L_K^{2n} ≤ det M_K/|K|^{n+2}. For P with centroid 0 let q_P(x) = xᵀCov(P)^{-1}x.

---

## 1. Three lemmas

**Lemma 1.** Let P have centroid 0, let K ⊂ P be a body, and suppose ∫_{P∖K}(q_P −(n+2)) dx ≥ 0. Then L_K ≤ L_P, with equality only if K = P.

*Proof.* Let v = |K|/|P| ≤ 1 and A = M_P^{-1/2}M_K M_P^{-1/2} (positive definite). Since q_P = |P| xᵀM_P^{-1}x,
tr A = n − |P|^{-1}∫_{P∖K}q_P ≤ n −(n+2)(1−v) = n(1+(1+2/n)(v−1)) ≤ n v^{1+2/n} (Bernoulli).
By AM–GM det A ≤ (tr A/n)^n ≤ v^{n+2}, that is det M_K/|K|^{n+2} ≤ det M_P/|P|^{n+2}. Bernoulli is strict if v ≠ 1, and v = 1 means K = P. ∎

Corollary 5 is Lemma 1 (with K = P trivial). For the last sentence, Cov Q = Id and |x|² ≥ n+2 on Q∖K.

**Lemma 2 (facet centroids).** Let P = ⋂{ℓ_i ≥ 0} be a polytope, with affine ℓ_i such that each {ℓ_i = 0} contains a facet F_i, and P ⊃ K.
If P has least volume among the polytopes ⋂{ℓ'_i ≥ 0} ⊃ K with ℓ' near ℓ, then the centroid of every F_i lies in K.
The same holds when K = −K, the ℓ_i come in pairs ℓ_i(x), ℓ_i(−x), and only such paired perturbations are allowed.

*Proof.* If the centroid c of F_1 is not in K, take an affine ℓ with ℓ ≥ 0 on K and ℓ(c) < 0. For small t > 0, P_t = {ℓ_1+tℓ ≥ 0}∩⋂_{i≥2}{ℓ_i ≥ 0} contains K, and
|P_t| = |P| + t∫_{F_1}ℓ/|∇ℓ_1| + o(t) = |P| + tℓ(c)|F_1|/|∇ℓ_1| + o(t) < |P|. In the symmetric case perturb the opposite facet in the reflected way; the first-order term doubles. ∎

**Lemma 3.** Let T ⊂ R^d (d ≥ 1) be a cube or a regular simplex centred at 0, z uniform on T, m = E|z|². If G ≥ 0 is convex on T with G(0) = 0, then
E[G(z)|z|²] ≥ (1+c_d) m E G(z), where c_d = 2/(d(d+3)).

*Proof.* Induction on d, with d = 0 (T a point, both sides 0) as a trivial start. Write z = sy with y uniform on ∂T and s ∈ [0,1] independent of density d s^{d−1}
(T is the union of congruent cones over its facets). As E s² = d/(d+2), E|y|² = m(d+2)/d; by symmetry this is also the mean over each facet F. F is a cube or regular simplex of dimension d−1 whose centre
is ρν, the foot of the perpendicular from 0. Fix s and F, and let φ(t) = G(s(ρν+t)), a convex function on the centred facet F−ρν.
Let φ̄ be its average over the symmetry group of F−ρν. This group fixes only the centre, so φ̄ is convex with minimum at 0 (the average of each orbit is 0). By the induction hypothesis
applied to φ̄−φ̄(0) ≥ 0, E[φ̄|t|²] ≥ E φ̄·E|t|². As |t|² is invariant, E[φ|t|²] ≥ Eφ·E|t|². With |y|² = ρ²+|t|², averaging over F and over the facets,
E_y[G(sy)|y|²] ≥ m((d+2)/d) H(s), where H(s) = E_y G(sy). H is convex, ≥ 0, H(0) = 0, so H(s)/s is nondecreasing. Therefore
E[G|z|²] −(1+c)m E G ≥ m d∫₀¹ (H(s)/s) s^d(((d+2)/d)s² −(1+c)) ds. The bracket changes sign once, from − to +, at some s₀ ∈ (0,1) for the c chosen now, so the integral is at least
(H(s₀)/s₀)∫₀¹ s^d(((d+2)/d)s²−(1+c))ds. This last integral is 0 for 1+c = (d+1)(d+2)/(d(d+3)) = 1+2/(d(d+3)). ∎

**The basic computation.** Let P be a polytope with centroid 0, K ⊂ P with 0 ∈ int K, u = ‖·‖_K the gauge of K, and suppose P ⊂ (1+δ)K. For a facet F of P let h_F be its distance from 0 and g = u−1 on F. Then
0 ≤ g ≤ δ, g is convex, and P∖K = {sy : y ∈ F, 1/u(y) < s ≤ 1, F a facet} up to measure 0, so

∫_{P∖K}(q_P−(n+2)) dx = Σ_F h_F ∫_F [ q_P(y)(1−u^{−(n+2)})/(n+2) − (n+2)(1−u^{−n})/n ] dy.

By Taylor's formula (1−u^{−(n+2)})/(n+2) ≥ g−(n+3)g²/2 ≥ (1−(n+3)δ/2)g, and (1−u^{−n})/n ≤ g. Hence

(1)  ∫_{P∖K}(q_P−(n+2)) dx ≥ Σ_F h_F ∫_F g[(1−(n+3)δ/2) q_P −(n+2)] dy.

If ∫_F g q_P ≥ (n+2+κ)∫_F g for all F, then the right side is ≥ 0 as soon as

(2)  δ ≤ 2κ/((n+3)(n+2+κ)).

## 2. Theorem 1

**Step 1 (position).** Let Q be a symmetric parallelepiped of least volume containing K (it exists by compactness). By Lemma 2 the facet centres of Q are in K.
Let Q₁ = (1+η)^{-1}Q₀ ⊂ K, η = η_n. Then Q₁ ⊂ Q and |Q| ≤ |Q₀| = (1+η)^n|Q₁|. If p ∈ Q and ‖p‖_{Q₁} = 1+s with s > 0, then p lies at distance s·h above the hyperplane of some facet F of Q₁, h the distance of F from 0,
and Q contains Q₁ and the pyramids conv(F,p), conv(−F,−p), of volume s h|F|/n each, while |Q₁| = 2h|F|. So 1+s/n ≤ (1+η)^n ≤ e^{δ_n/(2n)} ≤ 1+δ_n/n, i.e. s ≤ δ_n. Hence Q ⊂ (1+δ_n)Q₁ ⊂ (1+δ_n)K.

**Step 2.** After a linear map Q = [−√3,√3]^n, so Cov Q = Id, q_Q = |x|². On a facet F, y = (±√3,z) with z uniform on a cube of dimension d = n−1 and E|z|² = d. g is convex, ≥ 0, and vanishes at the centre of F, which is in K. By Lemma 3
E[g|y|²] ≥ (3+d+2/(d+3))E g = (n+2+2/(n+2))E g. So κ = 2/(n+2), and (2) reads δ ≤ 4/((n+3)((n+2)²+2)) = δ_n. By (1) and Lemma 1, L_K ≤ L_Q with equality only if K = Q. ∎

## 3. Theorem 2

**Step 1.** Let S be a simplex of least volume containing K and c its centroid; the facet centroids of S are in K (Lemma 2). Let η = η'_n, S₁ = (1+η)^{-1}S₀ ⊂ K, and λ_0,…,λ_n the barycentric coordinates of S₁. If p ∈ S has λ_i(p) = −σ < 0,
then S contains S₁ and the pyramid over the i-th facet with apex p, of volume σ|S₁|. As |S| ≤ |S₀| = (1+η)^n|S₁|, σ ≤ σ₀ := (1+η)^n−1. Since nη ≤ 1, σ₀ ≤ 2nη = δ/(2n+1), δ = δ'_n < 1.
S contains the i-th vertex of S₁, so max_S λ_i ≥ 1, and the mean of λ_i over the n+1 vertices of S gives λ_i(c) ≥ (1−nσ₀)/(n+1) > 0; so c ∈ int S₁ ⊂ int K.
For y ∈ S, λ_i((y+δc)/(1+δ)) ≥ (−σ₀+δ(1−nσ₀)/(n+1))/(1+δ) ≥ 0, because σ₀(n+1+nδ) ≤ σ₀(2n+1) ≤ δ. So (y+δc)/(1+δ) ∈ S₁ ⊂ K, that is S−c ⊂ (1+δ)(K−c).

**Step 2.** Translate c to 0 and apply a linear map such that S is regular with Cov S = Id. Then E|x|² = n = R²/(n+2) for the circumradius R, so R² = n(n+2), each facet has distance h = R/n, h² = (n+2)/n, from 0, squared circumradius
R²−h² = (n+2)(n²−1)/n, and mean square distance m = (n+2)(n−1)/n from its centroid (divide by d+2 = n+1). So h²+m = n+2. By Lemma 3 with d = n−1,
E_F[g|y|²] ≥ (h²+m+c_d m)E g = (n+2+2/n)E g. So κ = 2/n, (2) reads δ ≤ 4/((n+3)(n²+2n+2)) = δ'_n, and Lemma 1 (where K need not have centroid 0) gives the claim. ∎

## 4. Theorem 3

**Parametrisation.** Let K = {|⟨a_i,x⟩| ≤ 1, i = 1..4} ⊂ R³ be bounded (repeat an a_i if there are fewer facets). There is β ≠ 0 with Σβ_ia_i = 0; reorder and scale so that β_1 = 1 is the largest modulus. Then a_2,a_3,a_4 span R³,
and in the coordinates x_i = ±⟨a_{i+1},x⟩ we get K = [−1,1]³∩{|bx_1+cx_2+dx_3| ≤ 1} with 1 ≥ b ≥ c ≥ d ≥ 0. Let τ = b+c+d−1. If τ ≤ 0, K is the cube. Let τ > 0; then c > 0.
K is the cube minus the disjoint caps C and −C; in y = 1−x, C = {y ∈ [0,2]³ : by_1+cy_2+dy_3 < τ}. Here τ ≤ 2c and τ ≤ 2b because b+d−c ≤ 1 and c+d−b ≤ 1. Two cases remain.
* I: τ ≤ 2d. C is a corner simplex with legs p = τ/b, q = τ/c, r = τ/d in (0,2].
* II: τ > 2d. C = {0 ≤ y_3 ≤ 2, (y_1,y_2) ∈ μ(y_3)·Δ(p,q)}, where Δ(p,q) is the right triangle with legs p = τ/b, q = τ/c, μ(z) = 1−(1−λ)z/2 and λ = 1−2d/τ ∈ (0,1]. Since 2/(1+λ) = τ/(τ−d), the conditions c ≤ 1, b ≤ 1 say
  p ≤ 2/(1+λ), q ≤ 2/(1+λ); put p = 2P/(1+λ), q = 2Q/(1+λ) with P,Q ∈ (0,1].

**Inequality.** Let s = |C|/4, v = |K|/8 = 1−s, N = 3M_K/8. Then L_K^6 = det N/(1728 v^5), so L_K < 1/√12 iff v^5 > det N. The entries of N are polynomials in (p,q,r), resp. (p,q,λ), by elementary integration.
In case I, R_I = ((1−s)^5−det N)/s is a polynomial of degree (4,4,4); in case II, R_II = (1+λ)^k((1−s)^5−det N)/(pq), written in P,Q,λ, is a polynomial of degree (4,4,10) for a suitable k. The script computes them exactly and
finds that **all Bernstein coefficients are positive** on [0,2]³, resp. [0,1]³ (no subdivision is needed); the least ones are 112/10125 and 28/30375, both attained at the corner that represents the octahedron.
So R_I, R_II > 0 on the closed boxes and L_K < 1/√12 whenever τ > 0. ∎

By Lemma 1 the bound extends to every K ⊂ P with P an 8-facet polytope of this kind and ∫_{P∖K}(q_P−5) ≥ 0.

## 5. Theorem 4

Let O = conv(±√10 e_i), so Cov O = Id, q_O = |x|². Its facets are equilateral triangles T with squared distance 10/3 from 0, squared circumradius 20/3 and squared inradius ρ² = 5/3.

**5a. Among polytopes with 8 facets.** By Section 4 with β = (1,1,1,1) up to signs, a symmetric 8-facet polytope P near O is linearly equivalent to K(b,c,d), with (b,c,d) near (1,1,1), b,c,d ≤ 1, and P is a linear image of O iff (b,c,d) = (1,1,1).
Put F = log det N − 5 log v = 6 log L+const. In each of the cases I, II, F is given near (1,1,1) by a real-analytic function of (b,c,d). The script shows that both have gradient 0 at (1,1,1) and the same Hessian
(5/32)·[[−3,1,1],[1,−3,1],[1,1,−3]], with eigenvalues −5/32, −20/32, −20/32. So L_P < L_O for P near O, unless P is a linear image of O.

**5b. Reduction.** Suppose the theorem fails. Then there are symmetric K_j → O (Hausdorff, after linear maps), not linear images of O, with L_{K_j} ≥ L_O. Let a⁰ = (a⁰_1,…,a⁰_4) define O and P_a = {|⟨a_i,x⟩| ≤ 1}. Let P_j = P_{a^j} minimise |P_a| subject to P_a ⊃ K_j, a in a fixed small closed ball B around a⁰.
As (1−ε_j)a⁰ is admissible for some ε_j → 0, limsup|P_j| ≤ |O|; any limit a* of a^j has P_{a*} ⊃ O and |P_{a*}| ≤ |O|, so P_{a*} = O and a* = a⁰. So P_j → O, a^j is in the interior of B for large j, all 8 facets are present, and Lemma 2 applies: the facet centroids of P_j lie in K_j. Also P_j ⊂ (1+δ_j)K_j with δ_j → 0, and q_{P_j} → |x|² locally uniformly.

**5c. Facet estimate.** Claim: for large j and each facet F of P_j, with g = ‖·‖_{K_j}−1 on F, ∫_F g q_{P_j} ≥ (5+1/6)∫_F g.
Given the claim, (1) with n = 3, δ = δ_j → 0 has nonnegative right side for large j, so L_{K_j} ≤ L_{P_j} by Lemma 1, with equality only if K_j = P_j; and L_{P_j} ≤ L_O by 5a, with equality only if P_j is a linear image of O. This contradicts the choice of K_j.

*Proof of the claim.* Let c be the centroid of F; g ≥ 0 is convex and g(c) = 0. F is near a facet T of O. Three of the other facet planes meet the plane of F near the edges of T; the three remaining ones meet it in lines near a vertex of T that touch T only there (the seventh is parallel to F).
So ∂F consists of segments e'_1,e'_2,e'_3 converging to the edges e_1,e_2,e_3 of T, and of pieces that converge to the vertices of T. F is the union of the triangles conv(c,e'_k) and of the cones from c over the remaining pieces.

(i) *Triangles.* Let A_k be the affine map with conv(c_T,e_k) → conv(c,e'_k), c_T → c; A_k → id. G = g∘A_k is convex, ≥ 0, G(c_T) = 0. With origin c_T, the points of conv(c_T,e_k) are s(ρ,t), 0 ≤ s ≤ 1, |t| ≤ √3ρ, with area element ρ s ds dt.
For fixed s the even part in t of G(s(ρ,t)) is even and convex, hence nondecreasing in |t|, so its product with t² has mean at least ρ²H(s), H(s) the mean of G over the slice (mean of t² is ρ²). Thus ∫G|z|² ≥ ∫∫ 2ρ²s²·H(s)s, and as H(s)/s is nondecreasing,
∫₀¹(H/s)s⁴ds ≥ (3/5)∫₀¹(H/s)s²ds. So ∫G|z|² ≥ (6/5)ρ²∫G = 2∫G and ∫G q_O ≥ (10/3+2)∫G = (5+1/3)∫G. Since q_{P_j}∘A_k = q_O+o(1) uniformly, ∫_{conv(c,e'_k)}g q_{P_j} ≥ (5+1/3−o(1))∫ g.

(ii) *Remaining cones.* For y in a remaining piece, |y−c|² = 20/3+o(1), and q_{P_j}(c+s(y−c)) = 10/3+(20/3)s²+o(1). G(s) = g(c+s(y−c)) has G(s)/s nondecreasing, so ∫₀¹G(s)·(20/3)s²·s ds ≥ (3/5)(20/3)∫₀¹G(s)s ds = 4∫₀¹G(s)s ds.
Integrating over the piece gives ∫g q_{P_j} ≥ (22/3−o(1))∫g on these cones. Adding (i) and (ii) proves the claim. ∎

**5d. The value.** For O, v = 2/3, and 3Cov in the coordinates of Section 4 has eigenvalues 3/10, 6/5, 6/5, so det N = v³·(3/10)(6/5)² = 16/125 and
(L_O/L_cube)^6 = det N/v^5 = 243/250 < 1, i.e. L_O/L_cube = 0.995278… This finishes Theorem 4.

## 6. Checks

* `verify_eight_facets.py` (exact; about 20 s): Theorem 3 and the Hessians of 5a.
* `checks_float.py`, `checks_simplex_cross4.py` (floating point, exploration only): the moment formulas of both cases against direct polytope integration; Lemma 3 by Monte Carlo (the ratio 1.1994 against 1.2 for the square is sampling error: equality holds for the max-norm); random perturbations (moved facets plus up to 5 extra facets or facet pairs) of the cube (n = 3,4), octahedron and simplex (n = 3,4): none increases L.
* `search.py n N trials seed`: ascent on L over symmetric polytopes with N facet pairs.

## Remarks added after the review

An independent AI referee rederived the lemmas and all four theorems, recomputed the constants, rechecked Theorem 3 exactly
with its own derivation of the cap moments, and found no error ([report](../slicing3d-review/REPORT.md)). Its remarks:

- **Prior work.** For n = 2 Theorems 1 and 2 are known. An OpenAI preprint of 5 October 2026 states (its Theorem 1.1) that
  simplices are the unique global maximisers of the isotropic constant in every dimension; if that is correct, Theorem 2
  here is superseded and remains only as a short independent proof. The referee read that statement, not its proof.
  Kipp (arXiv:2407.01353, Section 6) left open whether local maximisers other than the conjectured ones exist. No earlier
  source was found for Theorems 1 (n ≥ 3), 3 and 4, which is not proof of novelty.
- The sentence that no argument using only local conditions can prove the conjecture should be read as a remark, not a
  theorem: what is proved is that the octahedron is a strict local maximiser (and satisfies every necessary condition for
  local maximality) with a smaller value than the cube.
- In Theorem 2 the least-volume circumscribed simplex exists by compactness. In step 5b of Theorem 4 the ball B is taken
  small enough for a ↦ P_a to be injective.
- In Lemma 3 the induction uses only the inequality without the constant c_d, since c_0 is not defined.
- The integral criterion for the cube holds at the stated δ_n but fails at δ = 0.1, so the argument does not extend
  unchanged to large neighbourhoods.
