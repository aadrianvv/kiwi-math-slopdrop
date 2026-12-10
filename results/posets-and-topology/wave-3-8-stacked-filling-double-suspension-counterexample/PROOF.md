> **ID:** `Wave 3.8` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2012
> **Target / Source:** [Murai–Nevo, arXiv:1203.1720, Q6.6](https://arxiv.org/abs/1203.1720)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Topological Q6.6 only (PL question unclaimed; distinct from Novik–Zheng Q6.5 nonpolytopality).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A sphere whose canonical 2-stacked filling is not a topological ball
Private proof draft | 5 December 2026 | Round 3, target 8

**Claim.** For every d≥6 there is a finite triangulation `Delta` of the topological sphere S^(d−1), with h₂=h₃ and the weak Lefschetz property in characteristic zero, for which the canonical filling `Delta(d-3)` is not a topological ball. This gives a negative answer to the topological part of [Murai–Nevo Question 6.6](https://arxiv.org/abs/1203.1720) (2012 preprint, 2013 journal). The triangulations constructed here are not PL spheres, so this does not answer the distinct PL clause. This is a private draft, not a priority claim.

## 1. Construction and identification of the filling

Take a closed PL integral homology 3-sphere H with nontrivial fundamental group, e.g. the Poincaré sphere. Remove the interior of a small PL 3-ball to obtain a PL manifold B with boundary a PL 2-sphere. Excision and the exact sequence of (H,B) give the homology of a point for B: the orientation class maps isomorphically to the degree-3 local relative homology. Van Kampen applied to the ball attachment gives pi_1(B) = pi_1(H). Choose a finite PL triangulation of B with all vertices on its boundary. This is Bing's triangulation theorem, cited as reference [9] in the discussion after Theorem 7.6 of [Novik–Swartz, p. 905](https://www.numdam.org/item/10.5802/alco.121.pdf#page=19). Replacing the removed ball by a cone on the resulting triangulated boundary recovers H up to PL homeomorphism: a PL change of identification of its boundary sphere extends over the ball.

Let D be the k-simplex, k=d−4≥2, on a disjoint vertex set. Put

```math
K = B * D,\qquad \Delta = (\partial B * D) \cup (B * \partial D).
```

The simplicial link of a face F union G, with F in B and G in D, is the join of the factor links. The boundary faces are exactly those with F in boundary B or G a proper face of D: boundary factor links are homology balls and their joins with the other factor links are homology balls, whereas the join of two integral homology sphere links is an integral homology sphere (including the empty geometric sphere of dimension −1). The same description includes the empty faces with the convention that the link of the empty face is the entire factor. Thus K is a homology manifold with boundary Delta, and K is contractible since D is a simplex. Every interior face uses all k+1 vertices of D and at least two vertices of B, so has dimension at least k+2=d−2. By [Murai–Nevo, Theorem 2.3(ii)](https://arxiv.org/pdf/1203.1720), K is exactly Delta(d−3), the complex consisting of subsets whose at-most-(d−2)-element subsets lie in Delta. This identification only uses the stackedness and homology-ball conditions, not Lefschetz.

## 2. The boundary is a sphere, with h2=h3

Subdivide D by inserting its interior vertex u and coning its boundary. This subdivides Delta into

```math
(\partial B * u * \partial D) \cup (B * \partial D) = \bigl(B \cup (u * \partial B)\bigr) * \partial D.
```

Hence the realization of Delta is the k-fold suspension of H, since boundary D realizes S^(k−1). By the [Cannon–Edwards double suspension theorem](https://annals.math.princeton.edu/1979/110-1/p02), this is S^(d−1). But Delta is not PL: for any facet G of boundary D with complementary vertex v, the link of G in Delta is B union (v * boundary B), which realizes H and has nontrivial fundamental group.

Write h_X(t)=sum_F t^|F| (1−t)^(dim(X)+1−|F|). The join multiplies h-polynomials. Inclusion–exclusion in Delta, with the factor (1−t) for its codimension-one intersection, gives

```math
h_\Delta(t) = h_B(t)(1+t+\cdots+t^k) + t^{k+1} h_{\partial B}(t).
```

Let f_j count j-faces of B. The boundary triangle count is 2f_0−4 by Euler and edge incidence on the boundary 2-sphere, using that all vertices of B lie there. Counting tetrahedron–triangle incidences gives f_2=2f_3+f_0−2. Euler's equation for B then gives f_1=f_3+2f_0−3. Consequently h_3(B)=f_2−2f_1+3f_0−4=0. When k≥3, the difference h_3(Delta)−h_2(Delta) equals h_3(B). When k=2, the difference equals h_3(B)−h_0(B)+h_0(boundary B)=0.

## 3. Weak Lefschetz in characteristic zero

The formulation of Question 6.6 refers back to Theorem 1.3, which assumes characteristic-zero WLP. [Papadakis–Petrotou](https://arxiv.org/abs/2012.09815), Theorems 3.3 and 9.1 (apply anisotropy also to the suspension), give the WLP in characteristic 2 for simplicial spheres. For this integral homology sphere the same WLP ranks hold over characteristic zero by the following generic-minor argument.

Use coefficients indeterminate over Z for linear parameters theta_1,...,theta_d and a linear form l. In each degree j form the matrix whose columns in the degree-j face-ring monomial basis are the products of the theta_i by degree-(j−1) monomials. Add columns for products of l with those monomials. Over the generic field in either characteristic, the rank of the first matrix is N_j−h_j, where N_j counts the degree-j monomial basis and h_j is the dimension of that degree after a linear system of parameters (the complex is Cohen–Macaulay in both characteristics and has the same h-vector). Thus the increase of rank after adding columns is exactly the rank of multiplication by l on the Artinian reduction. Maximal rank in characteristic 2 supplies a nonzero minor of the augmented matrix, which remains a nonzero polynomial over Q. The increase of rank over Q is then at least the same and cannot exceed min(h_(j−1),h_j). This gives WLP over the generic characteristic-zero field, and a rational specialization taking the necessary finitely many minors and facet parameter determinants all nonzero gives it over Q itself.

## 4. Why the canonical filling is not a ball

At a point x in the relative interior of D, the links of D in K and Delta are B and boundary B, respectively. Barycentric coordinate normalization gives a neighborhood basis of the pair (K,Delta) at x of the form

```math
U_\varepsilon \times \bigl(\mathrm{cone}^\circ(B),\; \mathrm{cone}^\circ(\partial B)\bigr),
```

where U_epsilon is a small open ball about x in the relative interior of D. The cone apex belongs to the boundary subspace. Removing Delta from such a neighborhood leaves U_epsilon x (0,epsilon) x int(B). Its fundamental group is pi_1(B) by a PL collar of the boundary, and smaller neighborhoods in this basis induce isomorphisms on the fundamental group of the complements: in these common coordinates the maps are the usual inclusions of the smaller ball and interval, times the identity on int(B).

If K were a topological ball, its intrinsic manifold boundary would be Delta: local top-dimensional homology in K is zero precisely on Delta, by the link calculation in §1. A relatively open half-ball neighborhood at x inside any one of the model neighborhoods would have simply connected complement of Delta. Put a smaller model neighborhood inside this half-ball. A nontrivial loop in the smaller complement would then contract in the larger complement through the half-ball complement, contrary to the isomorphism just proved. Thus K is not a topological ball.

**Scope and checks.** The obstruction is local in the interior side near a boundary simplex, not global homology or global contractibility. The construction bypasses computational classification of triangulations; all dimensions d≥6 follow from the same argument. The focused literature screen located the original question and the ingredients above but did not establish priority for this application.
