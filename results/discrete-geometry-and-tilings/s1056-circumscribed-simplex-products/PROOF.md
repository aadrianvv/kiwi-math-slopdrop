# Exact minimum circumscribed simplex for products with simplex factors

17 December 2026. Research draft, Targeted internal proof and literature audit completed 22 December 2026; see S1056 in the review ledger. No external refereeing.

For a full-dimensional convex body K⊂R^m define R(K)=min_{S⊃K} V_m(S)/V_m(K), where S ranges over m-dimensional simplices and the ratio is **not** an m-th root. For positive integers d₁,…,d_k and n=m+∑d_j,

    R(K × Δ_{d₁} × … × Δ_{d_k})
       = R(K) · [m! ∏_j d_j! / n!] · [n^n/(m^m ∏_j d_j^{d_j})].       (1)

Here K is arbitrary; only the other factors are simplices. In particular, for every 3D prism with planar convex base K (up to affine maps), the exact tetrahedron-to-prism ratio is (9/4)R(K). The largest such ratio is 9/2, attained exactly by parallelepipeds, by Gross's sharp planar inequality and equality case. This does not assert the same for arbitrary three-dimensional bodies.

## 1. Affine embeddings and blockwise weights

Use barycentric coordinates in H_r={y∈R^{r+1}:∑_i y_i=1} and regard Δ_r={y∈H_r:y≥0}. Measure in the r ordinary coordinates obtained by deleting coordinate 0, so V_r(Δ_r)=1/r!. In particular this is not the Euclidean volume internal to H_r, but the fixed factor in that ambient convention would cancel in all ratios. For a full dimensional P⊂R^r, put D(P)=max_F |det DF| over affine F:P→Δ_r, measured in these output coordinates. Such a maximum exists: values of F at r+1 affine independent points of P lie in a compact simplex, determining a compact allowed set of all affine maps. A scaled translated copy gives a positive determinant. Invertible maps correspond to circumscribed simplices via F⁻¹(Δ_r), so

    R(P) = [r! V_r(P) D(P)]^{−1}.                                    (2)

For each product simplex factor use independent source coordinates conv(0,e₁,…,e_{d_j}); write K₀=K, d₀=m. Write any affine F:∏K_j→Δ_n coordinatewise as F_i=c'_i+∑_j ℓ_{ij}(x_j). Subtract the minimum of each ℓ_{ij} on its factor to obtain nonnegative affine functions ell_{ij}^0, and put c_i=c'_i+∑_j min_{K_j}ℓ_{ij}. Then c_i=min_{∏K_j} F_i≥0 by independent choices. Since ∑_i F_i=1, each ∑_i ell_{ij}^0 is a nonnegative constant s_j (vary only x_j). In particular ∑_j s_j=1−∑_i c_i≤1. If any s_j=0, the corresponding factor contributes no derivatives and det DF=0, so it may be excluded while bounding the positive maximum. Otherwise

    F(x)=c+∑_{j=0}^k s_j f_j(x_j),     f_j:K_j→Δ_n affine,
    |det DF|=(∏_{j=0}^k s_j^{d_j}) |det[D f₀ | ⋯ | D f_k]|.          (3)

## 2. Maximizing the factor directions and the forest quotient

Fix f₀; for each j≥1 the affine map f_j is specified by the d_j+1 freely chosen vertex images in Δ_n. In the combined determinant the block columns are w_{j,i}−w_{j,0} for i=1,…,d_j. The determinant is affine in each w separately, including the base vertex w_{j,0}: expansion in that variable has no term involving it in two columns because those columns then coincide. The maximum of the absolute affine function of any one vertex image is attained at a vertex of Δ_n. Therefore one can replace all of these images successively by target vertices without decreasing the absolute determinant. This is a relaxation of the minima convention used in §1, harmless for an upper bound; every resulting f_j still maps its factor into Δ_n.

The n−m columns corresponding to simplex factors now have the form e_v−e_w. If the determinant is nonzero, these columns give the oriented incidence columns of a forest on the n+1 target vertices, with n−m edges, since loops or an undirected cycle cause a linear dependence. Isolated vertices count as components, so there are m+1 components. Let Q merge coordinates within each component, mapping Δ_n onto Δ_m. On the integer tangent lattices L_r={y∈Z^{r+1}:∑y_i=0}, the forest edge columns form a Z-basis of ker(Q|L_n): in each tree, any root-to-vertex difference is a sum of oriented edge differences, and these differences generate the integer zero-sum vectors on the component. Choose one representative per component and lift the standard root differences of L_m to the corresponding root differences between these representatives. Together with the forest edge columns these lifts form an integer basis of L_n. This identifies determinants in the deleted-coordinate frames (which are exactly root-difference bases of the same lattices), with absolute change of basis one. Consequently

    |det[D f₀ | D f₁ | ⋯ | D f_k]| = |det D(Q∘f₀)| ≤ D(K).           (4)

If the forest columns were dependent, the bound is automatic. Note that Q∘f₀ is an affine map K→Δ_m, not a projection onto an arbitrary quotient norm.

By weighted AM–GM under ∑s_j≤1, ∏s_j^{d_j}≤∏(d_j/n)^{d_j}. Equality in the resulting upper bound for D(P) is attained as follows. Map K by a maximizing f₀ into the face on nodes 0,…,m of Δ_n. For each other factor, use node 0 as its base vertex image and assign its remaining vertices to a designated set of d_j disjoint nodes among m+1,…,n; these blocks have determinant one in their standard domain coordinates. Let s_j=d_j/n and c=0. Then F=∑s_j f_j maps the product into Δ_n and attains (3)–(4). Finally V_n(P)=V_m(K)∏_j 1/d_j!, and (2) gives (1).

The special case of all factors intervals recovers R([0,1]^n)=n^n/n!. The equality qualification for a planar-base 3D prism concerns the prism **body**, not uniqueness of its optimizing tetrahedron; any planar parallelogram base is exactly a parallelepiped, while Gross's equality statement excludes all other bases.

## Priority check

- D. Galicer, M. Merzbacher and D. Pinasco, *The minimal volume of simplices containing a convex body*, arXiv:1707.03246, https://arxiv.org/pdf/1707.03246, Introduction Problem 1.1/pp.1–2, states the exact old three-dimensional 9/2 worst-fit question, credits Gross 1918 for the planar inequality with only parallelogram equality, and explicitly records the 3D parallelepiped value. Its Example 3.3 gives the n^n/n! cube **construction**, but does not give the converse or analyze products with simplex factors. Do not count the cube's known cases as new.
- W. Gross, *Über affine Geometrie XIII: Eine Minimumeigenschaft der Ellipse und des Ellipsoids*, Ber. Verh. Sächs. Akad. Wiss. Leipzig, Math.-Nat. Kl. 70 (1918), 38–54; planar ratio and equality as accurately quoted at the primary research paper above. Chakerian 1973 and Kanazawa 2014 give general dimension-dependent upper bounds, not the above exact mixed-product identity. Targeted searches for product-of-simplices or prism minimum enclosing simplex results found no direct primary overlap. The adjacent "circumscribed cylinder" literature asks for a different enclosing body. Priority provisional, and no claim for a product of two arbitrary nonsimplex factors.
