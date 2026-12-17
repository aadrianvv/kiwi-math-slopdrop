# A sign-code bound for Hadwiger illumination inside the natural open half-cube range
Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. **Exact scope:** unconditional real convex bodies whose normalized coordinate shape contains a strictly larger homothet than the half cube. No coordinate permutation symmetry. No endpoint claim at diagonal cube distance \(2\), no claim for arbitrary unconditional bodies, and no claim about the full Hadwiger conjecture.

## Theorem
Let \(K\subset\mathbf R^d\), \(d\ge2\), be a full-dimensional unconditional convex body, meaning invariant under every independent coordinate sign change. Normalize its positive coordinate intercepts to \(1\), so that \(\pm e_i\in K\subseteq Q=[-1,1]^d\). Assume \(K\ne Q\) and \(\frac12 Q\subset\operatorname{int}K\). If \(\mathscr C\subseteq\{\pm1\}^d\) has minimum pairwise Hamming distance at least four, then its illumination number satisfies
\[
 I(K)\le 2^d-|\mathscr C|.
\]
In particular
\[
 I(K)\le 2^d-2^{\,d-1-\lceil\log_2 d\rceil}.
\]
Thus Hadwiger's strict bound holds throughout the natural diagonal cube-distance range \(1<\|\mathbf1\|_K<2\), including bodies without permutation symmetry, with a dimension-dependent saving. This is the norm's natural coordinate distance, not a claim for arbitrary Banach–Mazur maps to a cube.

## Proof
The normalization is legitimate by a positive diagonal map: unconditional convexity implies absolute-coordinate downward closure, and in particular the coordinate extrema occur on the axes. Illumination is preserved by invertible linear maps. Full dimension and symmetry put the origin in the interior.

For \(x\in\partial K\), let \(n\ne0\) be any outward supporting normal, so \(h_K(n)=n\cdot x\). A direction \(u\) illuminates \(x\) if \(u\cdot n<0\) for all these normals. For sufficiency, if \(x+t_ju\notin\operatorname{int}K\) for a sequence \(t_j\downarrow0\), take a unit separating/supporting vector \(n_j\) with \(h_K(n_j)\le n_j\cdot(x+t_ju)\). Then \(n_j\cdot u\ge0\), and a convergent subsequence limits to a unit supporting normal at \(x\) with nonnegative dot product, contradiction.

The nonzero coordinates \(S=\{i:x_i\ne0\}\) satisfy \(n_i x_i\ge0\), for otherwise flipping that coordinate of \(x\) would increase its supporting functional. Because the half cube is in the interior,
\[
 \sum_{i\in S}|n_i|\ \ge\ n\cdot x=h_K(n)>\tfrac12\sum_i|n_i|.
 \tag{1}
\]
The weak inequality uses \(|x_i|\le1\); the strict one follows by taking a maximizer of the linear functional on the half cube and then moving a small distance in direction \(n\) inside \(K\).

Also, no sign corner lies in \(K\): one would give all by unconditionality and hence \(K=Q\). By compactness,
\[
 \delta=1-\max_{x\in K}\min_i |x_i|>0.
 \tag{2}
\]
Fix a parameter \(0<\rho<\min(1,\delta)\).

For each sign vector \(s\) not in \(\mathscr C\), start with light \(u_s=-s\). If \(s\) is at distance one from a codeword \(c\), let \(i\) be their differing coordinate and set \(u_{s,i}=-\rho s_i\), leaving all other coordinates unchanged. There is at most one such \(c\). Call a sign vector marked if it lies in the union of closed radius-one Hamming balls about the codewords; the lights at marked vectors are precisely the omitted centers and the modified neighbors. Different balls do not meet and have no edges between them in the cube graph, since their centers have distance at least four. Each induced ball is a star.

Let \(E(x)\) be the subcube of signs \(s\) whose coordinates agree with \(\operatorname{sign}(x_i)\) on \(S\). Its dimension is the number of zero coordinates.
* If \(E(x)\) contains an unmarked vertex \(s\), use \(u_s=-s\). Its dot product with any supporting normal is at most \(-\sum_{S}|n_i|+\sum_{S^c}|n_i|<0\) by (1).
* If there are at least two zero coordinates, such an unmarked sign always exists. If not, the connected subcube would lie in one radius-one ball (different balls are nonadjacent), but it contains a square, which a star does not.
* If there is exactly one zero coordinate \(i\) and both vertices of \(E(x)\) are marked, the edge lies in one radius-one ball and must join its center to its neighbor. The latter light was modified exactly in coordinate \(i\). For any supporting normal, \(h_K(n)=\sum_{j\ne i} n_j x_j\le\sum_{j\ne i}|n_j|\), while \(\pm e_i\in K\) gives \(h_K(n)\ge|n_i|\). Thus the dot product is at most \(-\sum_{j\ne i}|n_j|+\rho|n_i|<0\); the first sum is positive as \(h_K(n)>0\).
* If \(x\) has full support and its sign \(s\) is retained, whether modified or not, \(u_s\) has strictly opposite sign to \(x\) on every coordinate. Since \(n_i x_i\ge0\) and \(n\ne0\), \(u_s\cdot n<0\).
* If \(x\) has full support and its sign \(c\) is omitted, choose \(i\) with \(|x_i|\le1-\delta\) from (2). The \(i\)-neighbor of \(c\) gives a retained direction opposite to \(x\) on every other coordinate but with the sign of \(x_i\) and magnitude \(\rho\) on \(i\). Since \(h_K(n)\ge |n_i|\), the supporting equation gives
\[
 \sum_{j\ne i}|n_j|\ge h_K(n)-(1-\delta)|n_i|\ge\delta|n_i|.
\]
Again the dot product is negative, including when \(n_i=0\) because \(n\ne0\).

Thus the remaining \(2^d-|\mathscr C|\) lights suffice. To obtain the stated explicit size, take \(r=\lceil\log_2 d\rceil\), choose distinct \(v_1,\ldots,v_d\in\mathbf F_2^r\), and use the binary linear code with parity-check columns \((1,v_i)\). Odd weights are excluded, and distinct columns exclude weight two, so minimum distance is at least four. Its dimension is at least \(d-r-1\). This finishes the proof.

## Priority and boundaries
* [Tikhomirov, *Illumination of convex bodies with many symmetries*, arXiv:1606.08976, Proposition 5](https://arxiv.org/abs/1606.08976) handles the same natural distance range \(<2\) under **1-symmetry**, including invariance under all coordinate permutations. This exact range itself is therefore not new. The proof here removes the permutation hypothesis and permits a sign-code family of omissions. [Sun–Vritsiou, arXiv:2407.10314](https://arxiv.org/abs/2407.10314) treats 1-symmetric bodies in all dimensions and discusses Tikhomirov's distance-range argument.
* [Sun–Vritsiou, arXiv:2407.11331](https://arxiv.org/abs/2407.11331), Theorems 1, 2, 5 and Proposition 3, cover the unrestricted unconditional class in dimensions 3 and 4 and certain high-dimensional cases (maximal unit subcubes or all extreme points with full support). The open half-cube assumption does not imply these hypotheses. For instance, intersect the ellipsoids \(x_j^2+\varepsilon_j\sum_{i\ne j}x_i^2\le1\), with all \(\varepsilon_j>0\) small and not all equal. The intersection is strictly convex, its \(e_i\) are normalized extreme points with zeros, it contains an open half cube, and it contains no \(e_i+e_j\).
* [Livshyts–Tikhomirov, *Cube is a strict local maximizer*, arXiv:1710.05070](https://arxiv.org/abs/1710.05070) handles arbitrary bodies in a sufficiently small cube neighborhood, not an explicit natural diagonal distance \(<2\) neighborhood. [Cinna Davis, *Cubical projections*](https://itsdavis.com/solved-conjectures/results/illumination-smooth-planar-products/cubical-projections/) and [Hexagon, *Illumination of finite boundary sets and convex bodies with prescribed cube corners*](https://hexagonmath.org/2612.01032v1) impose different projection or supporting-plane/corner hypotheses. No exact duplicate in these or in targeted source searches.
* At the closed half-cube endpoint, (1) can be equality and standard signs then only give a nonpositive dot product. The proof does not cover that range. In particular generic code-lattice Voronoi examples can be useful diagnostics but are not the theorem's scope.
