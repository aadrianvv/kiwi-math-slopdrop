# Sharp illumination growth for crosspolytope sections

Research draft, 17 December 2026. **Independently proof-checked here; literature screening is preliminary.** This proves a fixed-codimension order and a separate asymptotic Hadwiger corollary; it is not a proof of the conjecture for all polars of zonotopes or zonoids.

Write \(B_1^m=\{x\in\mathbb R^m:\|x\|_1\le1\}\). For a codimension-\(k\) linear subspace \(V\subset\mathbb R^m\), let \(K=V\cap B_1^m\), viewed as a convex body in \(V\). If \(I(K)\) is its illumination number, then for every fixed \(k\ge0\),
\[
 \sup_{\operatorname{codim}V=k} I(V\cap B_1^m)
       \asymp_k m^{\lceil(k+1)/2\rceil}\qquad(m\to\infty).
 \tag{1}
\]
The same sharp order holds for fractional illumination. These are precisely, up to linear equivalence, polars of spanning zonotopes with at most \(m\) central segment generators in dimension \(d=m-k\), allowing zero padding. In particular already at codimension two a linear illumination bound is impossible. The lower bound is not a counterexample to Hadwiger's \(2^d\) conjecture.

## 1. Half of the weight: a direction for an entire group of vertices

For a point \(x\in\partial K\) and nonzero \(v\in V\), define its matched weight
\[
 W_x(v)=\sum_{\{i:x_i v_i>0\}} |v_i|.
\]
For small positive \(t\), the sign of each nonzero \(x_i\) is unchanged in \(x_i-tv_i\), and each zero coordinate contributes \(t|v_i|\). Thus the direction \(-v\) illuminates \(x\) exactly when \(W_x(v)>\|v\|_1/2\). The necessity follows as well from convexity along the ray: if any point further along is interior, then every sufficiently small positive step is interior. It suffices to illuminate vertices, since moving any one vertex with positive weight in a convex decomposition into the relative interior moves the convex combination into the relative interior (with step size multiplied by its weight).

Every vertex has support at most \(k+1\). Indeed, write \(V=\ker A\) for \(A\) of rank \(k\); if a vertex \(x\) has support \(I\) with \(|I|>k+1\), there is a nonzero vector supported on \(I\) annihilated both by \(A\) and by \(\sum_{i\in I}\operatorname{sgn}(x_i)v_i\). Small additions and subtractions preserve its sign pattern and its unit norm, contradicting extremality. The same argument shows that a support that occurs at a vertex has one-dimensional restricted nullspace, and hence at most two vertices.

A **signed mask** consists of \(S\subset [m]\) with signs \(\sigma_i\in\{-1,1\}\) for \(i\in S\). It qualifies for a vertex \(x\) if \(S\subset\operatorname{supp}x\), all the signs agree, and \(\sum_{i\in S}|x_i|\ge1/2\). A single direction illuminates every vertex for which a fixed mask qualifies:

- Put \(f(v)=\sum_{i\in S}\sigma_i v_i\) and \(\beta=\max_K f\). If there is a qualifying vertex, \(\beta\ge1/2\). If \(\beta>1/2\), any maximizer \(v\) has norm one and \(W_x(v)\ge f(v)>1/2\) for each qualifying \(x\).
- If \(\beta=1/2\), all qualifying vertices are maximizers. Any two maximizers have compatible nonzero coordinate signs: otherwise their midpoint would have norm strictly below one while retaining the strictly positive maximum of \(f\), and scaling it would improve that maximum. Take \(v\) to be the average of all qualifying vertices. Its norm is one and for any of these vertices it agrees nontrivially in every coordinate of that vertex's support, including on \(S\). At least one coordinate of that vertex's support is outside \(S\), since the mask has precisely half its weight. Therefore \(W_x(v)> f(v)=1/2\), as needed.

For a vertex with \(r\) nonzero coordinates, its \(\lceil r/2\rceil\) largest weights have total at least one half. Taking all masks of cardinality \(1,\ldots,\lceil(k+1)/2\rceil\) thus gives the upper bound in (1). No zero-coordinate padding is used: the inequality \(W_x(v)\ge f(v)\) needs the entire mask to be in the actual support of \(x\).

Polarity: \(K\) is the relative polar of \(P_V[-1,1]^m\), the orthogonal projection of the cube onto \(V\): for \(x\in V\), the support function of that projection is \(\|x\|_1\). Conversely, a full-dimensional zonotope \(\sum_i[-z_i,z_i]\) has polar unit ball for \(x\mapsto\sum_i|\langle z_i,x\rangle|\); \(x\mapsto(\langle z_i,x\rangle)_i\) is injective and realizes the stated section. Thus the illumination results apply to the stated polars, not just to one special linear placement.

## 2. A matching obstruction: equal signed totals in many classes

Let \(r=k+1\). Partition the \(m\) coordinates into \(r\) groups \(G_1,\dots,G_r\) of sizes as equal as possible, and let \(V\) impose equality of the \(r\) signed group sums. These are \(r-1=k\) independent constraints. For every choice \(i_j\in G_j\) the vector \(x=r^{-1}\sum_j e_{i_j}\) is a vertex: in a convex decomposition within the unit ball, equality of the triangle inequality forces both endpoints to be supported with the same signs in these \(r\) coordinates, and equality of the group sums and norm fixes all selected entries to \(1/r\).

For a light direction \(-v\), let \(t\) be its common signed group sum and let \(P_j=\sum_{i\in G_j}(v_i)_+\). Its norm is \(2\sum_j P_j-r t\). It illuminates the specified positive vertex exactly when
\[
 \sum_j\bigl(P_j-(v_{i_j})_+\bigr)< r t/2.\tag{2}
\]
In particular \(t>0\), with \(P_j\ge t\). Put \(q=\lceil r/2\rceil\) and choose a constant \(\gamma\) with
\[
 \frac{r}{2(r-q+1)}<\gamma<1.
\]
The interval is nonempty for both parities, including \(r=1\). By (2) at least \(q\) groups have deficit \(P_j-(v_{i_j})_+<\gamma t\); otherwise at least \(r-q+1\) deficits are at least \(\gamma t\). In each such group,
\((v_{i_j})_+>P_j-\gamma t\ge(1-\gamma)P_j\), which holds for at most \(\lfloor(1-\gamma)^{-1}\rfloor\) coordinates. Thus any one direction illuminates at most \(C_r\lceil m/r\rceil^{r-q}\) of the positive vertices (choose \(q\) witness groups). There are \(\prod_j |G_j|\gg_r m^r\) such vertices. This proves the matching lower in (1). The same counting bound integrates against any fractional illumination measure, because each positive vertex must receive measure at least one. Integer illumination is an upper bound for the fractional one, finishing that assertion as well.

## 3. Separate corollary: Hadwiger for up to about \(1.83d\) generators in the polar

Fix \(d=m-k\). For even or odd \(r\), if a random ordering of the \(r\) support coordinates is taken, its first and last \(q_r=\lceil r/2\rceil\) coordinates together cover the support. At least one of these two subsets has weight at least one half; thus at least half the \(q_r\)-subsets of that support qualify with their matching signs. A uniform random signed mask of size \(q_r\) in the \(m\) coordinates accordingly qualifies for each fixed support-\(r\) vertex with probability at least
\[
 p_r=\frac{\binom r{q_r}}{2^{q_r+1}\binom m{q_r}}.
\]
For \(N_r\) vertices of support \(r\), \(1+\lceil p_r^{-1}\log(N_r+1)\rceil\) independent samples have positive probability of qualifying for every such vertex, by the union bound. Assign a direction to each sampled mask by §1, and unite the masks from \(1\le r\le k+1\). Using \(N_r\le2\binom mr\) and \(\binom r{q_r}\ge2^r/(r+1)\) gives the finite bound
\[
 I(K)\le C m^3 \max_{1\le r\le k+1}
              2^{q_r-r}\binom m{q_r}. \tag{3}
\]

For \(m/d=\rho<3\) bounded away from 3, \(r\le k+1\) gives \(r\le 2m/3\) for all sufficiently large \(d\). Write \(H_2\) for binary entropy. The function \(mH_2(r/(2m))-r/2\) is increasing on \(0\le r\le2m/3\) by differentiating. Rounding \(q_r\) or replacing \(k+1\) by \(k\) costs \(O(\log m)\) in the entropy bound, including at the left endpoint. Thus (3) yields
\[
 \log_2 I(K) \le d\left[\rho H_2\!\left(\frac{\rho-1}{2\rho}\right)-\frac{\rho-1}{2}\right]+O(\log m).
\]
The bracket is strictly increasing for \(\rho>1\) (its derivative is \(1/2+\log_2(\rho/\sqrt{\rho^2-1})\)). It equals one at the unique \(\rho_*=1.8321205595489\ldots\). Consequently for every \(\rho<\rho_*\), in all sufficiently large \(d\) a polar of a zonotope with at most \(\rho d\) generators satisfies \(I(K)\le2^d-1\). A rigorous simple ratio is \(9/5\), since \(9H_2(2/9)<7\) is \(9^9<2^9 7^7\). This is an asymptotic bounded-generator corollary, not an all-dimension statement for those ratios or a theorem for every polar zonoid.

The small-vertex illumination bounds do not give this corollary: if \(A\) has every \(k\) columns independent then each set of \(k+1\) columns supports its normalized null vector and its antipode, both vertices (any decomposition preserves support and sign, then uses a one-dimensional nullspace). There are exactly \(2\binom m{k+1}\) vertices, which is much greater than \(2^d+1\) when \(m/d\) is near \(9/5\) and \(d\) grows.

## Priority screening and scope

- Bezdek’s [The illumination conjecture and its extensions](https://doi.org/10.1007/s10998-006-0021-4), §4 Problem 4.6(ii), explicitly asks for separation for zonotopes. The bounded-generator result above addresses the centered case of the separation formulation for this subclass, not arbitrary marked interior points or all zonotopes. The polar used here is that of an origin-centered zonotope, not the polar after translating an arbitrary interior point to the origin. The older Martini–Soltan survey (Aequationes Mathematicae 57, pp. 121–152) describes Bezdek–Bisztriczky’s theorem for duals of **cyclic** polytopes on p. 133, a different family.

- Hadwiger's 1957 problem, and the polar face-separation equivalent formulation in K. Bezdek, [Hadwiger's Covering Conjecture and Its Relatives](https://doi.org/10.1080/00029890.1992.11995963), Amer. Math. Monthly 99 (1992), 954–956. Ordinary illumination is used here, not illumination by affine lines or higher-dimensional subspaces. In particular Bezdek–Kiss–Mollard, DOI [10.1007/BF02764830](https://doi.org/10.1007/BF02764830), concerns affine-line illumination of zonoids.
- The classical theorem of Boltyanski–Soltan concerns illumination of zonoids themselves; see the primary reference and real-zonotope treatment in Rotem–Schejter–Slomka, [The complex Illumination problem](https://link.springer.com/article/10.1007/s00493-025-00195-7). Polar illumination does not follow from it. Cube-neighborhood results (Livshyts–Tikhomirov, [Cube is a Strict Local Maximizer for the Illumination Number](https://link.springer.com/article/10.1007/s00454-019-00115-9)) are a different proximity regime. For example any \(d\)-dimensional subspace of \(\ell_1\) has Banach–Mazur distance from the cube at least \(c\sqrt d\): apply the scalar Khintchine lower bound and Minkowski to the images of the \(d\) coordinate unit vectors under an \(\ell_\infty^d\to\ell_1\) isomorphism, whose Rademacher sums have uniformly bounded norm.
- Ivanov, [Illuminating Primitive Polytopes](https://arxiv.org/abs/2607.08944), concerns a different few-facet condition: every omitted defining halfspace must make the set unbounded. For centrally symmetric polytopes a primitive polytope is a parallelotope (its centrally symmetric positive spanning set of facet normals is minimal, so the pairs form a basis). No implication for the general sections above follows from that theorem.
- Compare [Illumination of finite boundary sets and convex bodies with prescribed cube corners](https://hexagonmath.org/2612.01032v1) and the Guo–He–Zhang–Wu small-vertex bound cited there; the many-vertex check in §3 separates the entropy corollary. [Fractional illumination and the optimal exponential rate in Hadwiger's covering conjecture](https://arxiv.org/abs/2609.23913) gives the general \(2^d\) fractional and \(O(2^d d\log d)\) integral bounds, not the fixed-codimension orders or the integer \(2^d-1\) corollary above.
- Searches for sections of crosspolytopes, polar zonotopes, and subspaces of \(L_1\) in combination with illumination/Hadwiger did not locate the sharp exponent or the bounded-generator corollary. Independent priority review remains appropriate.
