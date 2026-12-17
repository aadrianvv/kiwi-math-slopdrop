# Strict nonglobal local minima of the volume product under unconditional perturbations

Proof-checked research draft. The comparison class consists of **all convex bodies invariant under the given coordinate sign changes** (not just polytopes or permutation-invariant bodies). This is a local result inside that class, not a local-minimum claim among arbitrary centrally symmetric bodies. The global inequality and equality cases for unconditional bodies are classical; the recent general symmetric Mahler result also concerns global minima. Here the issue is existence of strict *nonglobal* local minima.

## 1. Examples and theorem

Let $1<k<d$ be integers and put
\[
 P=P_{d,k}=\{x\in\mathbb R^d:\|x\|_\infty\le1,\ \|x\|_1\le k\},
\quad c=\frac{\mathbb P(S_{d-1}\le k-1)}{\mathbb P(S_d\le k)}
\]
where $S_j$ is a sum of $j$ independent uniform $[0,1]$ variables. Suppose
\[
                     (k-1)/d<c<k/d . \tag{1}
\]
With $\mathcal P(K)=|K|\,|K^\circ|$ there are constants $a,\varepsilon>0$ depending only on $(d,k)$ such that every unconditional body $K$ normalized to have coordinate intercepts one satisfies
\[
 \mathcal P(K)\ \ge\ \mathcal P(P)(1+a\delta),\qquad
 \delta=\min\{s\ge0:(1+s)^{-1}P\subset K\subset(1+s)P\}\le\varepsilon.
 \tag{2}
\]
The normalization is continuous and changes no product. This yields strict local minimality modulo positive diagonal maps; polarity gives the analogous local result for $P^\circ$, using the same symmetric distance after polarizing. For unconditional bodies both polar intercepts are reciprocals of the original intercepts.

Examples $(d,k)$ include $(3,2)$ with $c=3/5$ (the cuboctahedron and its dual rhombic dodecahedron), $(4,2)$ with $c=1/3$ (the regular 24-cell), $(6,3)$ with $c=9/20$, and $(7,3)$ with $c=406/1312$. These follow from $\mathbb P(S_j\le t)=\sum_{r=0}^j(-1)^r\binom jr(t-r)_+^j/j!$ (box inclusion-exclusion). No condition of coordinate permutation invariance on competitors is used.

All these minima are nonglobal. In fact for all $1<k<d$, the polar is
\[
 P^\circ=\operatorname{conv}\{\pm e_i,\ s/k:\ s\in\{-1,1\}^d\}.
\]
Each primal vertex has $k$ nonzero entries equal to $\pm1$, and every such point is a vertex. Indeed a fractional nonzero coordinate can be moved if the sum constraint is slack; otherwise there are at least two such coordinates and they can be varied oppositely in magnitude. Conversely fixing the $k$ unit entries forces the rest zero. Each displayed polar point exposes a full primal facet. Hence $P$ is not linearly equivalent to a Hanner polytope: every Hanner vertex $v$ and polar vertex $u$ satisfy $|u\cdot v|=1$ by induction through Cartesian products and their polars, but some pair here has scalar product zero. One may avoid the known equality theorem altogether: on the positive orthant $P^\circ$ is given by the sum of the $k$ largest entries at most one. Sorting and using the consecutive gaps as coordinates gives $|P^\circ|=2^d/(k!\,k^{d-k})$, since the coefficients of the gaps are $\min(i,k)$ and the $d!$ orderings cancel the simplex denominator. Thus
\[
 \frac{\mathcal P(P)}{4^d/d!}
 =\frac{d!\mathbb P(S_d\le k)}{k!\,k^{d-k}}>1.
\]
For strictness work in the descending chamber $x_1\ge\cdots\ge x_d\ge0$, $x_{d+1}=0$, with $t_i=x_i-x_{i+1}$. There the primal constraints are $\sum_i t_i\le1$ and $\sum_i i t_i\le k$. Their intersection contains the simplex $\sum_i\max(1,i/k)t_i\le1$. Containment has positive volume excess: the midpoint of its first and last nonzero axial vertices satisfies both primal inequalities strictly and may be perturbed outward with all coordinates positive. Multiplying the simplex volume by $d!$ gives $k!\,k^{d-k}/d!$, proving strictness. The cube attains $4^d/d!$.

## 2. Compactness and polarity of first-order gaps

Suppose (2) fails. There are normalized unconditional $K_j$ with $0<\delta_j\to0$ and $(\mathcal P(K_j)/\mathcal P(P)-1)/\delta_j$ having nonpositive limsup. Let $\|\cdot\|_K=h_{K^\circ}$ be the gauge, and set
\[
 g_j(x)=(1-\|x\|_{K_j})/\delta_j,\qquad
 g_j^*(y)=(1-\|y\|_{K_j^\circ})/\delta_j.
\]
These are concave on all of $\mathbb R^d$. On the boundaries of $P,P^\circ$, respectively, they are bounded by $1$ in absolute value. After a common subsequence they converge locally uniformly on each relative facet interior to concave functions $g,g^*$. Indeed bounded concave functions have a common Lipschitz bound on a compact subset of the interior by extending each line to a fixed positive distance on both sides. Exhaust finitely many facet interiors and use diagonal compactness. Sign symmetries persist.

Index primal facets $F_u=P\cap\{u\cdot x=1\}$ by polar vertices $u$; denote polar facets by $F_v^*$ for primal vertices $v$. Write $p_u=|\operatorname{conv}(0,F_u)|/|P|$ and $q_v=|\operatorname{conv}(0,F_v^*)|/|P^\circ|$, and $\langle\cdot\rangle$ for uniform facet means. Radial integration on each cone gives
\[
 \lim_j\frac{\mathcal P(K_j)/\mathcal P(P)-1}{d\,\delta_j}
 =\sum_u p_u\langle g\rangle_{F_u}+\sum_v q_v\langle g^*\rangle_{F_v^*}\le0. \tag{3}
\]
Indeed the radial factor to power $d$ on $F_u$ is $(1-\delta_j g_j)^{-d}=1+d\delta_j g_j+O_d(\delta_j^2)$ uniformly, and lower-dimensional faces have zero facet measure.

For a fixed $v$, let $\Xi_v$ consist of the following cluster vectors: take any fixed $y\in\operatorname{relint} F_v^*$, choose a support maximizer $x_j\in K_j$ at $y$, and take any subsequential limit of $(x_j-v)/\delta_j$. For each such $y$ the vectors are bounded. Indeed $y$ exposes $v$ uniquely in $P$, and $1-y\cdot z\ge c_y|v-z|$ for $z\in P$ by checking the other finitely many vertices and taking convex combinations. Apply this to $z=x_j/(1+\delta_j)$ using $y\cdot x_j\ge(1+\delta_j)^{-1}$. The resulting limit $\xi$ obeys
\[
 y\cdot\xi=-g^*(y), \qquad
 u\cdot\xi\le1\quad\text{for each incident }u\quad (u\cdot v=1).
\]
For each incidence put $a_{vu}=\sup_{\xi\in\Xi_v}u\cdot\xi$, finite and equivariant under coordinate sign changes. Then:

* On $F_v^*$, for every interior $y=\sum_{u\sim v}\lambda_u u$ expressed as a convex combination of its vertices,
\[
 g^*(y)\ge-\sum_{u\sim v}\lambda_u a_{vu}. \tag{4}
\]
Use a cluster vector supplied by this $y$.
* On $F_u$, for every interior $x=\sum_{v\sim u}\lambda_v v$ expressed as a convex combination of its vertices,
\[
 g(x)\ge\sum_{v\sim u}\lambda_v a_{vu}. \tag{5}
\]
To see the boundary issue in (5), take one cluster vector $\xi$ at $v$ obtained along a subsequence. The points $z_j=x_j/(u\cdot x_j)$ lie in the *plane* of $F_u$, tend to $v$, and $g_j(z_j)\to u\cdot\xi$ by homogeneity and $\|x_j\|_{K_j}=1$. For fixed $b\in\operatorname{relint}F_u$ and $0<r<1$, the mixture $(1-r)z_j+rb$ is eventually in a compact subregion of the relative interior. Concavity and local uniform convergence imply
\[
 g((1-r)v+rb)\ge(1-r)a_{vu}+r g(b).
\]
We took the supremum **after** passing to the limit, so different vertex subsequences cause no problem. Mix these inequalities with the given $\lambda_v$ and let $r\downarrow0$ to prove (5).

Finally $g,g^*$ cannot both vanish on all relative facet interiors. Indeed
\[
 1+\delta_j=\max\{\max_{v\in\operatorname{vert}P}h_{K_j^\circ}(v),
               \max_{u\in\operatorname{vert}P^\circ}h_{K_j}(u)\}.
\]
Pass to a subsequence fixing the maximizing side and vertex. In the second case choose $x_j\in K_j$ with $u\cdot x_j=1+\delta_j$. Now $z_j=x_j/(1+\delta_j)$ lies in $F_u$, converges along a subsequence to a point of $F_u$, and $g_j(z_j)=1/(1+\delta_j)\to1$. Mix with a fixed interior $b$ using coefficient $1/2$. If $g$ vanished identically inside, concavity and interior convergence would give $0\ge1/2$. The first case is identical with polars.

## 3. Exact facet weights and equality

We use an elementary averaging observation. On an $m$-polytope $F$ suppose a bounded concave function on the relative interior is bounded below by every barycentric interpolation of prescribed vertex values $b_i$. Triangulate its boundary using the vertices, cone to a fixed interior point $z=\sum\lambda_i v_i$ with all $\lambda_i>0$, and integrate affine interpolants on each cone using $\sum\lambda_i b_i$ at $z$. This gives a lower bound for the mean as a weighted sum of $b_i$, with total weight $1/(m+1)$ coming from $z$. Equality forces the function affine with those exact vertex values: raising the value at $z$ to the actual function value also gives a valid lower bound, by concavity and the interpolation bound (first approach all boundary points by mixtures with $z$). Therefore equality implies the function value at $z$ is $\sum\lambda_i b_i$. A supporting affine majorant at $z$ dominates each $b_i$ by taking the interior limit along $[z,v_i]$. All $\lambda_i>0$ force equality at every vertex, and interpolation gives affinity. One may average over finitely many triangulations without changing this equality implication.

For primal facets choose the vertex barycenter and use uniform vertex coefficients. The signed permutations stabilizing a facet act transitively on its vertices, so averaging the triangulation over this group gives uniform vertex weights. This averages **triangulations**, not the competitor; the latter need only be unconditional. Thus (5) gives
\[
 \sum_u p_u\langle g\rangle_{F_u}
 \ \ge\ \sum_u\sum_{v\sim u} \frac{p_u}{|\operatorname{vert}F_u|}\,a_{vu}. \tag{6}
\]
The total of the coordinate-facet cone weights is $c$: a coordinate facet has $(d-1)$-volume $2^{d-1}\mathbb P(S_{d-1}\le k-1)$ and distance one, while $|P|=2^d\mathbb P(S_d\le k)$. Signed permutations act transitively on primal vertices, so $q_v$ is uniform. They are also transitive on incidences of each of the two types. Thus at fixed $v$ the weights on the right of (6) are exactly $q_v c/k$ on each incident coordinate normal and $q_v(1-c)/2^{d-k}$ on each incident sign normal.

Let $I$ be the support of $v$. Its polar facet is
\[
 F_v^*=\operatorname{conv}(E\cup Z),\qquad
 E=\{v_i e_i:i\in I\},\quad
 Z=\{s/k:s\in\{\pm1\}^d,\ s_i=v_i\ (i\in I)\}.
\]
The simplex on $E$ and cube on $Z$ have common barycenter $z=v/k$ and complementary direction spaces of dimensions $k-1$ and $d-k$ in the facet plane. Boundary facets of this free sum are joins of a boundary facet of each factor: a nonconstant supporting functional must attain its positive maximum relative to $z$ on both factors to reach dimension $d-2$. Triangulate those joins using the simplex face and simplices of a boundary triangulation of the cube. Each resulting boundary simplex has $k-1$ vertices of $E$ and $d-k$ of $Z$. Cone to $z$, representing it by uniform weights of total $\tau=dc-(k-1)$ on $E$ and total $1-\tau$ on $Z$. Both are strictly positive by (1). After averaging over the stabilizer of $v$, the weights are uniform within each group and the total on $E$ is $((k-1)+\tau)/d=c$. Applying (4) with vertex values $-a_{vu}$ gives
\[
 \sum_v q_v\langle g^*\rangle_{F_v^*}
 \ \ge\ -\sum_u\sum_{v\sim u}\frac{p_u}{|\operatorname{vert}F_u|}\,a_{vu}. \tag{7}
\]

Equations (3), (6), (7) imply equality at every primal and polar facet. Hence $g,g^*$ are facetwise affine with vertex values $a_{vu},-a_{vu}$, respectively. On coordinate facets $g$ is constant by sign invariance in all remaining variables; the normalized intercept gives value zero at the coordinate vertex $\pm e_i$ of $P^\circ$, an interior point of that primal facet. Hence all coordinate $a_{vu}=0$. At fixed $v$ all sign-normal values $a_{vu}$ coincide by sign changes outside $I$. The affine function on $F_v^*$ has the same value at both expressions for its common barycenter $z$, so these sign-normal values also vanish. Both limit functions vanish identically on all relative facet interiors, contradicting §2. This proves (2).

## 4. Why the class matters: an exact centrally symmetric descent in dimension three

For $P_{3,2}$ move the four vertices $(s_1,s_2,0)$ to $(s_1,s_2,t s_1)$ with $s_i=\pm1$, leaving the remaining eight fixed. Let $K_t$ be the resulting convex hull; it is centrally symmetric. For all sufficiently small $|t|$, the six coordinate facets remain quadrilaterals and each of the eight corner triangles remains triangular. In fact the coordinate squares in the cube have one point in the relative interior of each edge, in cyclic order. The corner triangle planes remain supporting with strict slack at the other points by continuity. These facets account for every edge of the listed polygons twice, so the connectedness of the dual graph leaves no other facets.

The piece of the cube beyond corner triangle $s=(s_1,s_2,s_3)$ is a tetrahedron with edge lengths $1,1,1-a$ at the corner, $a=t s_1s_3$. It is enough to subtract their volumes by the oriented boundary formula: on each cube face the four removed corner triangles and retained quadrilateral tile that face, while the inner cut triangles cancel when summing the signed boundary volumes of $K_t$ and the corner tetrahedra. Thus
\[
 |K_t|=8-\sum_s (1-a)/6=20/3.
\]
The polar oblique normal $y_s$ has components
\[
 (s_1 y_{s,1},s_2 y_{s,2},s_3 y_{s,3})=
 \left(\frac{1-a}{2-a},\frac{1-a}{2-a},\frac1{2-a}\right)
\]
by testing the three corner points. Every polar facet is a quadrilateral containing the two signed coordinate normals and the two neighboring oblique normals, in alternating order by duality. Triangulate by the diagonal joining coordinate normals. Summing tetrahedral volumes from zero gives
\[
 |K_t^\circ|=\frac16\sum_s\sum_{i=1}^3 s_i y_{s,i}
 =\frac16\sum_s\left(2-\frac1{2-a}\right)<2\qquad (0<|t|\ll1)
\]
by strict convexity of $a\mapsto1/(2-a)$ and the equal counts of $a=\pm t$. The product strictly decreases. Consequently the cuboctahedron and its polar are *not* local minima in the whole centrally symmetric class, even modulo linear maps.

## 5. Comparison with prior results

* [Kim, *Minimal volume product near Hanner polytopes*](https://arxiv.org/abs/1212.2544) proves strict local minimality of Hanner polytopes in the larger centrally symmetric class in Banach–Mazur distance. The centers here are explicitly not Hanner; the allowed perturbation class here is smaller.
* [Jiménez Cuevas, *Discrete Coplanarity Rigidity and Local Mahler Volume Growth Near the Cube*](https://arxiv.org/abs/2606.14709) considers a radial isovertex stratum at cubes. Neither this stratum nor the Hanner-orbit result is the unconditional neighborhood of the cuboctahedron or 24-cell.
* [Guberman, *A connection between the Mahler conjecture and floating bodies*, Theorem 1.3](https://arxiv.org/pdf/2608.10994#page=3) gives a necessary facet-degree condition under local minimality among centrally symmetric polytopes with a vertex budget, not sufficiency or a classification in the present class.
* The classical unconditional global result and [the general symmetric Mahler preprint](https://mathcommunity.github.io/oai-math-revised/papers/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf) concern global minima and equality cases. The elementary strict product comparison in §1 avoids needing those results. No assertion here of priority over every recent preprint or of exhaustive classification of local minima.
