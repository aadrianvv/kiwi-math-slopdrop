# Nonglobal strict local minima of the symmetric volume product in every dimension at least nine

Independently proof-checked research draft. Priority remains provisional. All local comparisons below are with **arbitrary origin-symmetric convex bodies**, not merely polytopes, unconditional bodies or a fixed combinatorial stratum. The global Mahler inequality and its equality cases are a different question; no global inequality in the full symmetric class is used here.

For an origin-symmetric convex body $K\subset\mathbb R^D$ set $\mathcal P(K)=|K|\,|K^\circ|$ and define
\[
 \delta_P(K)=\min_{T\in GL(D)}
 \min\{s\ge0:(1+s)^{-1}P\subset TK\subset(1+s)P\}.
\]
This is $\sqrt{d_{\rm BM}(K,P)}-1$ for the multiplicative Banach–Mazur distance (balance the two outer scales by a homothety), and the minimum is attained: along bounded inclusions both $T$ and its inverse have bounded operator norms.

**Theorem.** For $n\ge3$ let $B_n^\pm$ be the convex hull of the signed permutation matrices in $\mathbb R^{n\times n}$. For any $\ell\ge0$ put
\[
 P=B_n^\pm\times[-1,1]^\ell,\qquad D=n^2+\ell.
\]
There exist $a,\varepsilon>0$, depending only on $n,\ell$, such that
\[
 \mathcal P(K)\ge\mathcal P(P)(1+a\,\delta_P(K))\quad
     \text{whenever }\delta_P(K)\le\varepsilon,
 \qquad
 \mathcal P(P)>\frac{4^D}{D!}. \tag{1}
\]
Thus $P$ and $P^\circ$ are strict local minima modulo linear maps, and are not global minima since the cube has product $4^D/D!$. Taking $n=3$ covers every $D\ge9$.

## 1. A sufficient criterion for an origin-symmetric polytope

For any origin-symmetric full-dimensional polytope $P$ let $V$ be its vertex set and $U$ that of its polar. Write
\[
 F_u=P\cap\{u\cdot x=1\},\qquad F_v^*=P^\circ\cap\{v\cdot y=1\},
 \qquad
 p_u=\frac{|\operatorname{conv}(0,F_u)|}{|P|},\quad
 q_v=\frac{|\operatorname{conv}(0,F_v^*)|}{|P^\circ|}.
\]
The incidence notation $v\sim u$ means $u\cdot v=1$.

A **positive barycentric rule** on a polytope $F$ consists of measurable weights $\lambda_i(x)$ on its vertices $z_i$, strictly positive for almost every $x$ in its relative interior, with $\sum_i\lambda_i(x)=1$, $\sum_i\lambda_i(x)z_i=x$. Their uniform averages over $F$ are called the mean weights. Such rules exist: cone a boundary triangulation to the vertex barycenter, and expand that barycenter as the uniform average of all vertices in each simplicial interpolation. For a point take weight one. If a finite symmetry group acts transitively on the vertices, average the rule over the group to get uniform mean weights.

Suppose:
1. **Two levels:** $|u\cdot v|=1$ for all $v\in V,u\in U$.
2. **Balanced means:** There are positive barycentric rules on each $F_u$ and $F_v^*$ with respective mean weights $b_{uv},b^*_{vu}$ satisfying
\[
                    p_u b_{uv}=q_v b^*_{vu}\qquad(v\sim u). \tag{2}
\]
Then the local linear growth assertion in (1) holds for $P$.

Here is a proof, including the first-order compactness and rigidity steps. Suppose it fails. After optimal linear alignment take origin-symmetric $K_j$ with
$\delta_j=\delta_P(K_j)>0$, $\delta_j\to0$, $(1+\delta_j)^{-1}P\subset K_j\subset(1+\delta_j)P$, and
$\limsup_j(\mathcal P(K_j)/\mathcal P(P)-1)/\delta_j\le0$.
Use gauges $\|x\|_K=h_{K^\circ}(x)$ and put
\[
 g_j(x)=\frac{1-\|x\|_{K_j}}{\delta_j},\qquad
 g_j^*(y)=\frac{1-\|y\|_{K_j^\circ}}{\delta_j}.
\]
These are concave and even, bounded by $1$ in absolute value on $\partial P,\partial P^\circ$ respectively. Take a common subsequence converging locally uniformly on each relative facet interior to concave functions $g,g^*$. Indeed on compact subregions a bounded concave function has a common Lipschitz bound by extending each line in the facet a fixed positive distance on both sides; exhaust finitely many facet interiors by compact subregions. With brackets denoting uniform facet averages, radial integration gives
\[
 \lim_j\frac{\mathcal P(K_j)/\mathcal P(P)-1}{D\delta_j}
   =\sum_u p_u\langle g\rangle_{F_u}
     +\sum_v q_v\langle g^*\rangle_{F_v^*}\le0. \tag{3}
\]
In fact the radial factor on $F_u$ to power $D$ is $(1-\delta_j g_j)^{-D}=1+D\delta_j g_j+O_D(\delta_j^2)$, and the radial volume measure on a flat facet is a constant multiple of its Euclidean area. Lower-dimensional faces have zero facet measure.

### 1.1. Coupling the two limiting facet families

For fixed $v\in V$ and $y\in\operatorname{relint}F_v^*$, choose any support maximizers $x_j\in K_j$ at $y$. Then $(x_j-v)/\delta_j$ is bounded for that fixed $y$: the linear function $y$ exposes $v$ uniquely on $P$, and
$1-y\cdot z\ge c_y|v-z|$ for $z\in P$ by checking the other vertices and taking convex combinations. Apply this to $z=x_j/(1+\delta_j)$, noting $y\cdot x_j\ge(1+\delta_j)^{-1}$. Let $\Xi_v$ be the union of all resulting cluster vectors over all such fixed $y$ and choices of maximizers. Each cluster vector $\xi$ satisfies
\[
 y\cdot\xi=-g^*(y)\quad\text{for its defining }y,\qquad
 u\cdot\xi\le1\quad\text{for all }u\sim v .
\]
Define $a_{vu}=\sup_{\xi\in\Xi_v}u\cdot\xi$, a finite number for every incidence. For *any* convex expressions in the relevant facet vertices one has
\[
 \begin{aligned}
 g^*(y)&\ge-\sum_{u\sim v}\lambda_u a_{vu}
 &&\text{if }y=\sum_{u\sim v}\lambda_u u\in\operatorname{relint}F_v^*,\\
 g(x)&\ge\sum_{v\sim u}\lambda_v a_{vu}
 &&\text{if }x=\sum_{v\sim u}\lambda_v v\in\operatorname{relint}F_u .
 \end{aligned} \tag{4}
\]
For the first inequality use a cluster vector defined by $y$. For the second, take one $\xi$ at $v$ along its defining subsequence. The point $z_j=x_j/(u\cdot x_j)$ lies in the plane of $F_u$, tends to $v$, and $g_j(z_j)\to u\cdot\xi$ by homogeneity since $\|x_j\|_{K_j}=1$. Fix $b\in\operatorname{relint}F_u$ and $0<r<1$. The point $(1-r)z_j+rb$ is eventually in a compact subregion of the relative interior. Concavity and convergence there give
$g((1-r)v+rb)\ge (1-r)u\cdot\xi+r g(b)$.
Now take the supremum in $\xi$, separately at each vertex; no common subsequence of maximizing vectors at different vertices is required. Combine these inequalities by concavity, then let $r\downarrow0$ at the interior point $x$. This proves (4).

Integrate (4) with the chosen barycentric rules. By (2) the two lower bounds in (3) cancel. Thus equality holds almost everywhere on every facet. It forces **affinity with the specified vertex values**: at an interior point of equality with all barycentric weights positive take a supporting affine majorant of the concave function on its facet. That majorant at each vertex is at least the prescribed vertex value, by approaching the vertex from an interior point and using (4). Equality at the chosen point and positivity of all weights force equality at every vertex. Interpolating again proves affinity on the full relative interior.

### 1.2. Complete signed incidence removes all but linear modes

Each affine function on a facet plane has a unique homogeneous linear extension since the plane does not contain zero. Write $g(x)=\alpha_u\cdot x$ on $F_u$ and $g^*(y)=\beta_v\cdot y$ on $F_v^*$, using the affine extensions at the vertices. Equation (4) and its equality case give
\[
                      \alpha_u\cdot v+\beta_v\cdot u=0\qquad(v\sim u).
\]
Evenness means $\alpha_{-u}=-\alpha_u$, $\beta_{-v}=-\beta_v$. By the two-level assumption the equation therefore holds for **every** $(u,v)$. Select a basis of $U$ and define $A$ by $A^Tu=\alpha_u$ on the basis. The equation gives $\beta_v=-Av$ for every $v$ and then $\alpha_u=A^Tu$ for all $u$ by spanning. Thus
\[
 g|_{F_u}(x)=u\cdot Ax,\qquad g^*|_{F_v^*}(y)=-y\cdot Av.
\]

Let $K'_j=(I-\delta_j A)K_j$ and define $g'_j,(g'_j)^*$ as before with the **old** denominator $\delta_j$. On compact subregions of each facet interior these tend uniformly to zero. Indeed for $x\in F_u$ in such a region, $w_j=(I-\delta_j A)^{-1}x$ satisfies $u\cdot w_j=1+\delta_j u\cdot Ax+O(\delta_j^2)$, and $w_j/(u\cdot w_j)$ stays in a compact interior region and tends uniformly to $x$. Multiply its $K_j$-gauge by $u\cdot w_j$ to get the new gauge. For the polar use $(I-\delta_j A)^T y$ in the old polar gauge, giving the same cancellation.

Optimality forbids this vanishing. Let
\[
  1+s_j=\max\!\big\{\max_{u\in U} h_{K'_j}(u),\ 
                    \max_{v\in V} h_{(K'_j)^\circ}(v)\big\}.
\]
These are exactly the two containment factors, so $s_j\ge\delta_j$ by optimality and $s_j=O(\delta_j)$ by the small linear change. Fix the maximizing side and vertex along a subsequence. In the first case choose $x_j$ with $u\cdot x_j=1+s_j$ in $K'_j$. Then $z_j=x_j/(1+s_j)\in F_u$ and $g'_j(z_j)=s_j/((1+s_j)\delta_j)$ has liminf at least one. The midpoints of $z_j$ and a fixed relative interior point of $F_u$ stay in a compact interior set, contradicting concavity and the vanishing limits. In the second case apply the same argument to the polar. This proves the criterion.

## 2. Signed permutation matrices and adjoining cube factors

Write $r=n^2$, $B=B_n^\pm$. The body $B$ is exactly the set of matrices with all absolute row and column sums at most one. Indeed the entrywise absolute matrix can be enlarged to a doubly stochastic matrix: distribute the row and column deficits by their outer product divided by the common total, if positive. By the Birkhoff–von Neumann theorem decompose that matrix into permutations and choose the entry signs independently with prescribed means to recover the original matrix. Conversely the inequalities hold at every signed permutation matrix. Each signed permutation is a vertex, as witnessed by its scalar product against itself. The polar vertices are exactly the signed rows and signed columns: the inequalities give this generating list for the polar and each normal defines a facet, since a matrix supported on that one row or column with matching signs and magnitudes $1/n$ satisfies only its chosen constraint with equality.

Every signed permutation has scalar product $1$ or $-1$ against each such normal. The group of row and column permutations, transposition, and independent entrywise sign changes acts transitively on incidences. Indeed take a signed permutation to the identity, then its stabilizer contains simultaneous row and column permutations, transpose and all off-diagonal sign changes, and these act transitively on the signed rows and columns whose diagonal entry is positive. In particular the vertex and polar vertex actions are transitive and the stabilizer of each facet is transitive on its vertices, on both sides. Thus the cone masses are uniform on each side, the rules may have uniform mean weights, and (2) follows by counting incidences. This proves the local assertion when $\ell=0$.

For $\ell>0$ let $C=[-1,1]^\ell$. In $P=B\times C$ all vertices are pairs, and the polar vertices are the embedded polar vertices of $B$ and of $C$. Thus two levels persist. Each factor has the same transitivity properties above. In particular the polar cone weights $q_v$ of the product are uniform by vertex transitivity of $P$, and every primal facet admits a rule with uniform mean weights, since it is a product of a factor facet and the other factor. The total primal cone masses for the two classes of facets are $r/D$ and $\ell/D$, distributed uniformly within each class: the factor-facet areas are multiplied by the other factor volume, and cone volumes use the factor $1/D$ in place of $1/r$ or $1/\ell$.

The polar facet at $(v,b)$ is the join of the embedded factor facets $F_v^*(B)$ and $F_b^*(C)$. At a uniform point of this join write $y=(t y_1,(1-t)y_2)$ with $y_i$ on the respective facets. The uniform measure has independent uniform $y_i$ and $t\sim\operatorname{Beta}(r,\ell)$: the parameterization scales the two directions tangent to the factors by $t$ and $1-t$, respectively, and the remaining transverse component of $(y_1,-y_2)$ has constant length since both factors lie in fixed nonzero support planes. Combine positive rules with weights $t,1-t$ accordingly. Their mean weights are uniform in each class, with class totals $r/D,\ell/D$. As exactly half of the vertices are incident to a given normal on either side within each relevant class, (2) holds: on an incidence of a class with total mass $s$ and $N$ polar vertices, both sides are $2s/(N|V|)$. This proves local growth for the product. Polarity preserves $\delta_P(K)$ when both arguments are polarized, and preserves $\mathcal P$.

## 3. Strictly above the cube, without appealing to general equality cases

For any unconditional $m$-body $L$ let $A,A^*$ be the positive orthant volumes of $L,L^\circ$ and $A_i,A_i^*$ the corresponding volumes in the $i$th coordinate hyperplanes. Unconditionality identifies these sections with projections, so corresponding sections are polar to each other. The elementary coordinate-pyramid recursion is
\[
                    A A^*\ge \frac1{m^2}\sum_i A_i A_i^* . \tag{5}
\]
Indeed for $x$ in the positive part of $L$, the pyramids to the coordinate faces lie in $L$ with disjoint interiors, so $\sum_i x_i A_i\le m A$. Thus $(A_i/(mA))_i$ belongs to $L^\circ$ by unconditionality. Applying the polar pyramid inequality there proves (5). From $AA^*=1$ in dimension one it follows inductively that $AA^*\ge1/m!$, with strictness propagating upward from any strict coordinate section. This is the classical unconditional Mahler argument; only its strict propagation is needed.

In $P$ take the four-coordinate section consisting of entries $(1,1),(1,2),(2,2),(2,3)$ of the matrix block. Its positive part is
\[
 \{x\ge0:x_1+x_2\le1,\ x_2+x_3\le1,\ x_3+x_4\le1\}.
\]
It has volume $\int_{u,v\ge0,\ u+v\le1}(1-u)(1-v)\,du\,dv=5/24$. This section is also the projection of $P$, hence generated by projections of signed permutations. The maximal possible nonzero supports there are precisely $\{1,3\},\{1,4\},\{2,4\}$: each is a partial matching extendable to a permutation, and every projected support is contained in one of these. All choices of signs occur. Thus the polar positive region has the same three path constraints in a permuted order (the path $3,1,4,2$). Its volume is also $5/24$, giving $AA^*=25/576>1/24$. Recursion (5) yields the strict inequality in (1).

## 4. Comparison and attribution

* The geometry of the signed Birkhoff polytope is classical: [R. C. Thompson, *Singular Values, Diagonal Elements, and Convexity* (1977), Theorem 4](https://doi.org/10.1137/0132003), also stated in [Kolesnik–Sanchez, *Coxeter Tournaments*, Theorem 6.5](https://arxiv.org/pdf/2302.14002#page=27). Section 2 recalls the elementary decomposition to specify the exact normalization; the matrix polytope itself is not new. Section 3 uses the coordinate-pyramid proof of the classical unconditional Mahler bound (Meyer and Reisner), not a new unconditional global inequality.
* [Kim, *Minimal volume product near Hanner polytopes*](https://arxiv.org/abs/1212.2544) proves strict local minimality in the full symmetric class at Hanner polytopes. These are global minimizers and have product $4^D/D!$, unlike the bodies here. The [general symmetric Mahler and equality-case preprint](https://mathcommunity.github.io/oai-math-revised/papers/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf) deals with the global problem, not exclusion or existence of nonglobal local minima.
* [Jiménez Cuevas, *Discrete Coplanarity Rigidity and Local Mahler Volume Growth Near the Cube*](https://arxiv.org/abs/2606.14709) studies radial deformations on a fixed cube stratum. [Guberman, *A connection between the Mahler conjecture and floating bodies*, Theorem 1.3](https://arxiv.org/pdf/2608.10994#page=3) gives a necessary facet-degree condition for local minima with bounded vertex count. Neither restriction is imposed here.
* Centrally symmetric two-level polytopes are a standard class. In particular [Kupavskii–Tsarev, *Stability for binary scalar products*](https://arxiv.org/abs/2404.17933) concerns the product of **numbers** of vertices and facets, not the primal and polar **volumes**. Our sufficient criterion needs the extra balanced positive barycentric rules; it is not a claim about every two-level polytope.
