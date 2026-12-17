# Planar flat-floor sampling: a sharp mountain minimum for subprisms and a counterexample to the square maximum

Let $F=[0,1]\times\{0\}$. For a planar convex body $K$ with bottom face $F$, let $Q_K(n)$ be the probability that $n$ iid uniform points of $K$ are all vertices after adjoining $F$. Call $K$ a **subprism** if it is contained in $[0,1]\times[0,\infty)$, so
\[
            K=\{(x,y):0\le x\le1,\quad 0\le y\le G(x)\}
\]
for a nonnegative concave function $G$.

**Theorem.** For every subprism and every $n\ge2$,
\[
                     Q_K(n)\ge\frac{2^n}{n!(n+1)!},
\]
with equality exactly for triangles. The proposed upper bound by the square is false already for $n=3$ and an area-one subprism: a pentagon below has $Q_K(3)=10183/72000>5/36$.

The reference is [Marckert–Morin, *The Sylvester question in* $\mathbb R^d$: *convex sets with a flat floor*, arXiv:2411.08456v2, Conj. 1.8](https://arxiv.org/pdf/2411.08456v2#page=5), [Electron. J. Probab. 31 (2026), article 114](https://doi.org/10.1214/26-EJP1563). Their Definitions 1.2–1.3 distinguish subprisms from the more general class $\mathrm{CCSF}(F)$ allowed to overhang the floor. The upper conjecture fails even in the narrower class. Our lower proof here is for subprisms (and therefore also for their affine images preserving the floor as a set). This is an anchored problem, not the unanchored convex-position problem. The triangle value is due to Bárány–Rote–Steiger–Zhang; see also Marckert–Morin (1.7), Theorem 3.3, and Proposition 3.4 for the square. Their work gives the two-point minimum and the two-point subprism maximum, as well as a general planar recurrence.

## 1. Unordered edges and a tensor sum

First let $K$ be polygonal. Let $a_1,\ldots,a_m$ be the vectors along its upper path from $(0,0)$ to $(1,0)$, including any initial vertical rise and final vertical drop. They have nonnegative horizontal components and are ordered by decreasing slope, with vertical rays at the ends. Thus
\[
      \sum a_i=(1,0),\qquad 2|K|=\sum_{i<j} D_{ij},
      \qquad D_{ij}=-\det(a_i,a_j)\ge0.                              \tag{1}
\]
The area identity is the signed polygon area formula.

Let $\Delta_n=\operatorname{conv}(0,e_1,\ldots,e_n)$ in $\mathbb R^n$. In $(\mathbb R^2)^n$ form
\[
           B=\sum_i a_i\otimes\Delta_n,\qquad
           a\otimes z=(z_1 a,\ldots,z_n a).
\]
Thus $B$ consists of the first $n$ vectors of a list $b_1,\ldots,b_{n+1}$ formed by distributing each $a_i$ among the $n+1$ slots in nonnegative proportions summing to one. The final vector is determined by the total $(1,0)$.

Up to null sets these are precisely the unordered edge lists of convex chains from $(0,0)$ to $(1,0)$ inside $K$. To see this, sort the $b_j$ by decreasing slope. Their horizontal coordinates are nonnegative if they come from such distributions, and can be assumed positive off a null set. The sorted path is the graph of a concave function, and its maximum of $y-sx$ is $\sum_j(b_{j,y}-s b_{j,x})_+$ for every real $s$. This is at most $\sum_i(a_{i,y}-s a_{i,x})_+$ by the distribution rule, so the path lies below $G$.

Conversely, if the chain lies in $K$, the same positive-part inequality holds by taking maxima on the two paths. For arbitrary vectors $u_1,\ldots,u_{n+1}$, the function $H(v)=\max_j u_j\cdot v$ on the half-plane $v_x\ge0$ is a linear function plus a nonnegative combination of $(v_y-sv_x)_+$: restrict to $v_x=1$, decompose the convex piecewise-linear function by its slope jumps, then extend by homogeneity and continuity. Hence
\[
         \sum_j u_j\cdot b_j\ \le\ \sum_j H(b_j)
               \ \le\ \sum_i H(a_i).
\]
The right side is exactly the support function of the full distributed lists at $u$; separation gives the desired representation.

Off ties, sorting the $n$ sampled points by increasing abscissa produces the chain order on the event in question, and taking successive differences from the left anchor to these points has absolute Jacobian one. Restoring point labels multiplies by $n!$, whereas restricting to one prescribed decreasing order of edge slopes divides by $(n+1)!$: permutation of the edge slots preserves the volume in the first $n$ coordinates since the last vector is fixed by the sum. Therefore
\[
                         |K|^n Q_K(n)=\frac{\operatorname{vol}_{2n}(B)}{n+1}.
                                                                         \tag{2}
\]

## 2. A noncrossing volume expansion

Consider $2n$ vector labels $a_1,\ldots,a_{2n}$ as above, initially of positive horizontal length and strictly decreasing slope, but with no sum constraint. Let $M(S)$ denote the squarefree coefficient of $\prod_{i\in S}\lambda_i$ in
\[
               \operatorname{vol}_{2n}\Big(\sum_{i\in S}
                                 \lambda_i a_i\otimes\Delta_n\Big),
               \qquad S=\{1,\ldots,2n\}.
\]
For a shorter even ordered sublist $S'$ the same notation uses dimension $2n'=|S'|$. Set $M(\varnothing)=1$. Denote by $L(\pi)$ the number of ways to label the arcs of a noncrossing perfect matching $\pi$ on $S$ bijectively by $1,\ldots,n$ so that a containing arc has a smaller label. Write $D_\pi=\prod_{ij\in\pi,i<j}D_{ij}$. We claim
\[
                 M(S)=\sum_{\pi\ \rm noncrossing} L(\pi)D_\pi.       \tag{3}
\]

By homogeneity take $a_i=(1,-s_i)$ with strictly increasing $s_i$. Index the vertices of each simplex by $j=0,\ldots,n$ with $e_0=0$. Lift vertex $a_i\otimes e_j$ to height $\kappa_j s_i^2$ for fixed $\kappa_0<\cdots<\kappa_n$. In the Minkowski sum, scale the entire lifted summand by $\lambda_i>0$. A lower supporting direction with vertical coefficient one selects in the $i$th summand the minimizing vertices of
\[
             \varphi_j(s_i)=\kappa_j s_i^2+b_j s_i+c_j,
                  \qquad b_0=c_0=0 ,
\]
where the $2n$ horizontal dual coordinates specify the other $b_j,c_j$ arbitrarily. Projections of the lower faces subdivide the unlifted sum: they are the linear pieces of the least height as a function of the projection. The face choices are independent of the positive $\lambda_i$, and their projected volumes are volume polynomials. Any cell selecting just one vertex at some $i$ has volume independent of $\lambda_i$ by translation invariance and contributes zero to the squarefree coefficient.

For clarity, the lower envelope of these parabolas has at most $2n$ distinct tie abscissae, including isolated contacts. Insert the functions in increasing order of $\kappa_j$. When inserting $\varphi_j$, the set on which it is weakly smallest is the intersection of bounded intervals $\{\varphi_j\le\varphi_k\}$ over older functions, so is an interval, a singleton, or empty. The new function can create at most two new tie abscissae and removes any older tie in its strict interior. Thus if every $s_i$ has a tie, every insertion creates two distinct new endpoints, none coincident with an old tie, and destroys no old tie. The new interval lies in one region where a single parent function was smallest. The final intervals form a noncrossing matching of the $s_i$, with nesting labels increasing. Exactly two functions tie at each $s_i$.

Conversely for every such labeled matching define the parabolas recursively starting from $\varphi_0$, the ambient parent. If label $j$ occupies $[s_l,s_r]$ with immediate parent $k$, set
\[
            \varphi_j(s)=\varphi_k(s)
                  +(\kappa_j-\kappa_k)(s-s_l)(s-s_r).
\]
On insertion the function wins precisely its interval. Outside, it is above its parent; inside, the parent was active. This constructs exactly one dual direction, by the two prescribed equalities, for every labeled matching.

The corresponding projected mixed cell is a parallelepiped: the two generators for an arc $[l,r]$ with parent $k$ are $\lambda_i a_i\otimes(e_j-e_k)$ for $i=l,r$. The $n$ differences $e_j-e_k$ form a unimodular basis since $k<j$. Its volume is therefore $D_\pi\prod_i\lambda_i$. This proves (3). By continuity of mixed volume it extends to repeated directions and vertical endpoints.

## 3. A hole-moving identity

Let $H(S)=\sum_{\sigma}D_\sigma$ sum over **all** perfect matchings. We show
\[
                             H(S)\le n!\,M(S).                      \tag{4}
\]
The key identity is
\[
       \sum_{j\ne1}D_{1j} M(S\setminus\{1,j\})
          =\sum_{\pi\ \rm noncrossing} s_1(\pi)L(\pi)D_\pi,         \tag{5}
\]
where $s_1(\pi)$ counts arcs inside the first arc (the one starting at 1), including that arc itself.

Remove point 1. In a summand on the left of (5), regard $j$ as a hole in a labeled noncrossing forest on the remaining ordered line, with labels $1,\dots,n-1$. If an arc covers the hole, let $[l,r]$ be the innermost such arc. Use
\[
                        D_{1j} D_{lr}=D_{1l}D_{jr}+D_{1r}D_{lj}
                      \qquad(1<l<j<r)
\]
to move the hole to $l$ or $r$, retaining the old arc's label on its shortened interval. Each choice preserves the increasing-label rule: the shortened arc has lost some descendants, but has acquired none. Repeat until the hole is exposed, i.e. outside all arcs. The number of covering ancestors decreases by one at every step.

Every exposed labeled forest occurs with multiplicity exactly $n$ after this procedure. One history is already exposed. Each other history is specified by the original innermost covering label $k\in\{1,\ldots,n-1\}$. To reverse such a history, work first with the entire exposed forest. Among the top-level trees from the hole toward and including the tree containing label $k$, select the root with smallest label. Expand its arc over the intervening trees up to the hole, moving the hole to the former near endpoint of that arc. The expansion preserves the labeling since its root has smaller label than every newly covered tree root. The new hole and label $k$ are both inside that arc, with $k$ possibly its own label. In the latter case stop; otherwise repeat inside the expanded arc, where the hole is exposed relative to the children. The process terminates since the containing labels strictly increase and are at most $k$. Each reverse step is forced: it must enclose $k$, either already in its tree or in one of the intervening trees, and its label must be smaller than those of any trees newly enclosed. Thus it must be the stated minimum. These operations are exactly inverse to the two shortenings, proving the multiplicity.

Restore the edge from 1 to the exposed hole. For a fixed resulting matching $\pi$, the number of remaining labelings equals the number of increasing labelings of $\pi$ with label 1 assigned to its first root. This is $s_1(\pi)L(\pi)/n$ by interleaving the independently ordered first tree and the rest. The multiplicity $n$ proves (5).

Pairing the first point in $H$ and using induction, then (5), gives
\[
 H(S)\le(n-1)!\sum_{j\ne1}D_{1j}M(S\setminus\{1,j\})
       \le n!\,M(S),
\]
with the empty case immediate.

## 4. Restoring multiplicities and strictness

The desired tensor inequality is
\[
 \operatorname{vol}_{2n}\Big(\sum_i\lambda_i a_i\otimes\Delta_n\Big)
       \ \ge\ \frac{1}{(n!)^2}
                      \left(\sum_{i<j}\lambda_i\lambda_j D_{ij}\right)^n
                    \qquad(\lambda_i\ge0).                          \tag{6}
\]
It holds coefficientwise. For the squarefree term on $2n$ labels, the right coefficient is $H(S)/n!$, so (4) suffices. For a monomial of arbitrary multiplicities replace each vector by a consecutive block of as many equal clones as its multiplicity. On both sides the original variable is replaced by the sum of the clone variables, since products of determinants of parallel clones vanish whenever two such clones are paired and the simplices add homothetically. Dividing the resulting squarefree comparison by the product of the multiplicity factorials gives the desired coefficient. With (1)–(2) this proves the lower probability bound.

For two independent directions, (6) is equality by a linear change of basis giving the direct product of two simplices. With at least three directions choose three in order, and take a block of one first, $n$ middle and $n-1$ last clones. The matching of the first two points, followed by the completely nested matching on the remaining $2n-2$ points, is noncrossing and has positive determinant product, with first component size $1<n$. Hence the last inequality in the proof of (4) is strict.

This strictness survives approximation. Approximate a general concave roof uniformly by inscribed piecewise-linear interpolants on successively finer partitions, keeping any nonzero vertical sides. The areas and configuration probabilities converge by dominated convergence. If the upper path is not a two-edge path, there exist three disjoint closed intervals of directions in path order, with strictly positive lower bounds on the determinants of unit vectors from the first and second intervals and from the second and third intervals, and each carrying a positive lower bound on edge length in the approximants. Indeed the graph has monotone derivative, is absolutely continuous, and if the essential derivative values together with the vertical sides yielded only two directions it would be a two-edge path. Otherwise choose three support directions of this length distribution with disjoint small neighborhoods. Segment slopes in the approximants converge at differentiability points; bounded slopes in each chosen nonvertical neighborhood give the required positive length, and vertical sides are unchanged. Now treat the three groups of edges with multiplicities $1,n,n-1$. The preceding noncrossing term gives a uniform positive lower bound times the corresponding product of the three total lengths with those powers: sum over choices with repetition and divide by multiplicity factorials, or simply choose the ordered slots independently in the three groups and divide by $n!(n-1)!$. Thus the limit is strict as claimed.

## 5. A pentagon above the square

On $[0,1]$ put
\[
          G_t(x)=1+t(4\min(x,1-x)-1),\qquad 0\le t\le1.
\]
It is concave, has integral one and interpolates the square and a triangle. We compute
\[
                 Q_{G_t}(3)=\frac{3t^3-12t^2+3t+10}{72}.           \tag{7}
\]

Here is a short use of the planar floor decomposition of Marckert–Morin, §3. For three ordered abscissae, integrate the heights making a concave chain. The volume is homogeneous of degree three in the ceiling, so multiplying it by three is the sum of the three upper-face integrals with a pinned height $G_t(x)$ multiplied by that height. Directly, partition according to which sampled height divided by its ceiling is largest, scale every height by that common factor, and integrate its square from zero to one. Once pinned the other points must be in the two caps over the chords from the floor endpoints to $(x,G_t(x))$. Concavity on the two sides suffices globally since the chain touches a concave ceiling at the join. Subtract the chord on each side.

By symmetry take $x\le1/2$. Write
\[
 e=1-t,\quad g=e+4tx,\quad h=1+t-\frac{g}{2(1-x)},\qquad
 l=\frac{xe}{2},\qquad r=\frac{(1-x)e}{2}+t(1-2x).
\]
The left cap is a triangle of area $l$ and the right cap has area $r$, with roof values $0,h,e$ at $x,1/2,1$ after subtracting the chord. The square integral of this last roof is
\[
                    I=\frac{(1/2-x)h^2}{3}+
                                 \frac{h^2+he+e^2}{6}.
\]
For a general cap of base length $L$, area $r$ and roof square integral $I$, the ordered two-point convex-chain volume is $r^2/2-LI/4$: for one point at height $y$ the triangle it excludes has area $Ly/2$, and the two possible exclusions have disjoint interiors in configuration space. Consequently the three possible splits contribute
\[
           B=l^2/6+lr+r^2/2-(1-x)I/4.
\]
Restoring the $3!$ labels and the reflection factor gives $Q_{G_t}(3)=4\int_0^{1/2}g B\,dx$, yielding (7) by expansion. At $t=1/10$ the value is $10183/72000$, larger than $5/36=10000/72000$ for the square.
