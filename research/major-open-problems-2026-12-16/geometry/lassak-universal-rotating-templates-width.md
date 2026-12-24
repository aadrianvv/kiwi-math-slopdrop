# Sharp rotations in sets of prescribed minimum width

Research draft, 18 December 2026. Fixed orientation means that only translation is allowed once the copy's orientation is specified. A continuous full rotation means a continuous periodic family of translates indexed by that rotation. The variant that prescribes only an unoriented side line and additionally allows choosing either of the two opposite triangle orientations is not assigned a sharp constant here.

[Lassak, Colloq. Math. 149 (2017), printed p. 23](https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=3), conjectured that in any planar convex body of minimum width one, an equilateral triangle of width $1/2$ and a square of side $\sqrt{2-\sqrt3}$ can be rotated, and that an equilateral containing triangle makes the proposed sizes sharp. These constants hold with every orientation and with an actual continuous full rotation. The square constant follows from the general containment criterion below. The equilateral and higher-dimensional regular-simplex universal lower bounds can also be read off from the classical sharp [Steinhagen inradius inequality (1922)](https://abhandlungen.math.uni-hamburg.de/en/archiv.php?vol=1), by placing the simplex in the guaranteed ball. [Gritzmann–Lassak (1989)](https://link.springer.com/content/pdf/10.1007/BF02187752.pdf#page=8) give the corresponding lower bound $1/d$ without prescribing orientation. The general simplex width formula used in the proof is also the one-dimensional case of [Betke–Henk, *A generalization of Steinhagen's theorem*, Theorem 3.1](https://page.math.tu-berlin.de/~henk/preprints/betke%20henk%26a%20generalization%20of%20steinhagens%20theorem.pdf#page=6); we give a short direct proof.

## 1. A universal template criterion in every dimension

For a nonempty compact convex template $P\subset\mathbb R^d$, write $h_P$ for its support function, and set
\[
 C_d(P)=
 \max\left\{\sum_{i=0}^d h_P(v_i):
       \sum_{i=0}^d v_i=0,\quad
       \left|\sum_{i\in I}v_i\right|\le1\text{ for every }I\subset\{0,\dots,d\}\right\}.       \tag{1}
\]
This is a maximum on a compact feasible set (each singleton constraint bounds one vector). It is invariant under translations and orthogonal transformations of $P$ and homogeneous under dilations.

**Theorem.** For $w>0$, every convex body of minimum width at least $w$ contains a translate of $P$ if and only if $C_d(P)\le w$. If $C_d(P)>w$, a $d$-simplex of minimum width exactly $w$ already fails to contain a translate of $P$.

**Sufficiency.** For a body $K$, the possible translation vectors $z$ are the intersection of the halfspaces
\[
             u\cdot z\le h_K(u)-h_P(u),\qquad |u|=1.
\]
The halfspaces for the $2d$ signed coordinate vectors already confine the intersection to a compact box (or have empty intersection). Thus, if the intersection over all $u$ is empty, some finite subfamily is already infeasible by compactness. Helly then selects at most $d+1$ of these halfspaces. By the finite-dimensional alternative for linear inequalities, there are nonnegative multipliers $\lambda_i$, not all zero, with $\sum_i\lambda_i u_i=0$ and
$\sum_i\lambda_i(h_K(u_i)-h_P(u_i))<0$. Put $v_i=\lambda_i u_i$, padding with zeros if needed. For any subset $I$, $v_I=\sum_{i\in I}v_i$ has $-v_I$ equal to the sum over the complement. By subadditivity of the support function,
\[
 \sum_i h_K(v_i)\ \ge\ h_K(v_I)+h_K(-v_I)\ \ge\ w\,|v_I|.
\]
Let $M=\max_I|v_I|>0$. Divide the vectors by $M$ and apply (1). This gives $\sum_i h_P(v_i)\le C_d(P)M\le wM\le\sum_i h_K(v_i)$, a contradiction.

**Necessity.** If $C_d(P)>w$, take a witnessing tuple; we may take it to span $\mathbb R^d$. Indeed, spanning tuples are dense in the linear space $\sum_i v_i=0$ (choose the first $d$ vectors independently and set the last to be the negative sum). Normalize a sufficiently small perturbation by dividing by $\max(1,\max_I|v_I|)$; the strict inequality persists. Let $M=\max_I|v_I|$, now with $0<M\le1$. The simplex
\[
                    T=\{x:v_i\cdot x\le1/(d+1),\ 0\le i\le d\}
\]
has barycentric coordinates $\lambda_i(x)=1/(d+1)-v_i\cdot x$. Indeed this map identifies $\mathbb R^d$ affinely with the hyperplane $\sum_i\lambda_i=1$, and $T$ with its positive-coordinate simplex; each constraint is attained on its facet. Its minimum width is $1/M$. To see this, for any unit $\xi$, write a normalized affine projection on $T$ as the affine function taking values $t_i\in[0,1]$ at the vertices, where the projection range is the width $b$ in direction $\xi$. Its gradient is $\xi/b=-\sum_i t_i v_i$, which has norm at most $M$ by taking the maximum of a convex norm over the cube. Conversely the vertex values of an indicator of a subset attaining $M$ give an affine function of range $1$ and gradient norm $M$. Now $K=wMT$ has minimum width $w$, and $\sum_i h_K(v_i)=wM\le w<\sum_i h_P(v_i)$. A translate would contradict this inequality on summing the $d+1$ support constraints (the translation cancels), proving necessity.

## 2. Fermat lengths and the sharp rotating square

For $d=2$, the subset constraints in (1) are just $|v_i|\le1$ since the triple sums to zero. Thus
\[
 C_2(P)=\max_{p_0,p_1,p_2\in P}\ \min_{z\in\mathbb R^2}
                       \big(|p_0-z|+|p_1-z|+|p_2-z|\big).                \tag{2}
\]
Indeed one can take the maximum over the vectors and over the three supporting points in either order. For a fixed triple, every feasible vector sum paired with the points is at most the distance sum for any $z$, by $\sum_i v_i=0$. At a minimizer of the distance sum, the subgradient condition gives vectors of norm at most one summing to zero, with $v_i=(p_i-z)/|p_i-z|$ at the nonzero terms. They attain the distance sum. If $P$ is polygonal the maximum can be taken over vertex triples, since for any fixed vectors the maximizing points can be vertices.

For a square of side $a$, any three distinct vertices give a right isosceles triangle; repeated-vertex triples give at most its diagonal length $\sqrt2a$. For the triple $(0,0),(a,0),(0,a)$ use symmetry and convexity to take a minimizing point $(t,t)$, which lies in its triangle by orthogonal projection if necessary. The distance sum there is $\sqrt2t+2\sqrt{(a-t)^2+t^2}$; its derivative vanishes at $t=a(1-1/\sqrt3)/2$, and its minimum is $a(\sqrt6+\sqrt2)/2=a\sqrt{2+\sqrt3}$. Hence $C_2(P)=a\sqrt{2+\sqrt3}$.

The failing outer shape for a larger square can specifically be taken equilateral, as Lassak conjectured. At this genuine interior Fermat point the three unit vectors towards the three vertices sum to zero, so their angles are $120^\circ$. They are a full-rank feasible vector tuple with $M=1$ and objective $a\sqrt{2+\sqrt3}$, and give an equilateral triangle in the necessity construction. Thus $a=\sqrt{2-\sqrt3}$ is sharp even if only the side's unoriented line direction is specified (a square with one side parallel to that line has a single orientation up to its symmetries).

## 3. The regular simplex and the continuous motion

Let $u_0,\dots,u_d$ be the unit circumvectors of a regular simplex, so $\sum u_i=0$ and $u_i\cdot u_j=-1/d$ for $i\ne j$. For $P=R\operatorname{conv}\{u_i\}$, the value in (1) is
\[
 C_d(P)=\frac{(d+1)R}{M_d},
           \qquad M_d=\max_I\left|\sum_{i\in I}u_i\right|
                   =\sqrt{\frac{\lfloor(d+1)^2/4\rfloor}{d}}.            \tag{3}
\]
To see this directly, assign each input vector to a supporting vertex of $P$ and sum the vectors assigned to each vertex. The resulting tuple $(b_0,\dots,b_d)$ remains feasible, since the subset sums are among the old subset sums. The objective is now the linear form $R\sum_i u_i\cdot b_i$. Averaging under all simultaneous vertex permutations and their orthogonal realizations preserves feasibility and the linear objective. In the averaged tuple the $i$th vector is fixed by the stabilizer of $u_i$, hence is a multiple of $u_i$, with the same multiple for every $i$. This multiple is at most $1/M_d$. Equality follows from the tuple $u_i/M_d$. The subset norm formula follows from the Gram matrix. The barycentric-width calculation above gives $w(P)=R(d+1)/(dM_d)$, since the facet opposite $u_i$ has unit outward normal $-u_i$ and the altitude is $R(d+1)/d$. Thus the sharp universal width for a prescribed regular simplex orientation is $w/d$ in a body of minimum width $w$. The witnessing simplex is regular with outward normals $+u_i$. In the plane this gives exactly $1/2$ for the equilateral triangle in a continuous full rotation, with a regular triangle as worst body. If one only demands a chosen **unoriented** side direction and allows the copy to be turned to the opposite side of that line, the sharpness argument does not apply to this weaker triangle question.

Here is the continuity assertion at the exact proposed sizes, not just for smaller templates. First work in the plane and suppose $QP$ has a translate inside $K$ for every rotation $Q$, and $\operatorname{diam}P<w(K)$. Set $E_Q=\{z:QP+z\subset K\}$. It is nonempty, compact, convex, and uniformly bounded in $Q$. If it has no interior but positive affine dimension, choose a relative-interior point $z$ and a nonzero direction in the linear span of the fiber. Any active unit support normal at $z$ is orthogonal to that span, since small perturbations within the span are feasible in both signs. In fact zero must be in the convex hull of the active normals: otherwise a separating vector moves strictly away from every active hyperplane, and by compactness and continuity of the unit-normal constraints a sufficiently small such move gives positive slack uniformly, contradicting the lack of interior. A proper positive-dimensional planar fiber is a segment, so the only possible active normals perpendicular to it are a pair of opposite directions. Both would have to be active; their simultaneous tightness requires $w_K(u)=w_{QP}(u)$ in that direction, impossible since $\operatorname{diam}P<w(K)$. Thus in the plane every fiber is a singleton or has interior.

In either of these planar alternatives, $E_Q$ varies Hausdorff-continuously with $Q$. Every limit of feasible points is feasible by uniform convergence of the support constraints. If a limiting fiber is a singleton this and nonemptiness suffice. If it has interior, contracting that fiber a fixed positive fraction towards one interior point gives uniform strict slack, so the contracted set remains feasible at nearby rotations; let the fraction tend to zero. The center of the smallest circumscribed disk of $E_Q$ is a point of $E_Q$ and varies continuously (uniqueness of the Euclidean circumcenter and continuous convergence of maximal distance functions). It is therefore a continuous periodic selection along the full rotation. The two sharp planar templates have diameters $1/\sqrt3$ and $\sqrt{2(2-\sqrt3)}$, respectively, both less than one, as required. This establishes actual motion at equality.

For the regular simplex in arbitrary dimension, a fixed center of rotation at the sharp size is available directly from the classical Steinhagen inequality: the required circumradius is $wM_d/(d+1)$, the guaranteed inradius. The planar fiber argument is needed here for the sharper square not contained in that guaranteed disk.

As a check on (1), taking $P$ to be a ball of radius $R$ gives $C_d(P)=R(d+1)/M_d$, the Steinhagen relation. Indeed for uniformly random subsets $I$ of size $q$ in a zero-sum tuple,
\[
 \mathbb E|v_I|^2=\frac{q(d+1-q)}{d(d+1)}\sum_i |v_i|^2
       \ge \frac{q(d+1-q)}{d(d+1)^2}\Big(\sum_i|v_i|\Big)^2.
\]
Use a balanced $q$ and compare with the regular tuple. This recovers the classical ball theorem and is not a separate new result.