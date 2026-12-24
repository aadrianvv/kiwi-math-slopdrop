# A third regime below both classical mean deficits: countably generated zonoids

Research draft. This concerns the **lower** side of the two unnumbered guesses immediately after (3.11) on [p. 675 of Bárány, *Intrinsic volumes and f-vectors of random polytopes* (1989)](https://www.renyi.hu/~barany/cikkek/34.pdf#page=5). The paragraph highlights the surface area case in dimension three. The proposed lower order for the expected $j$th intrinsic-volume deficit is $n^{-\beta}$ with
$$
        \beta=\max\left\{\frac{2}{d+1},\frac1{d-j+1}\right\},
$$
with a positive constant allowed to depend on the fixed body. [Theorems 3–4, p. 674](https://www.renyi.hu/~barany/cikkek/34.pdf#page=4) give the underlying smooth and fixed-polytope orders. The gap for arbitrary bodies is also described by [Bárány's 2008 survey immediately after (6.3), printed p. 344](https://www.renyi.hu/~barany/cikkek/113.pdf#page=6). The example here has strictly **smaller** mean deficit than the proposed lower order for every $1<j<d$. It does not determine the sharp minimum over all bodies.

## 1. Statement

Fix integers $d\ge3$, $1<j<d$ and set
$$
       f=j-1,\qquad k=d-j,\qquad
       b=\frac{P+1}{P+2},\qquad \alpha=\frac1{1+kb},
$$
where the real parameter $P>0$ satisfies
$$
                      (P+1)(1-\alpha)>1 .
 \tag{1}
$$
We construct a **fixed** full-dimensional centrally symmetric zonoid $K$ as a convergent countable sum of segments, depending on $d,P$. For the convex hull $K_n$ of $n$ independent uniform points of $K$, or a Poisson sample there of expected size $n$, with empty-hull intrinsic volumes zero, this body satisfies
$$
      \frac{\mathbb E[V_j(K)-V_j(K_n)]}{V_j(K)}
                      \asymp_{d,P} n^{-\alpha}.
 \tag{2}
$$
Write $K[t]$ for the set of points in $K$ at which every closed cap containing the point has volume at least $t|K|$. We also have
$$
          \frac{V_j(K)-V_j(K[t])}{V_j(K)}
                       \asymp_{d,P} t^\alpha .
 \tag{3}
$$
All orders are for $n\to\infty$ or $t\downarrow0$. The constants can be allowed to depend on the fixed construction. Rescaling to volume one or to $V_j(K)=1$ preserves both relative estimates. For fixed $K$ they also give the absolute orders.

In particular $P=2/k$ gives
$$
   \alpha=\frac{2(k+1)}{k^2+4k+2}>\max\left\{
                      \frac1{k+1},\frac2{k+j+1}\right\}.
$$
Indeed $(P+1)(1-\alpha)=(k+2)^2/(k^2+4k+2)>1$, and $(k+1)(k+3)>k^2+4k+2$. For $d=3,j=2$ this gives order $n^{-4/7}$ rather than the proposed $n^{-1/2}$. Varying $P$ in a neighborhood of $2/k$ gives a continuum of different orders below the two classical ones. These are fixed-body counterexamples, distinct from upper-extremum examples with unusually **large** deficits.

## 2. The segment directions

Use dyadic levels $H=2^{-m}$ for all integers $m\ge m_0$ sufficiently large, choosing $m_0$ depending only on $d$. Fix a small number $\epsilon>0$ depending only on $d$. There are sets of at most $C_d/H$ unit vectors at each level, in joint linear general position (any at most $d$ of the resulting list are independent), with this property:
$$
 \begin{gathered}
  \text{For every orthogonal pair of unit vectors }\theta,e
  \text{ there is a level-}H\text{ vector }u\\
           H\le\theta\cdot u\le2H,\qquad |u-e|\le\epsilon.
 \end{gathered}
 \tag{4}
$$
Here only the first coordinate condition narrows with $H$. To see why the cardinality is linear in $1/H$, first fix one orthogonal pair $\theta_*,e_*$. On a short fixed great-circle arc $u(t)=e_*\cos t+\theta_*\sin t$ about $t=0$, the scalar $\theta\cdot u(t)$ crosses zero with derivative bounded below, for all pairs in a sufficiently small neighborhood of the fixed pair, and all arc points are within $\epsilon/2$ of $e$. Shrink the neighborhood so the two endpoint values straddle a fixed interval about zero. By compactness finitely many such arcs suffice for the space of pairs. On each arc sample an $H/20$ mesh including endpoints. For small $H$ one mesh point approximates a point with scalar $3H/2$, since the arc has unit speed. Perturb each point by less than $H/20$ on the sphere to ensure the stated general position by avoiding spans of earlier sets of at most $d-1$ vectors, proceeding through the levels in order. This preserves (4).

Index the whole list by $i$, writing $H_i,u_i$ for its levels and unit vectors, and set
$$
       l_i=H_i^{P+1},\qquad
       K=\sum_i[-l_i u_i,l_i u_i].
$$
We may include an initial orthonormal basis with unit lengths in the list, treated as level $1$, enforcing general position also relative to that basis. We do so, hence $B^d\subset K$. The series of lengths converges by $P>0$ and the level counts. Thus $K$ is the compact set of all sums with coefficients in the indicated intervals, and the finite partial zonotopes converge in Hausdorff distance. Also $K$ lies in a fixed ball. A useful consequence of (1) is
$$
                         \sum_i l_i^{1-\alpha}<\infty.
 \tag{5}
$$

## 3. Projected facets and their full radial measure

Use the classical Cauchy–Kubota formula: $V_j$ is a dimensional factor times the Haar average of $j$-volume of the orthogonal projections to $j$-planes $E$. For almost every $E$ every subset of at most $j$ of the projected directions is independent, since each fixed set loses rank only on a null set and the list is countable. Fix such an $E$, write $\pi=\pi_E$ and $Q=\pi K$.

For each unordered $f$-set $I$ of indices put
$$
     U_I=\operatorname{span}\{u_i:i\in I\},\qquad
     D_I=\left|\bigwedge_{i\in I}u_i\right|,\qquad
     D_I(E)=\left|\bigwedge_{i\in I}\pi u_i\right|\le D_I .
$$
There are two unit normals $\theta$ on the line $E\cap U_I^\perp$. All other generators have nonzero scalar product with each such $\theta$. The corresponding support face in $K$ is the parallelotope of points
$$
  z=z(I,\theta,t)=\sum_{i\notin I}\operatorname{sign}(\theta\cdot u_i)l_i u_i
                                  +\sum_{i\in I} t_i l_i u_i,
                    \qquad -1\le t_i\le1 .
 \tag{6}
$$
Indeed maximizing each summand is necessary and sufficient by absolute convergence. It projects to a facet of $Q$. The radial map
$$
                    (v,t)\longmapsto (1-v)\pi z,\quad 0<v<1,
$$
has absolute Jacobian
$$
                h_K(\theta)(1-v)^f D_I(E)\prod_{i\in I}l_i ,
 \tag{7}
$$
where $h_K$ is the support function.

These pyramids account for the entire volume of $Q$ up to null sets. For clarity, the finite projected zonotopes have exactly the listed facets with available indices by general position: an exposed facet needs precisely $j-1$ projected directions perpendicular to its normal. The ordinary pyramid volume sum for each finite zonotope uses (7) integrated over the parameter boxes and summed over both signs and all available tuples, with the finite support function. All summands increase to the corresponding ones for $K$, and projected volumes converge to $|Q|_j$ by Hausdorff convergence. Thus the limiting sum is $|Q|_j$. The limiting pyramids have disjoint interiors because a ray from the interior origin meets the boundary at a unique point and distinct supporting facets have disjoint relative interiors. This proves the assertion. In dimension two this is also the familiar additivity of planar surface-area measure under Minkowski addition, expressed at the level of the edge lengths; the finite pyramid argument avoids any regularity assumption on the limiting boundary.

## 4. A centered box at every facet ray

For $0<v\le v_0$ sufficiently small, all $I,\theta,t$ as in (6), put
$$
        L_i=(1-|t_i|)l_i,\qquad m_K(y)=|(K-y)\cap(y-K)| .
$$
We claim
$$
                  m_K((1-v)z)\gtrsim_{d,P}
                         v^{1+kb} D_I\prod_{i\in I}L_i .
 \tag{8}
$$
This estimate is in the **full body**, not just its projection. Its proof avoids inverting the map on a nearly degenerate projected face.

Choose a level $H$ with $H\asymp_{d,P} v^{1/(P+2)}$ and $H^{P+2}\le c_d v$ for a sufficiently small fixed $c_d>0$, for instance the largest eligible dyadic level. Put $W=H^{P+1}\asymp_{d,P} v^b$. Choose an orthonormal basis $e_1,\ldots,e_{d-1}$ of $\theta^\perp$ with the first $f$ spanning $U_I$. By (4) select vectors $u_a^+,u_a^-$ at level $H$ within $\epsilon$ of $e_a,-e_a$ respectively, all with $\theta\cdot u_a^\pm\in[H,2H]$. They are distinct and outside $I$ and all have positive sign in (6). Write $p_a^\pm$ for their projections to $\theta^\perp$.

There are coefficients $c_a^\pm\in[1/4,3/4]$ satisfying
$$
                    \sum_{a=1}^{d-1}(c_a^+p_a^++c_a^-p_a^-)=0.
$$
Indeed fix $c_a^-=1/2$ and solve using the matrix of the $p_a^+$, which is within $O_d(\epsilon)$ of the identity in this basis; take $\epsilon$ small. Thus
$$
   W\sum_a(c_a^+u_a^++c_a^-u_a^-)=\delta\theta,\qquad
   0<\delta\le C_d W H\le v/4
$$
by the choice of $c_d$. Reduce the corresponding positive support coefficients of $z$ by these fractions of $W$ to get $z'=z-\delta\theta\in K$. In $K$ about $z'$ we may vary each original $I$ coefficient independently by $\pm L_i$ and the $k$ new positive-direction coefficients indexed by $a>f$ by $\pm W/4$. There is no shortage of margin on any of these new segments.

Now use
$$
             (1-v)z=(1-v)z'+v\left(\frac{(1-v)\delta}{v}\theta\right).
$$
The last point is in the ball of radius $1/4$, so one can add to it independent increments $\pm\theta/2$ while remaining in $K$. By convexity this constructs a full-dimensional centered parallelotope in $K$ at $(1-v)z$ with half-width vectors
$$
       ((1-v)L_i u_i)_{i\in I},\qquad
       ((1-v)(W/4)u_a^+)_{f<a\le d-1},\qquad (v/2)\theta .
$$
The absolute determinant of the underlying unit directions is at least $c_d D_I$: first take the wedge of the $I$ vectors, then project the others to its orthogonal complement, where the new vectors are within $\epsilon$ of the remaining orthonormal directions. Taking $v_0<1/2$ proves (8), including all arbitrarily short or nearly dependent original directions. For $v\ge v_0$ the point $(1-v)z$ contains a centered ball of radius $v_0$ in $K$, since $vB^d\subset vK$.

## 5. Mean and floating upper bounds

If a point $y$ is the center of a symmetric convex subset of $K$ of volume $a_0>0$, its miss probability for the full hull is at most $C_d\exp(-c_d n a_0/|K|)$. Indeed normalize a central John ellipsoid of that subset to the unit ball. Small fixed balls about the vertices of an interior simplex strictly enclosing zero each have probability $\gtrsim_d a_0/|K|$, and one point in each forces inclusion. Use a union bound for the iid or Poisson sample. In addition any cap containing its center has volume at least $a_0/2$ by symmetry.

A projected miss at $(1-v)\pi z$ implies the corresponding full miss at $(1-v)z$. Thus for small $v$ the projected miss probability is bounded by
$$
              C\exp\!\left(-cn v^{1/\alpha}D_I
                                     \prod_{i\in I}(1-|t_i|)l_i\right).
$$
Integrate first in $v$ with (7), using
$\int_0^\infty e^{-a v^{1/\alpha}}\,dv=C_\alpha a^{-\alpha}$ for $a>0$. Then integrate in the $t_i$, using $\alpha<1$. The contribution to expected projected deficit from one tuple and either sign is at most
$$
               C n^{-\alpha} D_I(E)D_I^{-\alpha}
                                    \prod_{i\in I} l_i^{1-\alpha}.
$$
The complementary interval $v\ge v_0$ costs at most $C e^{-cn}$ in total by the uniform ball. As $D_I(E)D_I^{-\alpha}\le D_I^{1-\alpha}\le1$, the constants are uniform even on nearly singular projected tuples. Sum using (5) and integrate in $E$. This proves the upper bound in (2).

The full point belongs to $K[t]$ whenever the right side of (8), with its fixed positive constant, is at least $2t|K|$. For small $t$ this is automatic on $v\ge v_0$ by the ball bound. The potentially missing interval in each remaining ray therefore has length at most
$$
             C t^\alpha\left(D_I\prod_{i\in I}(1-|t_i|)l_i\right)^{-\alpha},
$$
apart from null endpoints. The same integration gives the upper bound in (3). This uses only one full point over the given projection, not a commutation of floating bodies with projections.

## 6. Matching lower bounds by one family of facets

Fix a single $f$-tuple $I$, for example the first $f$ coordinate directions, and write $U=U_I$. For Haar $E$, choose either of the two signs of its normal $\theta\in E\cap U^\perp$ with equal probability. The resulting $\theta$ is uniform on the unit sphere of the $(k+1)$-dimensional space $U^\perp$, by invariance under rotations fixing $U$. For $i\notin I$ write $p_i=\pi_{U^\perp}u_i\ne0$. For any $0<q<1/2$,
$$
             \mathbb P\{|\theta\cdot u_i|<q|p_i|\}\le C_k q
$$
by the spherical band estimate, also for $k=1$.

Let $h>0$ be small and $\ell=h^{1/(P+2)}$ (not necessarily dyadic). Call a direction $i\notin I$ exceptional if $|\theta\cdot u_i|<c\ell |p_i|$, for a small fixed $c>0$. At levels $H_i\ge\ell$ their probability of occurring at all is at most $C c\ell\sum_{H\ge\ell} H^{-1}\le C'c$ by a union bound, including the basis. At levels $H_i<\ell$ the expected total $\sum_{\rm exceptional} l_i |p_i|$ is at most
$$
                  C c\ell\sum_{H<\ell} H^P\le C_P c\ell^{P+1}.
$$
Therefore with probability at least $3/4$ there are no coarse exceptional directions and the fine exceptional total is $O_{d,P}(\ell^{P+1})$, by taking $c$ small and using Markov's inequality. Also $D_I(E)\ge c'_d>0$ with probability at least $3/4$ for a sufficiently small constant since the determinant is positive almost surely. The intersection has probability at least $1/2$ for **every** small $h$.

On this event the full cap
$$
                    \{x\in K:\theta\cdot x\ge h_K(\theta)-h\}
$$
has volume $O_{d,P}(h^{1+kb})$. In fact, relative to the positive or negative maximizing endpoint of each segment outside $I$, any cap point uses nonnegative reductions $0\le d_i\le 2l_i$ satisfying $\sum_{i\notin I} |\theta\cdot u_i|d_i\le h$. The total projected displacement in $U^\perp$ from the nonexceptional segments is at most $h/(c\ell)$; that from the exceptional segments is $O(\ell^{P+1})$. Both are $O(h^b)$. The $I$ coordinates do not affect this projection. Thus the cap has width at most $O(h^b)$ in each of the $k$ directions of $U^\perp\cap\theta^\perp$, width at most $h$ in the normal direction, and bounded width in $U$. This proves the volume bound.

Take $h=c_0 n^{-\alpha}$ with $c_0$ small. With probability bounded below in either sampling model the indicated cap is empty on each such fixed plane and sign. In that case all points of its projected facet pyramid with $0<v<h/h_K(\theta)$ are missed. By (7) this region has volume $\gtrsim h$ since $D_I(E)$ is bounded below on the event and the selected lengths are fixed. Integrating the expected loss over the planes and signs, whose good set has probability at least $1/2$, gives the lower bound in (2). For $h=c_0 t^\alpha$ choose $c_0$ so that the cap has relative volume less than $t$; the same projected pyramid portion is missing from $\pi_E K[t]$. This proves the lower bound in (3) and finishes the proof. $\square$
