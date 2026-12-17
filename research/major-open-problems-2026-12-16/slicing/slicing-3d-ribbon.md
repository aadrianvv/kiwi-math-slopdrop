# Triangle and parallelogram facets at a 3D symmetric slicing maximizer

**Theorem.** Let $K\subset\mathbb R^3$ be a centrally symmetric polytope, locally maximizing the isotropic constant among **all** centrally symmetric convex bodies. If each facet is either a triangle or a parallelogram, then
\[
                         L_K\le 1/\sqrt{12},
\]
with equality only for parallelepipeds. In fact, a maximizer in this class is either affinely a prism over a regular even polygon or satisfies strict inequality by a uniform solid-angle gap.

This is a structural restriction on potential global counterexamples. It does not prove the inequality for arbitrary polytopes just by assuming this face list: that subclass need not be preserved under the variations used below. A local maximum only **within** that subclass does not suffice. The all-triangle and all-parallelogram cases already follow from [Kipp, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2407.01353#page=3); the point here is to treat arbitrary mixtures with no condition on a vertex star. The proof uses Kipp's facet stationarity and adapts the cubical-zone argument in his §5. Priority for the mixed result is provisional.

## 1. Normalization and the angle test

Translate and transform linearly so $K=-K$ has covariance $I$. Write $V=|K|$ and $q(x)=|x|^2-5$. Then $L_K^3=1/V$. For each facet $F$, let $E_F$ be uniform area average, $h_F$ the distance to its plane and $A_F$ its area. First-order stationarity gives
\[
                        E_F q=0,\qquad E_F xq=0 .              \tag{1}
\]
Indeed vary the plane and its opposite independently of all other opposite pairs. The first variation of $\log\det(\int_K xx^\top dx)-5\log V$ is the boundary integral of $q$ times the normal speed, divided by $V$, and all affine speeds on the plane are available. The two opposite contributions agree. This is exactly the affine-test part of the cited necessary conditions.

Also $|x|\le\sqrt{10}$ for every $x\in K$. For a unit direction let $h$ be its support value and $A(t)$ its section area at height $t$. For $0\le s<t<h$ a homothety toward a supporting point shows $A(t)/(h-t)^2\ge A(s)/(h-s)^2$. Thus the second moment on $[0,h]$ with weight $A$ is at least that for weight $(h-t)^2$, namely $h^2/10$, by monotonicity of the likelihood ratio. By symmetry and isotropy this moment equals one.

The solid angle at 0 subtended by $F$ is $h_FA_F E_F |x|^{-3}$, by radial projection. The angles sum to $4\pi$ and $\sum_F h_FA_F=3V$. Hence it suffices to prove the following upper bound on each facet, or deal separately with an exceptional geometry:
\[
 E_F |x|^{-3}\le\frac{\pi}{18\sqrt3}
 \quad\Longleftrightarrow\quad
 E_F g(q/5)\le T:=\frac{5\sqrt5\pi}{18\sqrt3},
 \qquad g(z)=(1+z)^{-3/2}.                                    \tag{2}
\]
Indeed this implies $V\ge24\sqrt3$. We use $T>1.126$.

We will use the elementary polynomial bound
\[
      g(z)\le 1-\tfrac32z+\tfrac52 z^2-\tfrac{13}8 z^3=:C(z),
                   \qquad -1/3\le z\le1 .                     \tag{3}
\]
The cubic Hermite interpolant to $g$ at $-1/3,0,0,1$ majorizes $g$, since $g^{(4)}>0$ and $(z+1/3)z^2(z-1)\le0$. Its difference from $C$ vanishes to order two at zero. The polynomial $C$ dominates $g$ at both endpoints by substitution, so the linear factor of $C$ minus the interpolant after dividing by $z^2$ is nonnegative on the interval.

## 2. Every stationary triangle passes the test

Write the vertices as $v_1,v_2,v_3$, put $S=\sum v_i$ and $q_i=q(v_i)$. The uniform barycentric vector $\lambda$ has moments
\[
 E\lambda_1^a\lambda_2^b\lambda_3^c=2a!b!c!/(a+b+c+2)!.
\]
In (1) the constant and barycentric tests therefore say
\[
     \sum_i|v_i|^2+|S|^2=60,\qquad |v_i|^2+S\cdot v_i=20 .
\]
Thus $v_i\cdot v_j=10-|v_i|^2-|v_j|^2+|v_k|^2$ for distinct indices. We obtain the edge identity
\[
    E_{[v_i,v_j]} q=q_k/3,\qquad
    |v_i-v_j|^2=3(q_i+q_j)-2q_k .                            \tag{4}
\]
Also $0\le q_i\le5$: for the lower bound write $a_i=v_i-S/3$ and $\mu=\sum_i|a_i|^2/12$. The same identities give $q_i=\tfrac35(|a_i|^2+\mu)$; use the isotropic radius bound for the upper bound.

By (4),
\[
 z=q\left(\sum_i\lambda_i v_i\right)/5
      =\sum_i (q_i/5)w_i,\qquad
 w_i=3\lambda_i^2-2\lambda_i+2\lambda_j\lambda_k.
\]
The expectation of $g(z)$ is convex in the three coefficients on their whole unit cube. We verify the domain and bound at the corners by the number of ones, including even triples that need not correspond to actual triangles.

* Zero ones gives 1.
* One gives $z=w_1\in[-1/3,1]$ (use $2\lambda_2\lambda_3\le(1-\lambda_1)^2/2$ for the upper bound). Its first three moments are $0,2/45,1/105$. By (3) the average is at most $1+(5/2)(2/45)-(13/8)(1/105)<1.10$.
* Three gives $z=2\sum_i\lambda_i^2-1\in[-1/3,1]$. This is the triangle with vertices $\sqrt{10}\,e_i$. By the solid angle $\pi/2$ of the octant, or the volume of the octahedron, $E|x|^{-3}=\pi/10^{3/2}<\pi/(18\sqrt3)$.
* Two gives $z=\lambda_1^2+\lambda_2^2-4\lambda_1\lambda_2\in[-1/2,1]$. Put $s=\lambda_1+\lambda_2$, $u=(\lambda_1-\lambda_2)/s$, so $s$ has density $2s$ and $u$ is conditionally uniform on $[-1,1]$. Integrating in $u$ and then substituting $v=\sqrt{1+s^2}$ gives
\[
  E g(z)=\int_0^1\frac{2s\,ds}{(1-s^2/2)\sqrt{1+s^2}}
       =\int_1^{\sqrt2}\frac{4\,dv}{3-v^2}
       =\frac4{\sqrt3}\operatorname{arctanh}
                     \frac{\sqrt3(\sqrt2-1)}{3-\sqrt2}< T.
\]
For a rational check the argument is $<a=45242/100000$ by $\sqrt3<1.732051$, $\sqrt2<1.414214$. The upper bound $\sum_{j=0}^7 a^{2j+1}/(2j+1)+a^{17}/(17(1-a^2))<0.48774$ is less than $5(2.236)(3.1415)/72<5\sqrt5\pi/72$.

All four bounds have a fixed strict margin in (2).

## 3. Stationary parallelograms with moderate half-edges

Let a parallelogram have center $c$ and half-edge vectors $u,v$, parametrized by $x=c+su+tv$ with $s,t$ independent uniform on $[-1,1]$. Testing (1) against $s,t$ gives $c\perp u,v$. Put $U=|u|^2,V'=|v|^2$ and $B=|u\cdot v|$, changing a sign so $u\cdot v=B$. Then
\[
 |c|^2+(U+V')/3=5,\quad
 q(x)=U(s^2-1/3)+V'(t^2-1/3)+2Bst.                          \tag{5}
\]
In particular on an edge parallel to $v$ the mean of $q$ is $2U/3$. The corner radius bound gives $B\le 5/2-(U+V')/3$, and $B\le(U+V')/2$ by Cauchy–Schwarz.

Suppose $U,V'\le5/2$. Use the larger polytope of triples
\[
 0\le U,V'\le5/2,\quad 0\le B\le\min((U+V')/2,\,5/2-(U+V')/3).
\]
Its upper planes meet along $U+V'=3$; the full vertex list up to swapping $U,V'$ is in the following table, including the origin. The variable $z=q/5$ from (5) lies in $[-1/3,1]$ at each listed triple. For the upper bound use the four corners in $s,t$, by separate convexity. For the lower bound the quadratic form is positive semidefinite except at the last two rows; there complete the square in $s$, bounding its minimum below by $V'-B^2/U$ since $|t|\le1$.

| $U$ | $V'$ | $B$ | $E z^2$ | $E z^3$ |
|---|---|---|---|---|
|0|0|0|0|0|
|5/2|0|0|1/45|2/945|
|5/2|5/2|0|2/45|4/945|
|5/2|5/2|5/6|23/405|8/567|
|5/2|1/2|3/2|71/1125|8/375|
|5/2|0|5/4|1/20|5/378|

The entries follow by expansion using $E s^{2k}=1/(2k+1)$ and vanishing odd moments; $Ez=0$ in every row. Thus $E C(z)<1.124<T$ at each vertex. By convexity of $E g(z)$ in the triple, (2) holds again with a fixed strict margin.

## 4. An overlong half-edge forces a complete ribbon

Suppose a parallelogram has $U>5/2$. On an edge parallel to $v$ its neighbor cannot be triangular, by (4) and (5): the opposite vertex would have $q=2U>5$. It is therefore a parallelogram, and its half-edge complementary to $v$ has exactly the same squared length $U$ by equality of the shared edge mean. Continue across the opposite edge and repeat.

Let $e=v/|v|$ and $P$ be the orthogonal projection of $K$ to $e^\perp$. An edge parallel to $v$ projects to a vertex of $P$, since the two incident facet normals in $e^\perp$ are independent. The incident parallelograms project onto the two incident sides of $P$ (the supporting face of the projection is the projection of the supporting face). Thus the propagation just proved runs around the entire polygon boundary, with no assumption about the rest of $K$. The fibers over projected vertices $a_i$ in cyclic order are
\[
                  a_i+[t_i-b,t_i+b]e,\qquad b=|v|.
\]
Indeed each complete edge fiber is the intersection of the two incident supporting planes with $K$; all fiber lengths agree by the parallelograms. These sides and edges are the ribbon. Every other facet has normal with nonzero $e$ component.

In a ribbon facet its center is perpendicular to $e$ and the complementary half-edge by (5). Hence
\[
                 t_{i+1}=-t_i,\qquad |a_{i+1}|=|a_i|.
\]
The common value of $U=|a_{i+1}-a_i|^2/4+t_i^2$ also gives equal side lengths for $P$. This cyclic polygon containing zero in its interior is regular, and its central symmetry gives an even number of sides.

## 5. A nontrivial ribbon deformation unless a prism

This is the part analogous to Kipp's cubical zone argument. We give details to avoid assuming that the rest of the polytope is zonotopal. Choose the vertical plane $H$ through zero and a diameter of $P$ passing through opposite vertices. Let $w$ be a unit normal to $H$. Reflection in $H$ preserves the whole ribbon: on the regular polygon it sends cyclic indices $i$ to $2j-i$ for some $j$, and so preserves $t_i$. For a horizontal coordinate $\xi$ along the diameter, the two rim points over $\xi$ have a common linearly interpolated fiber midpoint height $t(\xi)$, continuous and piecewise affine on the projected interval. At the two extreme $\xi$ values the points coincide. Central symmetry gives $t(-\xi)=-t(\xi)$.

On the projection to $H$, with coordinates $(\xi,z)$, define the odd continuous speed
\[
                   \beta(\xi,z)=\max(-1,\min(1,(z-t(\xi))/b)).
\]
It is affine on the projection of each ribbon face. Every other face is an upper or lower cap facet, where the speed is respectively $+1$ or $-1$. Indeed along a horizontal segment in $P$ parallel to $w$ the upper fiber graph is concave, with values $t(\xi)+b$ at both ends; the lower graph is convex, with values $t(\xi)-b$ there. Thus upper graph points all have height at least $t(\xi)+b$, and similarly for lower points. Also a ribbon side projects along one linearity interval of $t(\xi)$: the two endpoints of the diameter are vertices, and the two arcs of the regular polygon between them are monotone in $\xi$.

Move each point $X$ to $X+s\beta(\pi_H X)w$. For all sufficiently small $|s|$ both signs produce convex bodies. In detail, on each original facet this map is affine and injective and the facet plane varies continuously, with all nonincident vertices remaining strictly on its inner side. The convex hull of the moved vertices therefore retains each image facet. There are no other facets: the two retained facets at each old edge already share its image edge, and the facet adjacency graph of a convex polytope is connected. The map on the whole ambient space, extending the speed continuously off its domain, is a homeomorphism by translation along each $w$-line. The image of the boundary is precisely the boundary of that convex hull, hence the image body is that hull. It is centrally symmetric by oddness and preserves volume by slicing.

For a uniform point $X$ write $Y=\pi_H X$, $Z=w\cdot X$. The determinant of the covariance after movement equals
\[
       \det\operatorname{Cov}(Y)\ \min_{\ell\text{ linear}}
                         E|Z+s\beta(Y)-\ell(Y)|^2 .
\]
This is a quadratic in $s$ whose leading coefficient is strictly positive unless $\beta$ is linear on the projection (orthogonal projection in $L^2$, then use continuity and full support). A local maximum is therefore impossible unless $\beta$ is linear. In the linear case its coefficient of $z$ is $1/b$, as seen on any ribbon fibre. The upper and lower endpoints of every vertical fiber are on the planes $\beta=\pm1$ by the preceding graph description. Consequently $K$ is an affine prism over $P$.

For a regular $2m$-gon of circumradius one and adjacent angle $\alpha=\pi/m$, the area is $m\sin\alpha$ and the planar covariance is $(2+\cos\alpha)I/12$, by decomposing into triangles from the center. Hence its squared isotropic constant is at most $1/12$: one needs $m\sin\alpha\ge2+\cos\alpha$, which holds with equality only at $\alpha=\pi/2$. Indeed $\sin\alpha/(\alpha(2+\cos\alpha))$ is decreasing on $(0,\pi/2]$, as the sign numerator of the derivative, $\alpha(1+2\cos\alpha)-\sin\alpha(2+\cos\alpha)$, vanishes at zero and has derivative $-2\sin\alpha(\alpha-\sin\alpha)<0$. The prism product with an interval has $L_K^3=L_P^2/\sqrt{12}$. This deals with the exceptional ribbon case and finishes the proof.
