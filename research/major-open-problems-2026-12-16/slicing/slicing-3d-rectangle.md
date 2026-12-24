# High-edge reduction and the rectangle case in dimension three

Normalize a centrally symmetric polytope $K\subset\mathbb R^3$ by $K=-K$ and $\operatorname{Cov}K=I$. Assume the affine stationarity conditions $E_F q=E_F xq=0$ on every facet, where $q=|x|^2-5$. Assume each facet is either a triangle or a centrally symmetric polygon. An edge is high if $E_e q>5/3$.

**Reduction.** If a high edge exists, some projection $P$ of $K$ along it is a centrally symmetric cyclic $2m$-gon of radius $R$ with every projected vertex fiber of the form
\[
                    a_i+[t_i-b,t_i+b]e,\qquad
                    b>0,\quad t_i=(-1)^i t,
\]
where $e$ is the unit edge direction. All the projected sides lift to centrally symmetric polygon facets. If $t=0$, then $P$ is a rectangle and $L_K\le1/\sqrt{12}$, with equality only for a parallelepiped. This part needs no assumption on the upper and lower caps except the stationarity and isotropy used below. If $t\ne0$, then $m$ is odd and $m\ge3$. The latter case is **not** resolved by this lemma.

## 1. Geometry of the high ribbon

By the triangle identity in the 3D ribbon proof, an edge of a stationary triangle has mean $q$ equal to one third the opposite vertex value, hence at most $5/3$. Thus both facets at a high edge are centrally symmetric polygons. As in the centered-facet proof, (affine) stationarity puts each such center at the perpendicular foot of the facet plane, so opposite edges have the same mean $q$, as well as equal length. Propagate through opposite edges. Every edge thus found in direction $e$ intersects the two supporting planes of its incident facets with $K$, so comprises a complete fiber over a vertex of $P$. Each incident face projects onto an entire adjacent side, with opposite edges projecting to the two endpoints by convexity and central symmetry in the facet. Consequently the propagation goes all the way around the projection.

For each neighboring pair of projected vertices, the symmetry center of their lift has horizontal coordinate $(a_i+a_{i+1})/2$ and vertical coordinate $(t_i+t_{i+1})/2$. Perpendicularity to the plane directions $e$ and $a_{i+1}-a_i$ yields $t_i+t_{i+1}=0$ and $|a_i|=|a_{i+1}|$. Central symmetry of $K$ gives $t_{i+m}=-t_i$, proving the parity claim.

We use two elementary width facts. On $[-l,l]$, any even concave nonnegative density has second moment at least $l^2/6$: on $[0,l)$ its ratio to $l-x$ is nondecreasing by concavity, and the second moment of that triangular density is $l^2/6$. Also any even unimodal density has second moment at most $l^2/3$ by comparison with the uniform density. The latter applies to the projection of $K$ onto any unit line by symmetry and Brunn concavity, so all its support distances are at least $\sqrt3$.

## 2. Zero midpoint heights force a rectangular projection

Let $t=0$. For a side of $P$ let $s$ be its half-length, $h^2=R^2-s^2$ the squared distance to its supporting line. Parametrize its lifted facet by the centered horizontal coordinate $x\in[-s,s]$ along the side and the vertical coordinate $z$. By convexity all vertical sections have half-length at least $b$ (use the end sections), and the horizontal marginal density is even concave. Hence $E_F x^2\ge s^2/6$ and $E_F z^2\ge b^2/3$. Stationarity and the high-edge inequality imply
\[
 5=R^2-s^2+E_F(x^2+z^2)\ge R^2-5s^2/6+b^2/3,\qquad
 R^2+b^2/3>20/3 .
\]
Thus $s^2>2$. This gives $s^2>R^2/4$ if $R^2\le8$ and the same follows from $s^2\ge R^2-5$ if $R^2>8$. Each central angle between consecutive projected vertices is therefore greater than $\pi/3$, because the chord length exceeds $R$. There are fewer than six vertices, so $P$ is a centrally symmetric cyclic quadrilateral, hence a rectangle.

## 3. Cauchy estimate on the cap

Take coordinates $P=[-a,a]\times[-c,c]$. The upper graph $u(X)$, $X\in P$, is concave, with all four vertex values $b$, so $u\ge b>0$. The lower graph is $-u(-X)$. Use uniform expectation over $P$ and put
\[
 B=Eu,\quad D_1=a^2/3-1,\quad D_2=c^2/3-1,\quad d=D_1+D_2 .
\]
The nonvertical upper facets project to a partition modulo null sets, with constant Jacobian on each. Their mean stationarity implies $E(|X|^2+u^2)=5$. Integrating $1,z^2$ on the vertical fibers and using isotropy gives
\[
 |K|=8acB,\qquad Eu^3=3B,\qquad Eu^2=3-d.
\]
By Cauchy–Schwarz on $u^{1/2},u^{3/2}$, $B^2\ge(3-d)^2/3$.

The line width bounds imply $D_1,D_2\ge0$. Each vertical facet has horizontal second moment at least one sixth its squared half-length by the preceding even-concave estimate. Thus $a^2/6+c^2\le5$ and $c^2/6+a^2\le5$. Equivalently
\[
                    D_1+6D_2\le3,\qquad 6D_1+D_2\le3 .
\]
Therefore
\[
 \left(\frac{|K|}{24\sqrt3}\right)^2
       \ge (1+D_1)(1+D_2)(1-d/3)^2\ge1.
\]
The right side is positive and log-concave on the feasible polygon. At its vertices $(0,0),(1/2,0),(0,1/2),(3/7,3/7)$ the values are respectively $1,25/24,25/24,2500/2401$. Hence equality requires $D_1=D_2=0$ and equality in Cauchy–Schwarz. Since $u\ge b>0$, it is constant by the equality case and continuity of this polyhedral upper graph. This gives a box in the normalized coordinates.
