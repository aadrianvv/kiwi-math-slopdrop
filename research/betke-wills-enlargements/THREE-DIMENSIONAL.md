# Universal lattice-point enlargements in three dimensions: every ellipsoid and every width-one body

Research manuscript, 14 December 2026. A complete argument is given for the stated classes; it has not been independently refereed. See [source and scope notes](THREE-DIMENSIONAL-PRIOR-ART.md).

**Problem.** For which convex bodies $L$ does
$$
 G(K):=\#(K\cap\mathbb Z^3)\ \le\ |K+L| \qquad
 \text{for every nonempty compact convex } K\subset\mathbb R^3 \tag{1}
$$
hold? Here $|\cdot|$ denotes three-dimensional volume and $+$ is Minkowski addition. Call such $L$ admissible. The general problem is attributed to Betke and Wills, *Stetige und diskrete Funktionale konvexer Körper* (1979), in [Henze, p. 3, preceding Lemma 2.1, and reference 1](https://arxiv.org/pdf/1203.4075#page=3). That lemma gives a sufficient family from lattice tiles. Requiring $K$ to have interior is equivalent by outer approximation. Our result concerns the shape of the **enlarging** body: the tested $K$ is arbitrary and need not be an ellipsoid or centrally symmetric.

Write $h_D(u)=\max_{x\in D}u\cdot x$ and, for nonzero $v$, put
$$
 A_D(v)=\|v\|_2\,\operatorname{area}(D|v^\perp)
       = |D+[0,v]|-|D|.
$$
The identity follows by integrating along parallel lines; thus this quantity transforms naturally under volume-preserving changes of coordinates.

**Theorem 1.** A three-dimensional ellipsoid $L$, translated to have center zero, is admissible if and only if
$$
 \boxed{\quad |L|\ge1,\qquad
 h_L(u)\ge\tfrac12,\qquad A_L(v)\ge1
 \quad (0\ne u,v\in\mathbb Z^3).\quad} \tag{2}
$$
For $L=T B_3$, $B_3$ the Euclidean unit ball, the three tests are
$$
 \tfrac{4\pi}3|\det T|\ge1,\qquad
 \min_{0\ne u\in\mathbb Z^3}\|T^tu\|_2\ge\tfrac12,\qquad
 \pi|\det T|\min_{0\ne v\in\mathbb Z^3}\|T^{-1}v\|_2\ge1 .
$$
In particular these are finite tests for any given ellipsoid, by bounding the integer vector norms using the smallest singular values. For an admissible ellipsoid equality in (1) occurs precisely when $|L|=1$ and $K$ is either a single lattice point or a segment with distinct lattice endpoints in a primitive direction $v$ with $A_L(v)=1$.

**Theorem 2.** For an arbitrary convex body of width one in a primitive lattice direction, take unimodular coordinates and a translation of $L$ so that its last coordinate ranges over $[0,1]$. Write $L_s$ for its horizontal sections in $\mathbb R^2$ and define their Minkowski integral $D$ by
$$
 h_D(w)=\int_0^1 h_{L_s}(w)\,ds .
$$
Then $L$ is admissible if and only if $|L|\ge1$ and some translate of $D$ has support at least $1/2$ on every nonzero integral planar vector.

For general three-dimensional bodies the tests (2), even allowing translation in the support test, are **not** sufficient. In §5 a skew triangular prism passes them strictly, and so do the relevant tests for its proper rational projections, but (1) fails. The theorems do not claim a classification of all enlargements.

## 1. Elementary reductions and a planar test

Translation of $L$ leaves (1) unchanged. It suffices to test nonempty lattice polytopes $P$ of all dimensions, by replacing $K$ with the convex hull of its lattice points whenever there are any. Testing a point gives $|L|\ge1$. Testing $[0,Nv]$ with primitive $v$ and $N\to\infty$ gives $A_L(v)\ge1$. For a primitive normal $u$, choose unimodular coordinates with last coordinate $u\cdot x$ and test squares $[0,N]^2\times\{0\}$. The volume on the right is $N^2(h_L(u)+h_L(-u))+O_L(N)$ in these coordinates by horizontal integration, while the left side is $(N+1)^2$. Thus lattice widths are at least one, giving the support test for centered ellipsoids. All primitive tests imply their versions on nonzero multiples. The formulas for $TB_3$ follow by change of variables, including in the segment identity for $A_L$.

For a compact planar convex set $B$ write $\sigma_B$ for its planar perimeter measure on the unit circle and $M(B,D)$ for mixed area, normalized by
$$
 \int h_D\,d\sigma_B=2M(B,D),\qquad
 |B+D|_2=|B|_2+2M(B,D)+|D|_2 .
$$
Here and below $|\cdot|_2$ is area. A segment has two opposite normal atoms each of mass its length; a point has zero measure. We use the usual symmetry, monotonicity, Minkowski linearity and continuity of mixed volumes and the corresponding area-measure formulas, as in [Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Ch. 5](https://www.cambridge.org/core/books/convex-bodies-the-brunnminkowski-theory/400F6173EE613859F144E9598DDD8BDF).

**Planar lemma.** If some translate of $D$ satisfies $h_D(w)\ge1/2$ for all nonzero integral $w$, then for every $B$ and every translate $\Lambda$ of $\mathbb Z^2$,
$$
 \#(B\cap\Lambda)\le |B|_2+\int h_D\,d\sigma_B+1. \tag{3}
$$
Conversely, if for all lattice polygons $B$ this bound holds with any fixed constant in place of $1$, the indicated translate exists.

Indeed we may translate the lattice to the standard one. For a lattice polygon $B$, Pick's theorem gives the count as the area plus one plus half the sum of the lattice edge lengths. An edge with primitive outer normal $w$ and Euclidean length $\ell$ contributes $\ell h_D(w)/\|w\|_2$ to the integral, at least half its lattice length. The segment and point cases follow directly. For arbitrary $B$ use its lattice hull and monotonicity; the integral is translation invariant in either argument.

For the converse the constraints on the translating point $z$ are $w\cdot z\le h_D(w)-1/2$ for primitive $w$. The signed basis constraints already bound $z$. Hence infeasibility gives a finite infeasible subsystem, and Farkas' lemma gives nonnegative weights $a_w$ with $\sum a_w w=0$ but $\sum a_w(h_D(w)-1/2)<0$. Add arbitrarily small equal weights in the signed basis directions so the positive support spans and still has strict negativity. The weights on this support can be chosen rational, by density of rational points in the kernel of the integral balance equations. Clear denominators. Take as successive edge vectors the $90^\circ$ counterclockwise rotations of $a_w w$ in cyclic order of $w$. They form a closed convex lattice polygon with these primitive outer normals and lattice edge lengths $a_w$: balance and spanning exclude a closed semicircle, and for each edge the subsequent vectors have first nonpositive then nonnegative projections on its outer normal, with total projection zero. Large integer dilates violate the asserted bound by Pick's formula. This proves the lemma.

## 2. Choosing the axis for an ellipsoid

Choose a primitive $u$ minimizing $h_L$ over nonzero integer vectors. Use unimodular coordinates with last coordinate $u\cdot x$, and put $h=h_L(u)\ge1/2$. By a further real horizontal shear $(x,s)\mapsto(x-bs,s)$ we can make the horizontal sections
$$
 L_s=\sqrt{1-s^2/h^2}\, C,\qquad -h\le s\le h, \tag{4}
$$
with $C$ a centered ellipse: complete the square in the horizontal variables of the positive quadratic form defining $L$. This shear preserves volume. The transformed lattice in each integer layer is a translate of $\mathbb Z^2$, with no lattice points at nonintegral heights. Its horizontal vectors still include $(v,0)$ for every $v\in\mathbb Z^2$. Its dual consists of $(w,k+b\cdot w)$ for $w\in\mathbb Z^2$, $k\in\mathbb Z$.

For $0\ne w\in\mathbb Z^2$ put $c=h_C(w)$. Choose $k$ so that $|k+b\cdot w|\le1/2$. By minimality of the axis and (4),
$$
 h^2\le c^2+h^2(k+b\cdot w)^2,\qquad c\ge\tfrac{\sqrt3}2h.
$$
The segment test for the horizontal quarter-turn of $w$ is $\pi h c\ge1$: integrate the projection widths $2c\sqrt{1-s^2/h^2}$ over the heights. Consequently
$$
 c\ge\max\left\{\tfrac{\sqrt3}2h,\ \frac1{\pi h}\right\}. \tag{5}
$$

Two planar bodies needed below are
$$
 D:=\sqrt{1-1/(36h^2)}\,C=L_{1/6}=L_{-1/6},
 \qquad E:=\int_{-h}^h L_s\,ds=\tfrac{\pi h}2 C .
$$
Both satisfy the support test of (3). For $E$ this follows immediately from (5). For $D$, the squared lower bound obtained by multiplying the maximum in (5) by $\sqrt{1-1/(36h^2)}$ is minimized at $h^2=2/(\pi\sqrt3)$: the first branch increases and the second decreases on $h\ge1/2$. Its minimum is
$$
 \tfrac34\left(\frac2{\pi\sqrt3}-\frac1{36}\right)>\tfrac14 ,
$$
using $\pi\sqrt3<72/13$.

We will also need
$$
 |C|_2>1. \tag{6}
$$
The volume hypothesis gives $|C|_2=3|L|/(4h)>1$ for $h<3/4$. Otherwise write $C=Q B_2$ and use the lattice $Q^t\mathbb Z^2$ of shortest length $d\ge\sqrt3 h/2$. Its determinant is at least $\sqrt3 d^2/2$: extend a shortest vector to a lattice basis, and subtract multiples of it from the second vector to reduce the parallel component to length at most $d/2$. The perpendicular component must then have length at least $\sqrt3d/2$. Thus $|C|_2=\pi|\det Q|\ge(3\pi\sqrt3/8)h^2>1$ also in this case.

## 3. An exact slab comparison

Let $P$ be a lattice polytope in the transformed lattice. Translate by a lattice vector so its height range is $[0,N]$ for an integer $N\ge0$. Let $B_j$ be the horizontal section at height $j$, with planar support $b_j$, area $a_j$ and perimeter measure $\sigma_j$. The section need not have lattice vertices in its layer.

For $N\ge1$ the slab between heights $j$ and $j+1$ is the convex hull of $B_j$ and $B_{j+1}$ at those heights: a vertex in the open slab would be a vertex of $P$ at nonintegral height. Thus its horizontal sections are the Minkowski interpolates $(1-t)B_j+tB_{j+1}$. Set $\Delta_j=b_{j+1}-b_j$. The volume of this slab is
$$
 \frac{a_j+a_{j+1}+M(B_j,B_{j+1})}{3}
 =\frac{a_j+a_{j+1}}2+
   \frac1{12}\int\Delta_j\,d(\sigma_j-\sigma_{j+1}). \tag{7}
$$
The first equality is quadratic integration; the second uses mixed-area symmetry.

Use $V$ for three-dimensional mixed volume normalized by $V(P,P,P)=|P|$. In $3V(P,P,L)$ the two horizontal faces contribute $h(a_0+a_N)$. The contribution from the lateral surface of the slab is
$$
 \frac12\int h_L(w,-\Delta_j(w))\,d(\sigma_j+\sigma_{j+1})(w). \tag{8}
$$
Indeed for each unit horizontal edge normal $w$ of an interpolated section the supporting equation is $w\cdot x=b_j(w)+t\Delta_j(w)$. The unnormalized normal is $(w,-\Delta_j(w))$ and its norm multiplies the section edge length in the lateral area element per unit height. Homogeneity cancels the normalization of the support evaluation. Integrate the interpolated perimeter measure $(1-t)\sigma_j+t\sigma_{j+1}$ over $0<t<1$. This proof applies first to full-dimensional sections; lower-dimensional ones and lower-dimensional $P$ follow by adding a vanishing horizontal square to $P$, which preserves the interpolation formula in each slab. All terms converge by uniform support convergence and weak continuity of area measures.

Adding (7) and (8) pairs the integrals against $\sigma_j,\sigma_{j+1}$ with half the functions
$$
 h_L(w,-\Delta_j)+\Delta_j/6,\qquad
 h_L(w,-\Delta_j)-\Delta_j/6,
$$
respectively. Both are at least $h_D(w)$, by evaluating the support function just on the sections at heights $1/6$ and $-1/6$ respectively. This is the source of the offset in §2. Summing and using $h\ge1/2$ gives
$$
 |P|+3V(P,P,L)
 \ \ge\ \sum_{j=0}^N a_j+
 \sum_{j=1}^{N-1}\int h_D\,d\sigma_j+
 \frac12\int h_D\,d(\sigma_0+\sigma_N). \tag{9}
$$

The remaining mixed term satisfies
$$
 3V(P,L,L)\ \ge\ N|C|_2+
 \frac12\int h_E\,d(\sigma_0+\sigma_N). \tag{10}
$$
To see this, integrate $h_P(w,t)$ against the surface area measure of $L$. On the lower hemisphere bound it below by $b_0(w)$; on the upper use $b_N(w)+Nt$. The equator has measure zero. The integral of $t$ over the upper hemisphere is the area of the horizontal projection $C$ by the projection formula. By reflection symmetry of (4), each hemispherical integral of $b_i(w)$ is half the total. For the full integral, use
$$
 \int b_i(w)\,dS_L(w,t)
 =3V(B_i\times\{0\},L,L)
 =\int_{-h}^h 2M(B_i,L_s)\,ds
 =\int h_E\,d\sigma_i ,
$$
where the middle equality is the coefficient of the added horizontal set in the volume obtained by slicing $L+\lambda(B_i\times\{0\})$.

The body $(D+E)/2$ passes the planar support test as well. Thus for $N\ge1$, summing (3) with $D$ on interior layers and $(D+E)/2$ at the two ends, then using (9) and (10), yields
$$
 |P+L|-G(P)\ \ge\ |L|-1+N(|C|_2-1)>0. \tag{11}
$$
Here $G$ in transformed coordinates counts points of the transformed lattice. This strict inequality is valid even when the endpoints or intermediate sections contain few lattice points.

For $N=0$ the polytope is horizontal, and integration of $|B_0+L_s|_2$ gives
$$
 |P+L|=|L|+2h\,a_0+\int h_E\,d\sigma_0 .
$$
Apply (3) with $E$ and $2h\ge1$. This proves sufficiency in (2).

To check equality, a horizontal lattice polygon with positive area could attain equality only if $h=1/2$ and $h_E(w)=1/2$ on all its primitive edge normals. Writing $C=Q B_2$, for two independent such normals $w_1,w_2$ this would give $|Q^tw_i|=1/(\pi h)$ and hence $|C|_2=\pi|\det Q|\le1/(\pi h^2)$, since $|\det(w_1,w_2)|\ge1$. But $|C|_2\ge3/(4h)$ contradicts this at $h=1/2$. Point and segment equality follow directly from their counts and volumes. Finally a proper inclusion of nonempty compact convex sets $P\subsetneq K$ gives $P+L\subsetneq K+L$ by support functions and strict volume inequality because both sums have interior. This proves the equality assertion for all $K$.

## 4. Width one without symmetry

Assume the hypotheses of Theorem 2. The integral defining $D$ is a support function by sublinearity and homogeneity. For every compact planar convex $B$,
$$
 |(B\times\{0\})+L|
 =|B|_2+\int h_D\,d\sigma_B+|L| . \tag{12}
$$
This is just integration of the planar mixed-area formula. Applying (1) to horizontal lattice polygons and using the converse in the planar lemma gives the support condition. The point test gives $|L|\ge1$.

Conversely in any compact convex $K$, let $B_j$ be its horizontal section at each integer height with nonempty section. The sets $(B_j\times\{j\})+L$ lie in $K+L$ and are disjoint in their interiors by the unit width. By (12) and (3) their volumes pay for all lattice points in the corresponding layers. Summing proves (1).

## 5. A three-dimensional obstruction to the projection criterion

Let $T=\operatorname{conv}(0,e_1,e_2)$ in the plane and put
$$
 L=(aT\times\{0\})+[0,(1/3,1/3,1)],\qquad a=10/7 .
$$
Then $|L|=a^2/2=50/49>1$. Translate by minus the centroid. In direction $(w,k)\in\mathbb Z^2\times\mathbb Z$ the support is
$$
 \frac a3\big(3\max(0,w_1,w_2)-w_1-w_2\big)
 +\frac12\big|k+(w_1+w_2)/3\big|.
$$
For $w\ne0$ the parenthesis is a positive integer, and equality to one requires $w=(-1,0),(0,-1)$ or $(1,1)$. In each such case the second term is at least $1/6$. For $w=0$, $k\ne0$ the second term is at least $1/2$. Hence the translated support passes (2).

Every nonzero integral $v=(z,k)$ has $A_L(v)\ge1$. For $k\ne0$ the extrusion of the horizontal base alone has coefficient $|k||aT|_2>1$, and mixed-volume monotonicity gives the claim. For $k=0$ use the horizontal width of $aT$ in the quarter-turn direction of $z$, at least $a$. This proves not just the volume tests for projections: every proper positive-dimensional rational quotient is admissible for the quotient lattice, with measure normalized by its fundamental cell. Indeed a planar quotient along a primitive $v$ has normalized area $A_L(v)$, by changing unimodular coordinates to make $v$ the last basis vector. Its integral support constraints lift to integral support constraints of $L$, so (3) proves admissibility. The line quotient tests are the lattice widths.

Nevertheless with $K=T\times\{0\}$ one has $G(K)=3$ but
$$
 |K+L|=(1+a)^2/2=289/98<3 .
$$
Even all strict versions of the volume, support and projection tests fail to suffice: replace $L$ by $\lambda L$ with $\lambda=201/200$, for which $\lambda(1+\lambda a)^2/2<3$ still holds. If a test body with interior is desired, thicken this $K$ by a sufficiently small Euclidean ball. Thus the projection criterion fails already in ambient dimension three. It cannot fail in the plane once the full volume and translated support tests hold, by (3).
