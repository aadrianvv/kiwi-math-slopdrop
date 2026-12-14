# A full-rank obstruction to universal lattice-point enlargement, already in dimension three

Research manuscript, 14 December 2026. Companion to [the three-dimensional classifications](THREE-DIMENSIONAL.md); not independently refereed.

The Betke–Wills problem asks which convex bodies $L$ satisfy
$$
 G(K):=\#(K\cap\mathbb Z^3)\le |K+L|\quad\text{for all compact convex } K\subset\mathbb R^3. \tag{1}
$$
See [Henze, p. 3, before Lemma 2.1 and reference 1](https://arxiv.org/pdf/1203.4075#page=3) for attribution to the 1979 paper of Betke and Wills. Here $|\cdot|$ denotes volume; $+$ denotes Minkowski addition.

**Proposition.** There is an explicit rational three-dimensional polytope $H$ satisfying simultaneously:

* $|H|>1$ and $h_H(u)>1/2$ for every nonzero $u\in\mathbb Z^3$, where $h$ denotes the support function.
* Every proper positive-dimensional rational quotient of $H$ satisfies (1) in its own dimension, for the quotient lattice and Lebesgue measure normalized by that lattice.
* The inequality in (1) is strict for every nonempty compact convex $K$ of dimension at most two.

Nevertheless (1) fails for a full-dimensional lattice simplex $K$. Thus neither checking all proper projections nor testing **all** lower-dimensional convex sets detects every obstruction, even with strict support and volume bounds. The support condition controls the second Ehrhart coefficient on every fixed lattice polytope, so the example is not an asymptotic violation on all large dilates of the witnessing simplex.

## 1. A useful criterion for the lower-dimensional tests

For a body $L$ and a nonzero vector $v$, put
$$
 A_L(v)=|L+[0,v]|-|L|=\|v\|_2\,\operatorname{area}(L|v^\perp)
$$
by integration along parallel lines. We claim that it suffices for the three bulleted conclusions that
$$
 |L|>1,\qquad h_L(u)>1/2,\qquad A_L(v)\ge3/2
 \quad(0\ne u,v\in\mathbb Z^3). \tag{2}
$$

We recall a planar observation. Write $\sigma_B$ for the perimeter measure of a planar body $B$, and $|\cdot|_2$ for planar area. If a planar body $D$ has a translate with support at least $1/2$ on nonzero integer vectors, then
$$
 G(B)\le |B|_2+\int h_D\,d\sigma_B+1. \tag{3}
$$
For lattice polygons this follows from Pick's theorem: an edge of length $\ell$ and primitive normal $w$ costs $\ell/(2\|w\|_2)$ in the boundary term, at most $\ell h_D(w)/\|w\|_2$. The integral is twice the mixed area, hence translation invariant in each argument, monotone and continuous. For a lattice segment the integral is the length times the transverse width and covers its lattice length; for a point it is zero. The general case follows by passing to the convex hull of the lattice points if nonempty. We use standard mixed-area normalization, $|B+D|_2=|B|_2+\int h_D\,d\sigma_B+|D|_2$.

For a planar rational quotient along a primitive lattice vector $v$, use unimodular coordinates with last basis vector $v$. Projection onto the first two coordinates gives the quotient in lattice coordinates. Its area is $A_L(v)$ by the segment identity, and all its integral support tests lift to integral tests for $L$. Thus (3) gives admissibility of this quotient. For a rational line quotient, the length is the width in a primitive direction and exceeds one.

Now take any lower-dimensional test set with at least one lattice point. Its lattice hull is in some affine rational plane containing a lattice point: extend the direction space of the lattice hull to a rational two-space if needed. Translate by a lattice vector and use a unimodular change of coordinates so this plane is horizontal. Conditions (2) are invariant under that change, since dual vectors transform by inverse transpose and $A_L$ can be computed by a volume difference. For the lattice hull $B\times\{0\}$ write $L_t$ for the horizontal sections of the transformed $L$ and $W$ for its vertical width. The Minkowski integral $D$ defined by $h_D(w)=\int h_{L_t}(w)\,dt$, over the height interval of $L$, gives
$$
 |B\times\{0\}+L|=W |B|_2+\int h_D\,d\sigma_B+|L|.
$$
Indeed, integrate the planar mixed-area formula; the integral of support functions is a support function by sublinearity and homogeneity. For each integral $w=(w_1,w_2)\ne0$,
$$
 h_D(w)+h_D(-w)=A_L((-w_2,w_1,0))\ge3/2
$$
by integrating the projected widths. Any planar $D$ has a translate with support at least one third of its width in every direction. For the constraints $w\cdot z\le h_D(w)-(h_D(w)+h_D(-w))/3$ in the translating point $z$, any three are feasible: average three points in $D$ minimizing the respective functionals. Apply planar Helly and compactness, using also the signed coordinate directions to bound the feasible sets. Thus (3) applies. Since $W>1$ and $|L|>1$, the asserted strict count bound follows even on the lattice hull. If $K$ contains no lattice point the inequality is strict simply because $K$ is nonempty. This proves the criterion.

For clarity, a plane quotient and a planar test are different: the former uses the projection of $L$ whereas the latter uses an integral of its sections.

## 2. The construction

Use barycentric coordinates $x_1,x_2,x_3,x_4$ with $x_4=2-x_1-x_2-x_3$. The lattice and volume are always ordinary ones in the **first three** coordinates. Put
$$
 d=191/250,\qquad
 L=\{x:\ x_i\ge0,\ x_i+x_j\le1+d\ (i<j)\},
 \qquad
 H=\lambda\big(L-(1/2,1/2,1/2)\big),\quad
 \lambda=1+10^{-7}.
$$
Every $y=(y_1,y_2,y_3)$ with $\sum |y_i|\le1/2$ satisfies $y+(1/2,1/2,1/2)\in L$: the centered fourth coordinate is $-y_1-y_2-y_3$, and centered pair sums involving it negate complementary pair sums. Consequently $h_H(u)\ge\lambda\|u\|_\infty/2$.

We compute $A_L(v)$ using normalized facet areas (ordinary areas divided by the norm of the primitive normal). Permuting the four coordinates acts by unimodular affine maps, so the two types have common normalized areas $a$ at $x_i=0$ and $b$ at $x_i+x_j=1+d$.
On $x_1=0$ the other three entries have sum two and each is at least $1-d$ by the complementary pair constraints. This condition suffices, and gives
$$
 a=(3d-1)^2/2=104329/125000 .
$$
On $x_1+x_2=1+d$ the entries $x_3,x_4$ sum to $1-d$. At $x_3=t$ the permissible interval for $x_1$ is
$$
 [m,1+d-m],\qquad m=\max(t,1-d-t).
$$
The coordinates $(x_1,x_3)$ on this plane give normalized area, so
$$
 b=\int_0^{1-d}(1+d-2\max(t,1-d-t))\,dt
   =2d^2-a=8319/25000.
$$
For a direction $v$ write $v_4=-v_1-v_2-v_3$. Projecting the facets onto $v^\perp$, whose interior is covered twice up to null sets by front and back faces, gives
$$
 A_L(v)=\frac a2\sum_i |v_i|+\frac b2\sum_{i<j}|v_i+v_j|.
$$
For integral nonzero $v$ the first sum is even and positive. If it is at least four then $A_L(v)\ge2a>3/2$. Otherwise $v$ in four coordinates is a permutation of $(1,-1,0,0)$, giving
$$
 A_L(v)=a+2b=187519/125000>3/2.
$$
In particular $A_H(v)=\lambda^2 A_L(v)>3/2$.

## 3. Volume and a failing simplex

Let $S=\operatorname{conv}(0,e_1,e_2,e_3)$ in the first three coordinates. The sum $L+kS$ for $k\ge0$ is contained in the polytope with nonnegative entries of sum $2+k$ and pair sums at most $1+d+k$. This follows by assigning the complementary fourth coordinate separately in each summand, using sum $2$ for $L$ and $k$ for $kS$. At $k=0$ the containment is equality.

Write $y_i=x_i-(2+k)/4$ so $\sum y_i=0$, and put $q=(y_1+y_2,y_1+y_3,y_1+y_4)$. The absolute determinant of the map from the first three $y$-coordinates to $q$ is two. The six pair inequalities become the cube $[-(d+k/2),d+k/2]^3$ in $q$. The four nonnegativity inequalities say that the four signed sums of $q$ with an even number of minus signs are at least $-1-k/2$, since those sums equal $2y_i$. They remove four corner tetrahedra of leg length
$$
 3(d+k/2)-(1+k/2)=3d-1+k.
$$
This is positive and less than the cube edge $2d+k$ because $d<1$. The four corners are pairwise two edge steps apart, so the removed tetrahedra are disjoint: their $\ell_1$ radii are less than one edge length. After division by the determinant we have
$$
 |L+kS|\le 4(d+k/2)^3-\frac13(3d-1+k)^3
 =\frac{k^3}6+k^2+\frac{114557}{62500}k+\frac{9983237}{9375000}.
$$
Thus $|L|=9983237/9375000>1$, proving the last requirement of (2) for $H$.

Take $K=256 S$. For any integer $k\ge0$, $G(kS)=(k+1)(k+2)(k+3)/6$ by counting nonnegative integral four-tuples of sum $k$. Applying the volume bound at $k/\lambda$ and scaling gives, at $k=256$,
$$
 \begin{aligned}
 |H+kS|-G(kS)
 &\le(\lambda-1)k^2+
 \left(\frac{114557}{62500}\lambda^2-\frac{11}{6}\right)k+
 \frac{9983237}{9375000}\lambda^3-1\\
 &< -1/30.
 \end{aligned}
$$
The last comparison is rational arithmetic; at $\lambda=1$ the expression is $-134321/3125000$, and increasing $\lambda$ to $1+10^{-7}$ adds less than $7/1000$. This proves the claimed obstruction.
