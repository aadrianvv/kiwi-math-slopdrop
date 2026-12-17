# Tensor volume: planar pairs, with monotonicity of the unnormalized deficit

Let $H,B$ be centrally symmetric planar convex bodies, centered at the origin. Put $V=|B|$,
$$
  T(H,B)=\{(X,Y)\in\mathbb R^2\times\mathbb R^2:
                (u\cdot X,u\cdot Y)\in H\quad\forall u\in B^\circ\},\qquad
  G_B(H)= |T(H,B)|-V^2(|H|/4)^2.
$$
This is the injective tensor product body: the equivalent constraints are $|u^\top [X\ Y]v|\le1$ for every $u\in B^\circ,v\in H^\circ$, so its volume is symmetric in $H,B$.

**Theorem.** For any centrally symmetric compact convex planar summand $K$ centered at zero,
$$
            G_B(H+K)\ \ge\ G_B(H)\ \ge\ 0 .
$$
Equality $G_B(H)=0$ holds precisely if at least one of $B,H$ is a parallelogram. By symmetry the monotonicity also holds in the other variable. Equivalently for two planar sections of unit cubes (of any ambient dimensions), the volume of the section of the unit cube by the tensor product of the planes is at least the product of the squared areas of the two sections. For the latter formulation use orthonormal coordinates on the planes: the restrictions of the coordinate forms multiplied by $2$ generate each polar by signed convex hull, so the unit-side tensor section is $2T$.

## 1. A fixed projection and a parallelogram identity

For segment addition in $H$ we may normalize the segment direction to vertical and the first-coordinate projection of $H$ to $[-1,1]$. Indeed a planar linear map $A$ on $H$ multiplies $G_B$ by $|\det A|^2$. Write $I=\{0\}\times[-1,1]$. For $X\in B$ write $F_H(X)$ for the possible second columns $Y$; there are no fibers outside $B$. Each fiber is nonempty: the segment joining a point at first coordinate 1 to its antipode supplies a linear selection $Y=cX$. For fixed $X\in\operatorname{int}B$ it has interior (the compact subsegment at $|s|\le\|X\|_B$ lies in the interior of $H$). Let $M(C,D)$ denote planar mixed area, so $|C+sD|=|C|+2sM(C,D)+s^2|D|$ for $s\ge0$. This is additive in either argument under Minkowski addition, translation-invariant and monotone, the last property also clear from the coefficient at infinity.

For every parallelogram $P$ with that same first-coordinate projection,
$$
            \int_B M(F_P(X),B)\,dX=V^2\,|P|/4.                 \tag{1}
$$
First suppose $B$ polygonal. The derivative at $s=0+$ of $|F_{P+sI}(X)|$ equals $2M(F_P(X),B)$, for every interior $X$. Indeed for the finite normals $u$ generating the polar, normalized by $h_B(u)=1$, the constraints are $u\cdot Y\le g_P(u\cdot X)+s$ where $g_P$ is the upper chord endpoint (opposites give the lower ones). All actual edges move by $s/\|u\|$, giving derivative the sum of edge lengths divided by $\|u\|$. Inactive inequalities away from vertices stay inactive for small $s$, and changes at vertices have area $O_X(s^2)$. The same edge displacements give the same derivative for $F_P(X)+sB$, proving the formula. Differentiation under the $X$ integral is justified uniformly: for fixed $X$ the polygon vertices lie on finitely many affine candidate paths in $s$, with slopes bounded by a constant depending only on the finite normals, by solving pairs of line equations. On $0\le s\le1$ all polygons lie in a fixed disk, and their areas are continuous piecewise quadratics with uniformly bounded slopes by the polygon area formula. Continuity here follows also by approximating boundary points using the fixed strict interior point.

On the other hand
$$
                 |T(P+sI,B)|=V^2(|P|/4+s)^2+O(s^2).            \tag{2}
$$
If $P$ has vertical sides, shear it to a rectangle; equality holds exactly by the product formula. Otherwise its two strips can be written $|y-c_i x|\le r_i$ for $i=1,2$ with $c_1\ne c_2$, $r_i>0$, $|c_1-c_2|=r_1+r_2$. Adding $sI$ enlarges both radii by $s$ while keeping the clipping $|x|\le1$. Without clipping the new body is a parallelogram of area $4(r_1+s)(r_2+s)/|c_1-c_2|=|P|+4s+O(s^2)$, with tensor volume $V^2$ times the squared quarter-area by a linear change. In the product coordinates $Z_i=Y-c_iX\in(r_i+s)B$, the clipping discards only points with $\|Z_1-Z_2\|_B>r_1+r_2$, forcing $\|Z_i\|_B>r_i-s$ for **both** indices. Two shells of width $2s$ have product volume $O(s^2)$; the constant Jacobian causes no issue. This proves (2). Its derivative gives (1).

## 2. Fiberwise decomposition, distinct from usual Minkowski addition

For the moment suppose $H$ is a polygon. Its upper ordinate $g(x)$ is concave piecewise affine and the lower ordinate is $-g(-x)$. Decompose $g$ as
$$
             g(x)=c x+w+\sum_j \lambda_j\,g_{a_j}(x),\qquad
 g_a(x)=\frac{1-a}{2}-(x-a)_+ .
$$
Here $a_j\in(-1,1)$ are the interior breakpoints and $\lambda_j>0$ the downward slope jumps. The segment at $x=1$ has halfwidth $w=(g(1)+g(-1))/2\ge0$; after removing all jumps only the displayed affine part remains. Each $g_a$ is the upper ordinate of a full parallelogram $P_a$ with lower ordinate $-g_a(-x)$: the strips are $|y|\le(1-a)/2$, $|y+x|\le(1+a)/2$. The constant part is the rectangle $R_w$ of height $2w$ (omit when zero). This is a sum of scalar intervals at the **same** $x$, not planar Minkowski addition. Hence
$$
 F_H(X)\ \supseteq\ cX+F_{R_w}(X)+\sum_j\lambda_j F_{P_{a_j}}(X),
 \quad |H|=|R_w|+\sum_j\lambda_j|P_{a_j}|,
$$
where the omitted zero-width rectangle contributes $\{0\}$ in the first formula. By (1), monotonicity and **linearity** of mixed area,
$$
                 \int_B M(F_H(X),B)\,dX\ \ge\ V^2 |H|/4.
$$
Now $F_{H+sI}(X)\supseteq F_H(X)+sB$, so integration of the planar mixed-area polynomial gives
$$
      |T(H+sI,B)|\ge |T(H,B)|+2sV^2 |H|/4+s^2V^2 .
$$
Since $|H+sI|=|H|+4s$, this proves $G_B(H+sI)\ge G_B(H)$.

## 3. Passage to arbitrary planar bodies and strictness

Every symmetric planar polygon is the Minkowski sum of its edge-generating segments (take one edge vector $e$ per opposite pair, using the segment $[-e/2,e/2]$; the two polygons have the same edges in the same cyclic order). Starting with a parallelogram gives nonnegativity; adding arbitrary segments gives monotonicity. Approximate $H,B,K$ by symmetric polygons and pass to the limit. The tensor volume is continuous at full-dimensional factors by multiplicative containment and homogeneity.

For strictness use the two-summand theorem of the [two-summand paper](slicing-tensor-hexagon.md), giving $G_B(H_0)>0$ for any genuine symmetric hexagon $H_0$ when $B$ is not a parallelogram. Any symmetric planar body has support function $h_H(u)=\int |u\cdot v|\,d\mu(v)$ for a finite nonnegative measure on the circle. Indeed this holds for the approximating polygons, with bounded total masses by integrating the support functions over the circle, then pass to a weak subsequence. If $H$ is not a parallelogram the support contains three distinct unoriented directions. Restrict $\mu$ to three disjoint small neighborhoods of such directions and scale each restriction down to a common positive mass $\eta$; let $H'$ correspond to their sum, so $H=H'+K$ with $K$ symmetric compact convex by the remaining nonnegative measure. As the neighborhoods shrink, $H'/\eta$ tends to the corresponding genuine hexagon generated by three unit segments. For sufficiently small neighborhoods $G_B(H'/\eta)>0$ by continuity, hence $G_B(H)\ge G_B(H')>0$. A parallelogram factor gives equality directly by normalization.

## 4. Scope and a sharp failure of one higher-dimensional shortcut

For $m$-dimensional $B$ the same first-variation identity for a parallelogram involves $V_m(F_P(X)[m-1],B)$, mixed volume of degree $m-1$ in the fiber. Its linearity used above is specific to $m=2$. In normalized coordinates elementary fibers are proportional up to translation to
$$
       D_a(X)=((B-X)/a)\cap((B+X)/(1-a)),\qquad 0<a<1,
$$
with end parameters translates of $B$. In particular $\int_B |D_a(X)|\,dX=|B|^2$ by the determinant-one map $(X,Y)\mapsto(X+aY,X-(1-a)Y)$. A tempting polarization would assert $\int_B V_m(D_{a_1},\dots,D_{a_m})\,dX\ge|B|^2$ for arbitrary parameters including endpoints. This is false already for $B$ the three-dimensional Euclidean unit ball and parameters $1/2,0,0$. With $X=r\theta$ and $z=|u\cdot\theta|$, the lens $D_{1/2}$ has support
$$
 h(u)=2\begin{cases}
  1-rz,& z\ge r,\\
  \sqrt{(1-r^2)(1-z^2)},&z<r.
 \end{cases}
$$
Averaging in the uniform unit normal $u$ gives $V_3(D_{1/2},B,B)/|B|$ (the ball first variation), and $z$ is uniform on $[0,1]$. Thus the normalized integral is
$$
  3\int_0^1 r^2\left(\sqrt{1-r^2}\arcsin r+2(1-r)\right)dr
            =\frac12+\frac{3\pi^2}{64}<1.
$$
The actual inequality for $T$ in higher dimensions is not refuted by this: the inclusions of fibers need not be equalities.

