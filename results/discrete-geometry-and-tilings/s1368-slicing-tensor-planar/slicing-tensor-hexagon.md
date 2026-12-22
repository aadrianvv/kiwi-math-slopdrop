# A sharp two-summand inequality for symmetric convex bodies

**Theorem.** Let $B=-B$ be an arbitrary symmetric convex body in dimension $m\ge1$. Let $X,Y$ be independent uniform points of $B$ and $U,V$ independent uniform numbers on $[-1,1]$. Then for all real $p,q$,
$$
            \Pr(pX+qY\in B)\ \ge\ \Pr(|pU+qV|\le1)^m .             \tag{1}
$$
When $\big||p|-|q|\big|<1<|p|+|q|$, equality holds precisely for parallelotopes. Otherwise equality holds for all bodies. Equivalently, writing $a=|p|$, $b=|q|$, the base on the right is
$$
 \begin{cases}
 1,&a+b\le1,\\
 1/\max(a,b),&|a-b|\ge1,\\
 1-(a+b-1)^2/(4ab),&|a-b|<1<a+b.
 \end{cases}
$$
In particular for $0\le s\le1$,
$$
       \Pr\bigl((X+Y)/2\in sB\bigr)\ \ge\ (2s-s^2)^m ,
$$
strict for $0<s<1$ unless $B$ is a parallelotope. At $s=1/2$ this gives $(3/4)^m$. This packet does **not** assert the analogue for arbitrarily many independent summands, which would imply sharp slicing. Priority is provisional.

## 1. Hexagon reduction

For a centrally symmetric planar body $H$ put
$$
 T(H,B)=\{(x,y)\in\mathbb R^m\times\mathbb R^m:
              (u\cdot x,u\cdot y)\in H\text{ for every }u\in B^\circ\}.
$$
The ratio
$$
               \frac{|T(H,B)|}{|B|^2(|H|/4)^m}                  \tag{2}
$$
is invariant under any invertible planar linear change of $H$, by applying the same change to the pair of vectors $(x,y)$ with Jacobian $|\det|^m$. It equals one for every parallelogram by taking $H=[-1,1]^2$. If $B$ is a parallelotope it is likewise one for every $H$: normalize $B$ to a cube and test the coordinate normals, sufficient by convexity.

For (1) use $H=\{(v,w)\in[-1,1]^2:|pv+qw|\le1\}$. By polar duality $T(H,B)=\{(x,y)\in B^2:px+qy\in B\}$, so (1) is precisely (2) being at least one. The scalar probability is obtained by integration or by cutting two opposite triangles from the square. In the first two parameter regimes $H$ is a parallelogram; in the strict third regime it is a genuine hexagon. Conversely any centrally symmetric hexagon is a linear image of such a section, by normalizing two of its three strip inequalities.

## 2. A chord movement with an endpoint parallelogram

Write the six distinct extreme vertices of $H$ in cyclic order as $v_1,v_2,v_3,-v_1,-v_2,-v_3$. Take the first coordinate in the direction of a linear functional annihilating $v_2+v_3$, so $v_2,-v_3$ have equal positive coordinate. Their joining chord has $v_1$ alone on its outer side, the origin on its inner side. Indeed the endpoints are nonopposite, so its line misses the origin (distinct boundary points on one ray coincide), and the other outer arc contains just $v_1$. Normalize the first coordinate of $v_1$ to 1. Thus the chord has coordinate $a\in(0,1)$, and the opposite chord has coordinate $-a$. Each is a full vertical section: its endpoints are extreme points. Shear the vertical coordinate to give both chords center zero, and scale it so both are $[-1,1]$ in height. The resulting body is
$$
 H_t=\{(s,z): |s|\le1,\quad |z-t\,b(s)|\le f(s)\},\qquad
 b(s)=\operatorname{sgn}(s)\frac{(|s|-a)_+}{1-a},\qquad f(s)=1-|b(s)|.
$$
Here $t$ is the height at $s=1$, and $|t|<1$: the upper graph is concave and the lower convex, and equality would make some listed vertices nonextreme. These bodies have constant area for $-1\le t\le1$; $H_1,H_{-1}$ are parallelograms by the formulas. The construction is an elementary parallel-chord movement, and we give the full argument transferring it to the tensor volume.

For fixed $x\in B$ write $F_t(x)$ for the possible second columns $y$ with $(x,y)\in T(H_t,B)$. They are specified by
$$
            |u\cdot y-t\,b(u\cdot x)|\le f(u\cdot x)
                       \qquad(u\in B^\circ).
$$
There are no fibers outside $B$. Each fiber at $t$ contains the Minkowski average of the endpoint fibers with weights $(1+t)/2,(1-t)/2$, by the linear constraints. These endpoint fibers are negatives of one another, so Brunn–Minkowski gives $|F_t(x)|\ge |F_1(x)|$. Integrating proves (2) and (1).

## 3. Strictness

Set $\lambda=(1+a)/(1-a)>1$. The upper and lower lines of $H_1$ give
$$
        F_1(x)=B\cap\big((1+\lambda)x+\lambda B\big).
$$
For $x\in\operatorname{int}B$ this intersection has interior (it contains $x$ in its interior). If equality holds after integrating for $|t|<1$, Brunn–Minkowski equality forces $F_1(x)$ and its negative to be translates for almost every such $x$, i.e. the intersection is centrally symmetric. It must then be so at **every** $x\in\operatorname{int}B$. Indeed the compact intersections are Hausdorff continuous there, since an interior point common to both bodies approximates any point of the intersection by strict convex interpolation and the opposite semicontinuity follows from compactness. Central symmetry is closed under Hausdorff limits, by passing to a limit of centers.

We show this implies $B$ is a parallelotope. Call a normal regular if it is the unique supporting unit normal at some boundary point. Regular normals span the whole space and their supporting halfspaces cut out $B$. For example, the gauge is differentiable almost everywhere away from the origin. At a differentiability point its gradient is the corresponding unique support functional normalized by the supporting value. Approximate each point by such points; the gradients stay bounded in the polar and attain the gauge in the limit. This proves the halfspace assertion, hence spanning by boundedness.

If more than $m$ regular normal lines occur, choose one of them with unit normal $n$ such that $m$ other regular normals $v_i$ remain linearly independent, none parallel to $n$. Choose a regular point $y$ with normal $n$. At displacement $(\lambda-1)y$ the larger homothet contains $B$, since for $z\in B$,
$$
 \frac{z-(\lambda-1)y}{\lambda}
        =\frac{z}{\lambda}+(1-1/\lambda)(-y)\in B.
$$
This point is in the interior for any regular $z$ with normal not parallel to $n$: otherwise a common support hyperplane of $z$ and $-y$ would exist, contradicting uniqueness. In particular for each of the $m$ normals take regular contact points $\pm z_i$ for $\pm v_i$. They all remain in the larger homothet if the displacement is increased to $(\lambda-1+\delta)y$ for sufficiently small $\delta>0$. This is $(1+\lambda)x$ for some $x\in\operatorname{int}B$. Both opposite support values at every $v_i$ of the intersection are thus unchanged, forcing its center to be zero by independence. But it retains $y$ and loses $-y$ since the latter now maps to $-(1+\delta/\lambda)y$. This contradicts symmetry. Thus the regular normals lie in exactly $m$ independent lines, proving that $B$ is a parallelotope and finishing the equality statement.

## 4. The classical maximum

For completeness the maximum in the strict strip regime is attained precisely by ellipsoids. This upper half is a direct consequence of the **classical Riesz rearrangement inequality** and [Burchard's equality theorem](https://annals.math.princeton.edu/articles/13260), not a new upper bound. With \(a=|p|>0,b=|q|>0\), use the change of variables to \(aB\) and \(bB\) in the integral of \(\mathbf 1_{aB}(x)\mathbf 1_{bB}(y)\mathbf 1_B(x+y)\); the normalization is \(a^mb^m|B|^2\). The three radii of the rearranged balls are proportional to \(a,b,1\), so the strict triangle inequalities hold exactly in the nontrivial strip regime. Rearrangement yields the ball upper bound and Burchard's strict-admissibility theorem gives ellipsoids as the only equality case. Affine invariance gives equality for every ellipsoid.

## 5. Context of the many-summand question

For $k$ summands the same probability ratio is (2) with the planar $H$ replaced by a single-slab section of the $k$-cube and the powers $2,4$ replaced by $k,2^k$. For all coefficients equal to 1 and $k\to\infty$ the local central limit theorem makes the ratio converge to
$$
               |B|/(12^{m/2}\sqrt{\det\operatorname{Cov}B}),
$$
see the [tensor-local note](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/slicing-tensor-local.md) for the precise argument. Thus full unweighted tensor supermultiplicativity or even the many-equal-summand case would suffice for the sharp cube conjecture. The present theorem is its whole two-summand case, not an iteration argument.

