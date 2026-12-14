# Uniform central limit theorems for random polytopes in arbitrary convex bodies

Research draft. Proposed proof, pending independent review.

Let $K\subset\mathbb R^d$ be a convex body of volume one, $d\ge2$. A cap means the intersection of $K$ with a closed halfspace. For $x\in K$ write $v(x)$ for the minimum volume of a cap containing $x$. Put $W(t)=\{v\le t\}$, $w(t)=|W(t)|$, and
$$
 m=n w(1/n).
$$
Let $P$ be the hull of either $n$ independent uniform points of $K$ (binomial model), or a Poisson process on $K$ of intensity $n$ (Poisson model).

**Theorem.** There are $C_d<\infty$ and $c_d>0$ such that for each of the statistics
$$
 T=|P|,\quad T=f_i(P)\quad(0\le i\le d-1)
$$
separately, in either model, for all sufficiently large $n$ depending only on $d$,
$$
 \boxed{\quad
 \sup_{z\in\mathbb R}
 \left|\mathbb P\!\left\{\frac{T-\mathbb E T}{\sqrt{\operatorname{Var}T}}\le z\right\}
 -\Phi(z)\right|\le C_d m^{-c_d}.
 \quad}
 \tag{1}
$$
Here $\Phi$ is the standard normal distribution function, $|\cdot|$ is volume, and $f_i$ counts $i$-faces. The centering and variance are those of the actual model. The constants are uniform over $K$, even for a sequence $K=K_n$ of changing shapes. We do not assert a joint CLT or the optimal exponent.

**Scope.** The binomial volume assertion proves the conjecture stated in [Van Vu, *Central limit theorems for random polytopes in a smooth convex set*, Conjecture 1.1 (2005 preprint)](https://arxiv.org/pdf/math/0503559#page=1) before the smoothness restriction. For prior results in special cases see [Reitzner on smooth bodies](https://doi.org/10.1007/s00440-005-0441-8), Vu above, [Bárány–Reitzner on Poisson polytopes in polytopes](https://arxiv.org/pdf/1010.3582), and [Pardon for arbitrary planar bodies](https://projecteuclid.org/journals/annals-of-probability/volume-39/issue-3/Central-limit-theorems-for-random-polygons-in-an-arbitrary-convex/10.1214/10-AOP568.full). [Thäle, *Uniform Berry–Esseen bounds for random polygons*, p. 4](https://arxiv.org/pdf/2612.00369#page=4) discusses the open unrestricted higher-dimensional case and gives sharper planar rates. The issue here is the absence of a shape hypothesis in dimensions $d\ge3$.

The proof uses a cap operator from the companion variance argument. We recall the precise input and its short proof. Summing powers of the positive kernel gives a gain on the shallowest points. Instead of deleting those points from the hull, we integrate out their randomness by conditional expectation; this is important because they can occur in many caps. A local score for each facet then leaves a dependency graph of controlled degree. Throughout, unspecified constants depend only on $d$.

## 1. Inputs and notation

We use the classical estimates of Bárány–Larman ([Bárány's survey, Theorem 6.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=6) and [Corollary 7.3](https://www.renyi.hu/~barany/cikkek/rsurv.pdf#page=9)):
$$
 t(\log(1/t))^{d-1}\lesssim w(t)\lesssim t^{2/(d+1)},\qquad
 w(\alpha t)\lesssim \alpha^d w(t)\quad(\alpha\ge1),
 \tag{2}
$$
for $0<t\le t_0(d)$. In particular $m\gtrsim(\log n)^{d-1}\to\infty$ uniformly and $m\le n$. We also use the [economic cap covering in Bárány–Reitzner, Theorem 3.2](https://www.renyi.hu/~barany/cikkek/121.pdf#page=5): for such a threshold $t$, there are master caps of volumes at most $C_dt$, each containing a core of volume at least $c_dt$, the cores disjoint and in $W(t)$, such that every cap of volume at most $t$ lies in a master cap.

Work with one of
$$
 F=n(1-|P|),\qquad F=f_i(P).
$$
For lower-dimensional nonempty hulls take ambient volume and ordinary face counts; use zero volume and counts on the empty hull. The [Bárány–Reitzner lower bound, Theorem 2.1](https://www.renyi.hu/~barany/cikkek/121.pdf#page=4) gives
$$
 \operatorname{Var}_{\rm Pois}F\gtrsim m.
 \tag{3}
$$
We will establish the matching upper bound in the course of the proof.

Write $M_x=K\cap(2x-K)$ for the full Macbeath region. We have
$$
 c_d v(x)\le |M_x|\le2v(x).
 \tag{4}
$$
For the upper bound use central symmetry. For the lower bound at an interior point, translate $x$ to zero and normalize $M_x$ between the Euclidean unit ball and its $d$-fold dilate by John's theorem. In these coordinates $v(0)$ is bounded above by a dimensional constant. Indeed set $R=2d^2$ and consider the directions $u$ with $Ru\in K$. If their convex hull contains zero, take a representation using at most $d+1$ directions. One has coefficient at least $1/(d+1)$, so both $Ru$ and $-(R/d)u$ are in $K$ for that direction, contradicting the normalization. Otherwise a closed halfspace through zero avoiding all such directions cuts a cap in the ball of radius $R$; this also holds when there are no such directions. Undo the affine normalization to obtain (4).

If $x,y$ lie in a common cap of volume at most $t$ and $x$ is interior, then
$$
 y-x\in C_d(t/v(x))(M_x-x).
 \tag{5}
$$
Indeed at $z=(x+y)/2$, the symmetric body $M_z-z$ contains $\frac12(M_x-x)$ and $\pm(y-x)/2$. Its volume is at most $2t$. In the preceding normalization of $M_x$, the convex hull of the half unit ball and the indicated vector has volume at least a dimensional constant times the length of the vector (use a perpendicular central disk as base). This gives (5) by (4) after rescaling the volumes.

## 2. A positive kernel and a gain near the boundary

For $t>0$ let $R_t(x,y)$ indicate that $x,y$ lie in a common cap of volume at most $t$, and put $V_t(x)=\int_K R_t(x,y)\,dy$. These relations are measurable: minimizing the required cap volume over directions gives a continuous function by compactness and continuity of the cap volume in the cutting plane. The same holds for any fixed finite tuple.

We recall the weighted Laplace estimate from the [companion variance proof](PROOF.md). Put $h(\xi)=\sup_{x\in K}x\cdot\xi$ and
$$
 A(x,y)=\int_{\mathbb R^d} e^{(x+y)\cdot\xi-2h(\xi)}\,d\xi .
$$
Then $A$ as an integral operator on $L^2(K)$ has norm at most $(2\pi)^d$, and for interior $x,y$,
$$
 R_u(x,y)=1\quad\Longrightarrow\quad A(x,y)\ge a/u,
 \qquad a=1/(2d!).
 \tag{6}
$$

Indeed the transform $Lf(\xi)=\int_K e^{x\cdot\xi-h(\xi)} f(x)\,dx$ has $L^2$ norm at most $(2\pi)^{d/2}$ as an operator to $L^2(\mathbb R^d)$. Pair with a compactly supported $L^2$ test function and insert a complex multiplier $\zeta$ in the exponent to get an entire scalar function. On the closed right half-plane the function is bounded by the two $L^1$ norms multiplied, and at $\zeta=iu\ne0$ by $(2\pi)^{d/2}|u|^{-d/2}$ times the product of the two $L^2$ norms, by Plancherel. Multiply by $\zeta^{d/2}/(1+\epsilon\zeta)^d$, using the branch positive on the positive real line and continuous up to the boundary. Apply maximum modulus on expanding half-disks (the product tends uniformly to zero on the semicircles). Evaluate at $1$ and send $\epsilon\downarrow0$. Tonelli on nonnegative inputs now gives the operator bound for the kernel of $L^*L$ displayed above.

For $z=(x+y)/2$, $D=K-z$, integrating the exponential by levels gives $A(x,y)=d!2^{-d}|D^\circ|$, where $D^\circ$ is the polar. Choose a basis in $D^\circ$ maximizing the absolute determinant $b$. All elements of $D^\circ$ have coefficients of modulus at most one in this basis by column replacement. Thus $D^\circ$ contains the simplex of volume $b/d!$ on that basis and zero, while $D\cap(-D)=M_z-z$ contains the cross-polytope of volume $2^d/(d!b)$ on its dual basis by bipolarity. Hence $A(x,y)\ge1/(d!|M_z|)$, proving (6) by (4).

**Weighted cap estimate.** There are constants $\delta>0$ and $t_*>0$ depending only on $d$ such that
$$
 \int_{W(t)} (t/v(x))^{2\delta} V_t(x)^2\,dx\lesssim t^2 w(t)
 \qquad(0<t\le t_*).
 \tag{7}
$$
Null boundary sets in such integrals are disregarded.

To prove this let $\rho=(2(2\pi)^d)^{-1}$ and form the nonnegative kernel
$$
 B=A+\rho A^2+\rho^2 A^3+\cdots
$$
using iterated kernel integrals. The series is bounded as an $L^2$ operator by the geometric norm estimate, with the kernel interpretation justified by monotone convergence on nonnegative inputs. Pointwise, allowing infinite values, $B=A+\rho BA$ by Tonelli. We claim
$$
 B(x,y)\ge \frac{c}{t}(t/v(x))^\delta
 \quad\text{if }R_t(x,y)=1,\quad 0<t\le t_*=2^{-d-1},
 \tag{8}
$$
for all interior $x,y$.

Write $s=v(x)$. Enlarge a witnessing cap to one $C$ of volume exactly $t$ by moving its plane, and let $D$ be a minimal cap for $x$. Express each as a sublevel set $g\le1$ on $K$ for a nonnegative affine function $g$ vanishing on a supporting plane (divide the support deficit by the cap width). Replacing the level by $2$ gives enlarged caps $2C,2D$ with at most $2^d$ times the original volumes, by homothety about a support point. Interpolate the functions by $(1-\lambda)g_C+\lambda g_D$ for $0\le\lambda\le1/2$. The level-one sublevel sets contain $x$, lie in $2C$, and at the final parameter also lie in $2D$. Their volumes vary continuously: the interpolated function cannot be constant, as the sublevel set is nonempty and lies in $2C$ of volume strictly less than one. Consequently for every $u\in[2^d s,t]$ there exists a cap of volume exactly $u$ containing $x$ inside $2C$.

Put $k=\lfloor\log_2(t/s)\rfloor$. We prove by induction on $k$ the lower bound $B(x,y)\ge a\beta^k/(2t)$ for a constant $\beta>1$ sufficiently close to one. Require $\beta^d\le2$ and $\beta\le\sqrt2$. For $k\le d$ use (6). For $k>d$ put $u_j=2^{-j}t$, $1\le j\le k-d$. In $2C$ there is a cap $D_j$ of volume $u_j$ containing $x$ as just proved. On $D_j$ the induction bound gives $B(x,z)\ge a\beta^{k-j}/(2u_j)$ almost everywhere. These bounds increase geometrically with ratio $2/\beta\ge\sqrt2$, so at each $z$ their sum over $j$ with $z\in D_j$ is at most four times their maximum. No disjointness of the $D_j$ is required. As $A(z,y)\ge a/(2^d t)$ on $2C$ almost everywhere, the kernel equation gives
$$
 B(x,y)\ge \frac{a}{2t}
 \left(2+\frac{\rho a}{4\cdot2^d}
 \sum_{j=1}^{k-d}\beta^{k-j}\right).
$$
This is at least $a\beta^k/(2t)$ if $\beta-1\le\rho a/(4\cdot2^d)$ since the sum equals $(\beta^k-\beta^d)/(\beta-1)$. This proves (8) with $\delta=\log_2\beta$ after adjusting the constant. Now $R_t$ is supported on $W(t)\times W(t)$, so (8) bounds $(t/v(x))^\delta V_t(x)$ there by $C_d t B\mathbf1_{W(t)}(x)$. The norm bound proves (7).

In particular (5) and (4) give $V_t(x)/t\lesssim (t/v(x))^{d-1}$ on $W(t)$, so
$$
 \int_K (V_t(x)/t)^{2+\eta}\,dx\lesssim w(t)
 \qquad (0<\eta\le 2\delta/(d-1)).
$$
We use (7) directly. For $s\le t\le t_*$ it yields
$$
 \int_{W(s)} V_t^2\lesssim (s/t)^{2\delta}t^2 w(t),\qquad
 \int_{W(s)} V_t\lesssim (s/t)^\delta t w(t),
 \tag{9}
$$
the second by Cauchy–Schwarz. For larger $t$ the unweighted versions on $K$ hold by (6) and the $L^2$ bound for $A$.

## 3. Removing the randomness of very shallow points

For $1\le q\le d$, the volume in $K^q$ of ordered tuples admitting a cap of volume $\le t$ containing all their points is at most
$$
 C_d t^{q-1} w(t).
 \tag{10}
$$
If the cap must also contain a fixed $x$, replace $w(t)$ by $V_t(x)$. For $q=1$ both versions are immediate. Otherwise integrate first in the barycenter $z$, keeping the first $q-1$ points as the other variables; the inverse Jacobian is $q^d$. Then $z$ lies in the same cap, so $|M_z|\le2t$. Each point $b$ belongs to $z+(q-1)(M_z-z)$: the reflected point $z-(b-z)/(q-1)$ is the centroid of the other $q-1$ points, and $z+(b-z)/(q-1)$ belongs to $[z,b]$. This proves the bounds.

Write $\mathcal P$ for the Poisson process and $D_x F=F(\mathcal P\cup\{x\})-F(\mathcal P)$, retaining the same $n$ in the volume scaling. We claim for $m^{-1}\le b\le1$ that
$$
 n\int_{W(b/n)}\mathbb E(D_x F)^2\,dx\lesssim b^\delta m.
 \tag{11}
$$
We also have the bound $O(m)$ on integrating over all of $K$.

Condition on a count $N$ between $n/2$ and $2n$. Almost surely the points are in general position. For fixed $x$ a visible facet means a facet with $x$ strictly exterior to its plane. Let $H_j(x)$ count the visible facets with exterior cap volume in $(t_j/2,t_j]$, $t_j=2^j/n$, $j\ge0$, including all volumes $\le1/n$ for $j=0$. Then
$$
 |D_xF|\lesssim \sum_{j\ge0}(1+nt_j) H_j(x).
 \tag{12}
$$
The added volume is covered by pyramids over visible facets, each lying in the corresponding cap. For counts, old nonvisible facets persist, so each lost face lies on a visible facet. Each new facet joins $x$ to a ridge of the old polytope bordering a visible facet: its normal is a positive combination of the two old facet normals at the ridge, and $x$ lies on the new plane and on neither old plane, hence violates one old inequality. Each visible simplex facet has only $d$ ridges, and all new faces lie on the new simplex facets. This proves (12).

For $t=t_j\le t_*$,
$$
 \int_{W(b/n)} \mathbb E[H_j(x)^2\mid N]\,dx
 \lesssim (1+nt)^{2d}e^{-cnt}(b/(nt))^\delta w(t).
 \tag{13}
$$
Indeed expand into ordered pairs of defining $d$-subsets with overlap $l$, of which there are $O(n^{2d-l})$. For fixed defining points and $x$, the exterior sides must be those containing $x$. The remaining $N-2d+l$ points must miss the open caps, costing a factor at most $C e^{-cnt}$ because for $j\ge1$ one cap has volume $>t/2$, and for $j=0$ we can use the trivial bound one. When $l<d$, apply the fixed-$x$ version of (10) to the first subset and then to the fresh $d-l$ points in the second, ignoring the shared points in the latter test. These two restrictions on disjoint groups of points cost at most $C_d t^{2d-l-2}V_t(x)^2$. For $l=d$ one test costs $C_d t^{d-1}V_t(x)$. Integrating by (9) gives (13). The same argument without the $b/(nt)$ factor applies over all of $K$ for every $t$.

Sum the square roots of (13) with the factors in (12), using (2); the resulting polynomial factors in $2^j$ are absorbed by exponential decay. Terms with $t_j>t_*$ are exponentially small in $n$ by the unweighted estimate. The count outside $[n/2,2n]$ is negligible by Poisson tails and the bound $|F|\lesssim n+(1+N)^d$, valid also under one insertion with an adjusted constant. Since $b\ge m^{-1}\ge n^{-1}$ these exponential errors are harmless. This proves (11) and its unweighted analogue.

Put
$$
 b=m^{-1/(32d)},\qquad
 \mathcal H=\sigma(\mathcal P\text{ restricted to }K\setminus W(b/n)).
$$
By the Poisson variance inequality applied to the independent shallow process, (11) gives
$$
 \|F-\mathbb E[F\mid\mathcal H]\|_2^2\lesssim b^\delta m,\qquad
 \operatorname{Var}_{\rm Pois}F\lesssim m .
 \tag{14}
$$
For clarity, the inequality $\operatorname{Var}F\le n\int\mathbb E(D_xF)^2\,dx$ on a region of volume $V$ follows here by taking $J$ independent trials, each absent or placing a uniform point there with probability $nV/J$. Apply Efron–Stein with the deletion value as predictor, then send $J\to\infty$. Conditional on the count the points are independent uniform, and the count converges to the Poisson law with uniformly bounded moments of every fixed order, so the polynomial bounds justify the passage. The same argument works after fixing the outside configuration and then averaging, proving the first inequality of (14).

## 4. Local facet scores and the cost of large caps

Choose a fixed point $o$ in $K$, the center of a John ellipsoid, and use it as origin. In the affine normalization with the ellipsoid a unit ball, $K$ lies inside the ball of radius $d$. The event $o\notin\operatorname{int}P$ has probability $O(e^{-c_dn})$ in both models. Indeed take small balls of a fixed dimensional radius around the points $\pm e_i/2$ in the unit ball. Hitting them all suffices by separation, and each has probability content bounded below uniformly. Affine normalization here only compares volume ratios.

For any $d$-tuple of sample points in a hyperplane not through $o$, take its exterior cap on the side avoiding $o$. Use the tuple only when no other sample point lies strictly in this cap beyond the hyperplane. Count each unordered tuple once. On $o\in\operatorname{int}P$ these are precisely the facets. The following scores depend only on the tuple, $K$ and fixed choices, not on the rest of the sample:

* For $n(1-|P|)$ use $n$ times the volume of the portion of $K$ in the cone of rays from $o$ through the simplex of the tuple, beyond the facet plane. It is at most $n$ times the cap volume. When $o$ is interior to $P$, the radial decomposition gives the required sum up to null boundaries.
* For $f_i$, assign each $i$-face to one facet containing it, as follows. Fix a generic objective vector $c$. A tuple with vertex vectors $v_1,\ldots,v_d$ relative to $o$ determines vectors $r_j$ by $v_k\cdot r_j=-\mathbf1_{\{k=j\}}$. Its score counts subsets $I\subseteq[d]$ with $|I|=i+1$ and $c\cdot r_j<0$ for all $j\notin I$. This is at most $2^d$.

To verify the second rule when $o$ is interior, use the polar polytope $P^\circ=\{u:v\cdot u\le1\ \text{for every sample vector }v\}$. A facet of $P$ gives a vertex of $P^\circ$ with exactly its $d$ inequalities active, with linearly independent normals. The face indexed by $I$ corresponds to the polar face obtained by imposing the equalities indexed by $I$. The feasible tangent cone of this polar face at the given vertex is generated by the $r_j$ with $j\notin I$, as seen by writing the active inequalities in the basis dual to the $v_k$. Thus the test assigns the face to precisely the unique vertex maximizing $c\cdot u$ on its polar face. Its vertices correspond exactly to the facets of $P$ containing the given face. The vector $c$ can be fixed deterministically so that no tested direction is orthogonal to it almost surely, by first choosing a continuous independent vector and using Fubini; equivalently one may exclude ties for all finite sample sizes by a countable union. General position excludes singular tuples almost surely. One may set scores to zero on singular tuples. The polar argument is used only for correctness on the interior event.

Let $L=C_0\log m$ with a sufficiently large dimensional constant and $\tau=L/n$. Let $F_0$ be the sum of the scores above restricted to empty exterior caps of volume at most $\tau$. Directly by construction $F_0$ is determined by the point process in $W(\tau)$, including the emptiness tests. We have in **both** models
$$
 \|F-F_0\|_2\lesssim m^{-2}.
 \tag{15}
$$

Here are details. For $t=2^j\tau$, $j\ge1$, let $J_t$ count empty exterior tuples with cap volume in $(t/2,t]$. The same ordered-pair calculation as for (13), now using the unrestricted version of (10), gives for counts $n/2\le N\le2n$
$$
 \mathbb E[J_t^2\mid N]\lesssim
 e^{-cnt}\left(
 \sum_{l=0}^{d-1}n^{2d-l} t^{2d-l-2}w(t)^2
 +n^d t^{d-1}w(t)\right).
$$
For a pair with overlap $l<d$, the first group and the fresh group indeed each have to be in a cap of volume at most $t$; the side choices are fixed by $o$. For the diagonal there is one group. Since $w(t)\lesssim(nt)^d m/n$ by (2) and $nt\ge L\ge1$, the square root is at most $C_d m(1+nt)^{C_d} e^{-c'nt}$. Multiply by the score bound $C_d(1+nt)$ and sum over $j$. This gives $O(m^{-2})$ for sufficiently large $C_0$. On exceptional count or interior events, polynomial sample-size bounds on the sum of all scores and on $F$ give exponentially small $L^2$ errors, proving (15).

## 5. A dependency graph after conditional expectation

Take an economic cap covering at $\tau$ from §1. Assign each cap used in $F_0$ to the first master cap containing it in a fixed ordering. Write $F_0=\sum_{a=1}^J Y_a$, grouping by that assignment. Each $Y_a$ depends only on sample points in the corresponding master $C_a$: the assignment is determined by geometry, and the tuple and its emptiness test are inside $C_a$. In the Poisson model put
$$
 G_a=\mathbb E[Y_a\mid\mathcal H],\qquad G=\sum_a G_a.
$$
Use the version obtained by integrating the shallow points inside each master against their independent Poisson law. In particular $G_a$ depends only on points in $C_a\setminus W(b/n)$, and $G$ is a function of the restriction to $W(\tau)$, since $F_0$ is. These same deterministic functions can be evaluated on binomial configurations. By (14), (15) and contraction of conditional expectation,
$$
 \|F-G\|_{2,{\rm Pois}}\lesssim \sqrt m\, b^{\delta/2}+m^{-2},\qquad
 \operatorname{Var}_{\rm Pois} G\asymp m
 \tag{16}
$$
using (3).

The Poisson variables $G_a$ have a dependency graph joining masters whose intersections contain a point of depth $>b/n$. This means any two disjoint index groups with no edge between them give independent families, by independence of the Poisson restrictions. We claim that the number of vertices $J$ and maximum closed neighborhood size $D$ satisfy
$$
 J\lesssim m(1+L)^{C_d},\qquad D\lesssim (L/b)^d.
 \tag{17}
$$
Indeed the disjoint cores in $W(\tau)$ give $J\lesssim w(\tau)/\tau$, yielding the first estimate by (2). If $C_a,C_{a'}$ meet at the indicated $x$, every $y\in C_{a'}$ satisfies
$$
 y-x\in C_d (L/b)(M_x-x)\subseteq C_d (L/b)(C_a-C_a).
$$
The first inclusion is (5). For the second, given $x\pm z\in K$, at least one of $x\pm z$ belongs to $C_a$ because $x\in C_a$ and it is a cap. Thus all neighboring master caps lie in $C_a+C_d(L/b)(C_a-C_a)$, of volume $O_d((L/b)^d\tau)$ by applying John's normalization to $C_a$. Counting their disjoint cores proves (17). Finally
$$
 \|G_a\|_{4,{\rm Pois}}\le\|Y_a\|_{4,{\rm Pois}}\lesssim (1+L)^{C_d}
 \tag{18}
$$
since each master has Poisson count of mean at most $C_dL$, each tuple scores at most $C_d(1+L)$ and there are at most the $d$th power of its count many tuples.

## 6. Normal approximation and fourth moments

For random variables in a dependency graph let $X_a$ be centered, $S=\sum_{a=1}^J X_a$, $\mathbb E S^2=1$, and $u=\max_a\|X_a\|_4$. With maximum closed neighborhood size $D$, one has
$$
 d_{\rm W}(S,Z)\lesssim JD^2u^3+(JD^3)^{1/2}u^2,\qquad
 |\mathbb E S^4-3|\lesssim JD^3u^4,
 \tag{19}
$$
where $Z$ is standard normal and $d_{\rm W}$ takes the supremum of expectation differences over all $1$-Lipschitz functions. We give the argument for clarity.

For a $1$-Lipschitz test $g$, the Stein equation $f'(x)-xf(x)=g(x)-\mathbb E g(Z)=:H(x)$ has a solution with $\|f'\|_\infty$ and the Lipschitz constant of $f'$ absolutely bounded. Indeed use $f(x)=e^{x^2/2}\int_{-\infty}^x H(y)e^{-y^2/2}\,dy$. For $x\ge0$ the upper-tail representation is $f(x)=-\int_0^\infty H(x+s)e^{-xs-s^2/2}\,ds$. Since $|H(x)|\le x+1$, $f$ is bounded there. Subtracting $H(x)$ inside the integral and using
$1-x\int_0^\infty e^{-xs-s^2/2}\,ds=\int_0^\infty s e^{-xs-s^2/2}\,ds=O((1+x)^{-2})$
gives $|f'(x)|=O((1+x)^{-1})$. By reflection the bounds hold on the negative half-line as well, so $f''=f+xf'+g'$ is bounded almost everywhere with $f'$ locally absolutely continuous.

Let $S_a$ sum the $X_j$ in the closed neighborhood of $a$. By independence $\mathbb E X_a f(S-S_a)=0$. Expanding to first order at $S$ and applying Hölder,
$$
 \mathbb E S f(S)=\mathbb E f'(S)\,Q+O(JD^2u^3),\qquad
 Q=\sum_a X_a S_a .
$$
We have $\mathbb E Q=1$ and $\operatorname{Var} Q\lesssim JD^3 u^4$: each of the at most $JD$ ordered products can correlate with only $O(D^2)$ others. This proves the first bound. For the second, expand the fourth moment minus three times the square of the variance, subtracting the three covariance pairings on each ordered quadruple. The contribution vanishes if the graph on the four positions, joining equal or adjacent indices, is disconnected, by independence and centering. Only $O(JD^3)$ connected quadruples remain by choosing a spanning tree, and their individual absolute contributions are at most $4u^4$.

Apply (19) under the Poisson law to $X_a=(G_a-\mathbb E G_a)/\sigma$ with $\sigma^2=\operatorname{Var} G$. From (16)–(18),
$$
 J\lesssim m(1+\log m)^{C_d},\qquad
 D\lesssim m^{1/32}(1+\log m)^{C_d},\qquad
 u\lesssim m^{-1/2}(1+\log m)^{C_d}.
$$
Therefore, writing $S=(G-\mathbb E_{\rm Pois}G)/\sigma$,
$$
 d_{\rm W}(S,Z)\lesssim m^{-1/4},\qquad \mathbb E_{\rm Pois} S^4\lesssim1.
 \tag{20}
$$
In particular the Kolmogorov distance is $O(m^{-1/8})$: approximate a half-line indicator from above and below by linear ramps of width $m^{-1/8}$ and use the bounded normal density. This estimate is for the projected statistic under Poisson sampling; the final exponent in (1) will be smaller.

## 7. Transfer and exact standardization

The binomial process is the Poisson process conditioned on total count $n$. This step concerns integer $n$; the preceding Poisson estimates work for real means as well. Put $p=w(\tau)$. By (2) and $m\le n$,
$$
 p\lesssim (L/n)^{2/(d+1)}\lesssim m^{-1/(d+1)} .
$$
On the restriction to $W(\tau)$, the binomial likelihood ratio against Poisson, as a function of the number $q$ of retained points, is
$$
 R(q)=
 \frac{\mathbb P\{\operatorname{Pois}(n(1-p))=n-q\}}
 {\mathbb P\{\operatorname{Pois}(n)=n\}},
$$
with zero numerator if $q>n$. By Stirling's formula at the Poisson mode, uniformly in $q$,
$$
 0\le R(q)\le (1-p)^{-1/2}(1+O(1/n))\le 1+C(p+1/n).
$$
Thus $\mathbb E_{\rm Pois} R=1$ and $\mathbb E_{\rm Pois}(R-1)^2\lesssim p+1/n$ (use $R^2\le(\sup R)R$). The laws of $S$ in the two models have distribution functions differing by $O(\sqrt{p+1/n})$. Importantly, (20) and Cauchy–Schwarz also show
$$
 |\mathbb E_{\rm bin} S|+|\mathbb E_{\rm bin}S^2-1|\lesssim\sqrt{p+1/n}.
 \tag{21}
$$
Small distributional error alone would not justify changing the mean and variance.

Both $F_0$ and $G$ are functions of the retained process. Since $\|F_0-G\|_{2,{\rm Pois}}\lesssim \sqrt m\, b^{\delta/2}+m^{-2}$ by (15)–(16), the bounded likelihood ratio gives the same bound under binomial sampling. For either model, use (15) once more and set
$$
 U=\frac{F-\mathbb E_{\rm Pois}G}{\sigma},\qquad
 \epsilon_m=m^{-1/8}+m^{-1/(2(d+1))}+b^{\delta/2}.
$$
We have $\|U-S\|_2\lesssim\epsilon_m$, $|\mathbb E U|+|\operatorname{sd}(U)-1|\lesssim\epsilon_m$ by (20)–(21) and the triangle inequality, and $d_{\rm K}(S,Z)\lesssim\epsilon_m$. Here $d_{\rm K}$ denotes Kolmogorov distance and expectations and standard deviations of $U$ are in the model in question. Consequently $(U-\mathbb E U)/\operatorname{sd}(U)$ differs from $S$ by $O(\epsilon_m)$ in $L^2$. Chebyshev at threshold $\sqrt{\epsilon_m}$ and bounded normal density give Kolmogorov distance $O(\sqrt{\epsilon_m})$ to $Z$ for this exactly standardized variable. This proves (1), for instance with
$$
 c_d=\min\{1/16,\ 1/(4(d+1)),\ \delta/(128d)\}>0.
$$
For volume the change from scaled deficit to volume just reflects the normalized variable, preserving Kolmogorov distance to the continuous symmetric normal law. All shape estimates used were dimension-only or affine-normalized; in particular no inradius or boundary regularity is held fixed as $n$ grows.
