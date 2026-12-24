# Strong asymptotics, corner envelopes and interpolation for Fekete points on regular polygons

Research draft. Proposed proof, not externally reviewed. Companion to the [optimal arc discrepancy theorem](PROOF.md) for the square and regular polygons. This uses the discrepancy conclusion as an input. It is not a separate claim to solve Korevaar's question a second time.

Fix a regular $m$-gon of logarithmic capacity one, $m\ge4$, with boundary $\Gamma$ and closed filled polygon $K$. Let $\Psi$ map the exterior disk conformally to the exterior, with the normalization and orientation
$$
 \Psi(w)=w+O(w^{1-m}),\qquad
 \Psi'(w)=(1-w^{-m})^{2/m}.
$$
Use $t\in\mathbb R/\mathbb Z$, $\gamma(t)=\Psi(e^{2\pi i t})$,
$$
 \alpha=\frac2m,\quad d(t)=\operatorname{dist}(t,m^{-1}\mathbb Z),\quad
 v(t)=|\gamma'(t)|=2\pi(2|\sin\pi mt|)^\alpha,\quad
 a(t)=\sqrt{v(t)/(2\pi)}.
$$
For any maximizing Fekete configuration $z_j=\gamma(t_j)$ put
$$
 Q_n(z)=\prod_j(z-z_j),\qquad h=1/n,\qquad
 R(t)=h(d(t)+h)^\alpha,\qquad \rho(t)=\min_j|\gamma(t)-z_j|.
$$
Constants below may depend on $m$. The Fekete polynomial boundedness result of [Korevaar–Monterie (2001)](https://www.sciencedirect.com/science/article/pii/S0021904500935354) for analytic Jordan curves concerns a smooth setting. Here the vertices give nonuniform boundary scales.

## Results

Uniformly on compact subsets of $|w|>1$, with square root one at infinity,
$$
 \frac{Q_n(\Psi(w))}{w^n}\longrightarrow\sqrt{\Psi'(w)}. \tag{1}
$$
In the polygon interior $\log|Q_n|$ tends locally uniformly to the harmonic extension of the boundary function $\log a(t)$. On the entire boundary we have
$$
 |Q_n(\gamma(t))|\asymp (d(t)+h)^{1/m}\min\{1,\rho(t)/R(t)\},\qquad
 |Q_n'(z_j)|\asymp n(d(t_j)+h)^{-1/m}. \tag{2}
$$
The precise bulk limit is a sine profile (Section 5). In particular, for the Lebesgue constant $\Lambda_n$ of degree $<n$ complex polynomial interpolation at these nodes,
$$
 \lim_{n\to\infty}\|Q_n\|_{K}=2^{1+1/m},\qquad
 \lim_{n\to\infty}\frac{\Lambda_n}{\log n}=\frac2\pi .\tag{3}
$$

## 1. Geometry and discrepancy

Use circular distance for angular differences. The input from the companion proof is that
$$
 \nu_n=\sum_j\delta_{t_j}-n\,dt
 \quad\text{has a periodic primitive bounded independently of }n .\tag{4}
$$
Thus pairing against a function of bounded variation costs at most a constant times its variation, also on subintervals if one allows the two endpoint costs. In particular gaps are at most $Ch$.

We will use the chord estimates
$$
 |\gamma(t)-\gamma(s)|\asymp r(d(t)+r)^\alpha,\qquad r=|t-s|,
 \qquad
 |\Psi(w)-\gamma(t)|\asymp q(d(t)+q)^\alpha,\qquad
 q=|w-e^{2\pi it}|,\quad 1\le|w|\le2. \tag{5}
$$
Here is one verification. Near a prevertex $\xi$ use the local coordinate $W=\log(w/\xi)$, with $\operatorname{Re}W\ge0$. The formula for $\Psi'$ gives $\Psi(w)=\Psi(\xi)+b W^{1+\alpha}(1+O(W))$, $b\ne0$, with analytic parenthetical factor. On the closed right half-plane the ratio
$$
 \frac{|W^{1+\alpha}-Z^{1+\alpha}|}
 {|W-Z|(|W|+|Z|)^\alpha}
$$
is bounded above and below by positive constants: normalize $|W|+|Z|=1$, use injectivity since $1+\alpha<2$, and take the derivative limit on the diagonal. The higher-order error in the difference is $O(|W-Z|(|W|+|Z|)^{1+\alpha})$ by integration on the segment. This proves the estimates there; elsewhere use ordinary local regularity, injectivity and compactness.

The nodes have angular separation at least $c h$, and physical separation from $z_j$ at least $c R(t_j)$. Indeed a fundamental Lagrange polynomial has modulus at most one on $K$ by maximality and the maximum principle, and outside has modulus at most $|w|^{n-1}$ at $\Psi(w)$. By (5), in a disk of radius $c R(t_j)$ about $z_j$ exterior points have $q\le Ch$, so the polynomial is bounded by a constant there. Cauchy's derivative estimate in the half disk, using values one and zero at distinct nodes, gives physical separation. The angular assertion follows from (5).

Write
$$
 L(t,s)=\log|\gamma(t)-\gamma(s)|,\qquad H_n(t)=\log|Q_n(\gamma(t))|=\int L(t,s)\,d\nu_n(s).
$$
The last identity uses the zero equilibrium potential of the boundary in this normalization. On the complement of the diagonal,
$$
 |L_t(t,s)|\le C/r,\qquad |L_{ts}(t,s)|\le C/r^2,\tag{6}
$$
by (5), $|\gamma'|\asymp d^\alpha$ and $d(s)\le d(t)+r$.

## 2. Weak boundary limit and exterior asymptotics

In the exterior disk define
$$
 F_n(w)=\log(Q_n(\Psi(w))/w^n),\qquad F_n(\infty)=0.
$$
Its imaginary part is bounded uniformly. Indeed take the sum of the individual logarithms of $(\Psi(w)-\gamma(s))/w$ with respect to $\nu_n$. The mean subtracted is zero: its real part vanishes by the equilibrium potential in the exterior and the mean is analytic and vanishes at infinity. For fixed $w$ the argument as a function of $s$ has bounded variation uniformly: the point $\Psi(w)$ lies outside a convex polygon, and on each side the variation of the continuous argument is at most $\pi$. Use (4). By the Fourier conjugacy of real and imaginary parts, $H_n$ is bounded in $L^2(dt)$ and has mean zero; the boundary values follow also directly from the finitely many logarithmic singularities, using (5).

For a smooth real function $V$ supported compactly in an open side in angular coordinates put
$$
 J(t,s)=V(t)L_t(t,s)+V(s)L_s(t,s).
$$
At the diagonal the removable value is $J(t,t)=V'(t)+V(t)(\log v(t))'$ on the side and zero away from its support. The first variation under $t_j\mapsto t_j+\epsilon V(t_j)$ gives $\sum_{i\ne j}J(t_i,t_j)=0$. Moreover,
$$
 \int J(t,s)\,dt=-\int V'(t)L(t,s)\,dt.
$$
Indeed the first term is distributional integration by parts, and the second integrates to zero by differentiating the constant equilibrium potential. Both singular terms can equivalently be taken in symmetric principal value on the smooth side. Expanding the first variation using (4) gives
$$
 -2n\int H_n V'=\sum_j J(t_j,t_j)-\iint J\,d\nu_n\,d\nu_n. \tag{7}
$$
For fixed $V$ the last term is bounded by $C\iint |J_{ts}|$ by twice integrating by parts. This is finite: near the diagonal on an open side $J$ is a smooth divided difference; away from the diagonal the supported variable stays away from corners and the other variable needs only one derivative of $\gamma$. For clarity, quantitative bounds follow in Section 3.

Consequently every weak $L^2$ limit $H$ satisfies
$$
 -2\int H V'=\int V(\log v)'.
$$
Thus $H=\log a+C_j$ on each open side, with possibly different constants. But $\log a$ is the real boundary value of $\tfrac12\log\Psi'$, with bounded imaginary part and zero mean. The conjugates of $H_n$ are uniformly bounded, so the conjugate of $H-\log a$ is bounded as well (weak $L^2$ convergence and weak closedness of the bounded ball). A step function with a nonzero jump has an unbounded conjugate, since the conjugate of an interval indicator has logarithmic singularities of opposite signs at the endpoints. Hence all $C_j$ coincide, and the mean gives zero. This proves weak convergence to $\log a$. The exterior Poisson formula, or convergence of the Fourier coefficients with a uniform $L^2$ bound, gives $F_n\to\tfrac12\log\Psi'$ locally uniformly, proving (1).

For the interior, harmonic measure seen from a fixed interior point has an $L^2(dt)$ density, varying continuously in that norm on interior compact sets. Indeed the interior Schwarz–Christoffel map has derivative proportional to $(1-u^m)^{-\alpha}$ after a rotation. Its boundary speed is bounded below, so the change from exterior to interior angles has bounded derivative, and the ordinary interior Poisson kernels vary continuously on compact sets. Each $\log|Q_n|$ inside is the Poisson extension of its trace: in the disk, for each zero on the boundary subtract its logarithmic singularity $\beta\log|u-u_j|$, where $\beta=1$ on a side and $1-\alpha$ at a vertex by the interior map. The remainder is continuous to the boundary, and each subtracted logarithm has the asserted Poisson representation. The claimed interior convergence follows.

## 3. Uniform control of local averages

Write $f=\log a$. Fix a smooth nonnegative function $\psi$ supported in $(-1,1)$ with integral one. Write $\psi_{t,r}(u)=r^{-1}\psi((u-t)/r)$ in local coordinates. We claim for $0<r\le d(t)/8$,
$$
 \int\psi_{t,r}(H_n-f)=C_{n,j}+O(1/(nr)),\qquad C_{n,j}\longrightarrow0 , \tag{8}
$$
where $j$ labels the side and $C_{n,j}$ is the left side for its midpoint with radius one eighth the midpoint's corner distance.

To prove it take two such unit averages of comparable radii of order $r$ separated by $O(r)$ on one side, with the support hull at distance at least $cr$ from the corners. Their difference is $V'$ with $V$ supported in that hull and $|V^{(k)}|\le C_k r^{-k}$ for $0\le k\le3$. Then
$$
 \operatorname{Var}(J(t,t))+\iint |J_{ts}(t,s)|\,dt\,ds\le C/r. \tag{9}
$$
For the diagonal use $|(\log v)^{(k)}|\lesssim d^{-k}$ for $k=1,2$. Near the diagonal, say $|t-s|\le c r/2$ with one variable in the support, $J$ is a divided difference: using oriented side length $p$, it is
$$
 \frac{V(t)p'(t)-V(s)p'(s)}{p(t)-p(s)} .
$$
Upon rescaling the arguments by $r$ and lengths by $r v(t)$ locally (with the base speed frozen), the rescaled speed is bounded above and below with its derivatives through order three bounded, by the sine formula. The ratio of the two first divided differences therefore has two bounded rescaled derivatives apart from the common factor $1/r$; this follows immediately by writing each divided difference as an integral of a derivative. Hence $|J_{ts}|\lesssim r^{-3}$ on a region of area $O(r^2)$. Farther away, in the term supported in $t$ we have $|L_{tts}|\lesssim(r^{-1}+|t-s|^{-1})|t-s|^{-2}$ by differentiating (6)'s kernel formula and $|\gamma''(t)|\lesssim v(t)/r$ there. Thus $|\partial_t\partial_s(V(t)L_t)|\lesssim 1/(r|t-s|^2)$; integrate and include the symmetric term. This proves (9).

Now (7), (4), and (9) give $|\int(H_n-f)V'|\lesssim1/(nr)$. Compare successive averages by first doubling the radius up to $d(t)/8$ (adjust the final factor to be at most two), then doubling the distance of the center from the nearest corner up to the side midpoint, keeping radius equal to one eighth that distance. Consecutive supports meet the stated hull conditions, and the errors sum geometrically. This proves (8), with convergence of the reference means from Section 2.

## 4. The microscopic envelope, including vertices

For all sufficiently large $n$ choose $t_0$ on the same side as $t$ at distance at most $2h$ from $t$ with $d(t_0)\ge h$ (either side at a corner). We may take $t_0=t$ when possible. Average $H_n$ against $\psi_{t_0,h/8}$, writing brackets for this average. By (8),
$$
 \langle H_n\rangle=\frac1m\log(d(t)+h)+O(1).
$$
For $|s-t|\le 10h$,
$$
 \langle L(u,s)\rangle_u=\log R(t)+O(1).
$$
Indeed (5) gives the upper bound for distances and a lower bound $c R(t)(|u-s|/h)^{1+\alpha}$ there, up to fixed constants. The logarithm is integrable on this scale. The same bounds show that integrating $L(t,s)-\log R(t)$ against $n\,ds$ on this near interval costs $O(1)$ absolutely.

On the complementary interval the kernel $L(t,s)-\langle L(u,s)\rangle_u$ has size $O(h/|t-s|)$ and derivative in $s$ of size $O(h/|t-s|^2)$ by (6). Its pairing with $\nu_n$ is $O(1)$ by (4). Subtraction of the average thus gives
$$
 H_n(t)-\langle H_n\rangle=
 \sum_{|t_j-t|\le10h}\log\frac{|\gamma(t)-z_j|}{R(t)}+O(1).
$$
The near sum has boundedly many terms by (4), and all near nodes have scale $R(t_j)\asymp R(t)$. Physical separation gives a lower bound $cR(t)$ for all distances except possibly one. Far nodes already have such a lower bound by (5). Exponentiating proves the first part of (2); division by $|\gamma(t)-z_j|$ and passage to $t_j$ proves the derivative bound.

## 5. Bulk rigidity and the sine profile

Take any sequence of anchor nodes $\tau=t_i$ with $nd(\tau)\to\infty$. We prove
$$
 \frac{|Q_n(\gamma(\tau+h y))|}{a(\tau)}
       \longrightarrow 2|\sin\pi y|\quad\text{locally uniformly for }y\in\mathbb R,\qquad
 |Q_n'(\gamma(\tau))|\sim n/a(\tau). \tag{10}
$$

Using increasing periodic lifts, put $x_{k,n}=n(t_{i+k}-\tau)$. By (4) these differ from $k$ by $O(1)$, and gaps are bounded below. On a subsequence they converge for each fixed $k$ to $x_k$ with the same properties and $x_0=0$. The limiting equilibrium equations are
$$
 \operatorname{pv}\sum_{j\ne k}\frac1{x_k-x_j}=0 .\tag{11}
$$
Indeed at each fixed node $t_{i+k}$ the sum of $L_t(t_{i+k},t_j)$ over the other nodes is zero by stationarity for large $n$, and the integral in the second variable is zero in principal value. Subtract $n$ times this integral and multiply by $h$. Beyond angular radius $Rh$ about the node the result costs $O(1/R)$ by (4) and (6), including both endpoints of the cut. At fixed scaled distances the kernel tends to $1/(x_{k,n}-x)$ in the sense that the difference after subtracting this pole is $O(h/d(\tau))$ on bounded scaled intervals. This follows from the side speed formula. The symmetric principal integral of the model pole is zero. Pass first to the subsequence at each fixed $R$ avoiding limiting atoms at the cutoff, then let $R\to\infty$. Spatial and index symmetric cutoffs give the same sum since $x_j=j+O(1)$.

Write $b_k=x_k-k$. Subtracting the lattice equation gives an absolutely convergent harmonic equation
$$
 \sum_{j\ne k} c_{kj}(b_k-b_j)=0,\qquad
 c_{kj}=\frac1{(x_k-x_j)(k-j)}\asymp |k-j|^{-2}.
$$
Every such bounded solution is constant. In detail, let $\chi_k=(1-\log_2(1+|k|)/N)_+$. Then $\sum_{k\ne j}c_{kj}(\chi_k-\chi_j)^2=O(1/N)$. On shells $2^l\le1+|k|<2^{l+1}$ the same and adjacent shells use $|\chi_k-\chi_j|\lesssim |k-j|/(N2^l)$ and cost $O(N^{-2})$ per shell. Pairs of shells $l,l+p$ with $p\ge2$ cost $O(2^{-p}(1+p)^2/N^2)$; only $l<N$ matters. Multiplying the harmonic equations by $\chi_k^2 b_k$ and symmetrizing yields
$$
 \sum_{k\ne j}c_{kj}(\chi_k b_k-\chi_j b_j)^2
 =\sum_{k\ne j}c_{kj} b_k b_j(\chi_k-\chi_j)^2\longrightarrow0 .
$$
Taking limits on each fixed pair proves constancy, so $x_k=k$. This holds along every converging subsequence.

For amplitude put $P_n(y)=H_n(\tau+h y)-\log a(\tau)$. For fixed $B>1$ denote the average with weight $B^{-1}\psi(y/B)$ by $\langle\cdot\rangle_B$. By (8),
$$
 \langle P_n\rangle_B=O(1/B)+o_{n\to\infty}(1).
$$
We claim
$$
 P_n(y)-\langle P_n\rangle_B
 \longrightarrow \log|\sin\pi y|-\langle\log|\sin\pi u|\rangle_B \tag{12}
$$
locally uniformly away from the integers, and also near zero after subtracting $\log|y|$ from both sides. In the scaled variable $x$ the signed measure is the sum of atoms at $x_{j,n}$ minus $dx$ on a period of length $n$; its primitive is uniformly bounded. Use the kernel
$$
 \ell_n(y,x)=L(\tau+h y,\tau+h x)-\log(h v(\tau)).
$$
In the difference in (12) the constant cancels. For $|x|>R>2(B+|y|+1)$ in a centered period, the kernel difference $\ell_n(y,x)-\langle\ell_n(u,x)\rangle_B$ is $O((B+|y|)/|x|)$ with $x$-derivative $O((B+|y|)/|x|^2)$ by (6), so the tail pairing is $O((B+|y|)/R)$. On each fixed window $\ell_n(y,x)=\log|y-x|+o(1)$ uniformly after canceling the pole, by the side speed estimate. Thus along the subsequence the truncated expression converges for nonintegral $R$ to the corresponding sum over integers minus the Lebesgue integral. This is uniform as stated, since the atom at zero stays fixed, the other atoms converge, and the averaged logarithms are continuous. The Lebesgue difference on $[-R,R]$ tends to zero by direct integration, and the symmetric sum is (12) by the product for $\sin\pi y$. This proves the claim.

Let $B\to\infty$; the averaged logarithm on the right tends to $-\log 2$ by periodicity. This gives the asserted limit off the integers and, with the singular factor removed, at zero. The first limit extends uniformly across all integers on compact sets by (2), (5), and $x_{k,n}\to k$: the normalized modulus at $y$ near $k$ is $O(|y-x_{k,n}|)$. The derivative assertion follows by evaluating the limit after removing $|y|$ at zero, since $v(\tau)=2\pi a(\tau)^2$. This proves (10).

## 6. The two constants

For the supremum, points tending to a vertex give a vanishing contribution by (2). Elsewhere use (10) about a nearest angular node, at bounded scaled distance by (4). The upper limit is at most $2\max a=2^{1+1/m}$; equality follows by taking a sequence of nodes tending to a side midpoint and moving by $h/2$. The maximum principle extends the result to $K$.

For the interpolation norm it also suffices to work on the boundary, by subharmonicity of the sum of moduli of the fundamental polynomials. Each modulus is at most one. For $r_j=|t-t_j|\ge h$, its value satisfies by (2) and (5)
$$
 \frac{|Q_n(\gamma(t))|}{|\gamma(t)-z_j|\,|Q_n'(z_j)|}
 \le \frac{C}{n r_j}
 \left(\frac{d(t)+h}{d(t)+r_j}\right)^{1/m}.\tag{13}
$$
There are boundedly many nodes closer than $h$. If $n d(t)$ stays bounded, (13) summed dyadically using (4) costs $O(1)$ along that sequence. Otherwise take a subsequence with $n d(t)\to\infty$. For fixed small $\epsilon>0$ the sum over $r_j>\epsilon d(t)$ costs $O(1+\log(1/\epsilon))$ by the same bound. On $h\le r_j\le\epsilon d(t)$, the derivative estimate in (10) is uniform by the sequential assertion, $a(t_j)/a(t)=1+O(\epsilon)$, and the chord length is $(1+O(\epsilon)) v(t)r_j$. Again (10) about a nearby node bounds the numerator by $(2+o(1))a(t)$. Thus each term is at most
$$
 \frac{1+O(\epsilon)+o(1)}{\pi n r_j}.
$$
By partial summation of (4), $\sum_{h\le r_j\le\epsilon d(t)}1/(n r_j)=2\log(n\epsilon d(t))+O(1)$. This gives the upper constant on letting $\epsilon\downarrow0$. At points a half step from nodes tending to a side midpoint, (10) gives the matching numerator asymptotic, and the same summation gives the lower constant. This proves (3). $\square$
