# Mixed Gaussian fluctuations for convex hulls of arbitrary log-concave samples

Research manuscript. The continuous coordinate is missing sampling probability, not Euclidean volume.

## 1. Result and context

Fix $d\ge2$. Let $\nu$ be a full-dimensional log-concave probability measure on $\mathbb R^d$. It may have unbounded support and need not be rotationally invariant. Let $P$ be the convex hull of $n$ iid observations or of a Poisson process with intensity $n\nu$. Write
$$
 v(x)=\inf_{H\ni x}\nu(H),\quad W(t)=\{x:v(x)\le t\},\quad w(t)=\nu(W(t)),\quad m=nw(1/n)
$$
with closed halfspaces $H$. The infimum is attained by minimizing over directions and cutting through $x$, since $\nu$ has a density. Put $r=\lfloor d/2\rfloor$ and
$$
 X=(n(1-\nu(P)), f_0(P),\ldots,f_{r-1}(P)),\quad
 \mu=\mathbb E X,\quad \Sigma=\operatorname{Cov} X.
$$
Use ordinary face counts on deficient hulls and zeros on the empty hull, and let $R$ round only the last $r$ coordinates to nearest integers.

**Theorem.** For dimension-only constants $c,C,\zeta>0$, for every such $\nu$ and all sufficiently large $n$ depending only on $d$, in both models,
$$
 m\ge c\log\log n,\qquad
 c m I\preceq\Sigma\preceq C m I,\qquad
 d_{\rm TV}(\mathcal L(X),\mathcal L(R Z))\le C m^{-\zeta},
 \qquad Z\sim N(\mu,\Sigma).
 \tag{1}
$$
In particular
$$
 \operatorname{Var}\nu(P)\asymp_d n^{-1}w(1/n),\qquad
 \operatorname{Var} f_j(P)\asymp_d n w(1/n)\qquad(0\le j\le d-1).
$$
Indeed full-dimensional hulls are almost surely simplicial and Dehn–Sommerville expresses every remaining face count affinely in these counts. The initial nonconstant $h$-entries are unitriangular functions of the initial face counts, the $h$-vector is symmetric, and each positive-dimensional face-count formula has nonzero dependence on these entries (the coefficient of $h_1$ in $f_j$ before symmetry is $\binom{d-1}{d-1-j}>0$, and all coefficients are nonnegative). Deficiency in the Poisson model has exponentially small probability and polynomially bounded effects. Rounding before applying this affine map gives a joint approximation for all face counts. The continuous variable in (1) is **missing sampling probability**, not unweighted Euclidean volume of an unbounded container.

For context, [Pafis, Theorems 1.2–1.3](https://arxiv.org/pdf/2612.01179#page=3) proves the corresponding mean estimates and raw moment estimates for missing probability and vertices. [Pafis–Pandis, Theorems 1.1–1.2](https://arxiv.org/pdf/2608.21663#page=4) proves lower variance bounds for intrinsic volumes and face numbers for full-support rotationally invariant log-concave laws. We make no assertion here about Euclidean intrinsic volumes. [Giannopoulos–Pafis, Theorem 1.1](https://arxiv.org/pdf/2611.29020#page=3) and [Pafis, Theorem 1.5](https://arxiv.org/pdf/2611.29013#page=4) give stronger wet-part comparisons than needed here.

The uniform-on-a-convex-body case of (1) is already in [M: Mixed continuous–lattice Gaussian law](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/2c4901063d72edfc30d99fa1556b6fc3892ebbc3/research/random-hull-mixed-gaussian/MIXED-TV.md), building on [R191](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) and [U: Common-cap bounds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/LOCAL-ESTIMATES.md). We use those results and methods with precise dependencies below. Extending them to general log-concave laws requires controlling pairs and tuples across arbitrarily different density levels, bypassing the bounded-container dependency graph, and constructing isolated sites where even the weighted volume increments jointly smooth with the integer increments. The comparison is uniform if the law varies with $n$. We do not claim a sharp exponent in the approximation rate. A bounded literature screen is not a priority certificate.

Throughout, constants in comparisons may depend only on $d$ unless indicated.

## 2. Two normalizations and a lower growth estimate

Write the density as $f=M e^{-\varphi}$ with $M=\max f$ and $\varphi$ nonnegative, convex, lower semicontinuous, possibly infinite. Use the usual upper semicontinuous representative. The sets $K_i=\{\varphi\le i\}$ for integers $i\ge1$ are convex bodies. For clarity, a positive sublevel of $\varphi$ about a maximizer has interior by convexity and full dimension, and integrability forces boundedness. Equivalently, before normalizing, take any positive superlevel of the density with interior; all lower positive levels are bounded by integrability and convexity, and upper semicontinuity then gives attainment. A nondegenerate integrable log-concave density cannot have an infinite value, by interpolation with an open set of positive values.

We repeatedly use this elementary normalization, **also for restrictions to halfspaces**. For a log-concave measure of finite mass $b>0$ in its dimension, change coordinates so the John ellipsoid of the superlevel at maximum divided by $e$ is the unit ball. Denote the resulting density, including the Jacobian, by $\psi$. Then
$$
 \psi(y)\asymp b\quad (|y|\le1),\qquad \psi(y)\le Cb e^{-c |y|}\quad (y\in\mathbb R^d).
 \tag{2}
$$
Indeed the superlevel lies inside the ball of radius $d$ and contains a maximizer; by convexity of the negative log density the superlevel at maximum times $e^{-j}$ lies in the dilation by $j$ about this maximizer for $j\ge1$. Integrating these estimates proves (2). On the half unit ball $\log\psi$ is uniformly Lipschitz because it is concave with oscillation at most one on the unit ball. In dimension one (2) also gives $\sup\psi\le C/\sigma$ in the original coordinates for a probability density of standard deviation $\sigma$, by the upper bound on the second moment after normalization.

Here is a useful uniform divergence argument. Write $t=1/n$ and fix a direction $e$. Normalize the projected coordinate along $e$ so its lower and upper $t$-tail cutoffs are $0,1$. Rotate a unit vector continuously from $e$ to $-e$ and at every direction take the upper halfspace of $\nu$-mass $t$. The conditional means and standard deviations of the **fixed** projected coordinate vary continuously: projection quantiles are unique in the interior of the projection support and vary continuously by dominated convergence; the moments follow by the same argument. These conditional distributions are nondegenerate and log-concave by the marginal theorem of Prékopa. At the starting cap the standard deviation $\sigma_0$ is at most $C/\log(1/t)$: the log survival function is concave, so from the median to $1$ its secant slope is at most $-\log(1/(2t))$. Thus the conditional survival at $1+u$ is at most $(2t)^u$ for $u\ge0$.

Let $\sigma_*$ be the maximum conditional standard deviation along this path. Since the end means span $[0,1]$, one can choose $\gtrsim 1/\sigma_*$ caps with mean separation $5\sigma_*$ when $\sigma_*$ is small. In each retain the slice within two conditional standard deviations of its mean. These disjoint slices lie in $W(t)$ and each has mass at least $3t/4$. Hence $\sigma_*\gtrsim 1/m$, also for larger $\sigma_*$ since $m\ge1$. Now choose caps at successive widths $2^j\sigma_0\le\sigma_*$ by continuity. Their analogous slices have pairwise overlaps at most $Ct\,2^{-|i-j|}$, by bounding the larger-width conditional density on the shorter interval via (2). Cauchy–Schwarz applied to the sum of the indicators shows that their union has mass at least $ct$ times their number. If $m\le\sqrt{\log n}$ this number is at least $c\log\log n$ for large $n$; otherwise the desired bound already holds. This proves the first assertion of (1).

## 3. A common-halfspace operator with a gain

For log-concave measures, the operator bounds below can also be deduced from [Pafis’s perspective representation, Lemma 4.1 and equations (4.2)–(4.3)](https://arxiv.org/pdf/2611.29013#page=22) together with the uniform-body kernel bounds of M in dimension $d+1$: every original halfspace lifts to an equal-mass cap, the common-halfspace kernel is dominated by the lifted common-cap kernel, and the lifted depth is at most the original depth. The last moment bound then follows by combining the lifted pointwise common-cap volume bound with the weighted operator estimate, applied to the indicator of the preimage of $W(t)$. The level-based proof below is included for a direct derivation.

Let $R_t(x,y)$ indicate that a common closed halfspace of mass at most $t$ contains $x,y$, and put
$$
 B_t(x)=\{y:R_t(x,y)=1\},\qquad V_t(x)=\nu(B_t(x)).
$$
Use the same symbol $R_t$ for the integral operator on $L^2(\nu)$. All common-halfspace tests for fixed finite tuples are measurable by minimizing over directions and cutting through the extreme necessary point. We prove, with $\alpha,\eta>0$ depending only on $d$,
$$
 \|R_t\|_{2\to2}+\|(t/v)^\alpha R_t\|_{2\to2}\le Ct,\qquad
 \int (V_t/t)^{2+\eta}\,d\nu\le Cw(t)
 \qquad(t>0).
 \tag{3}
$$
The weight multiplies the output. Null sets on the support boundary can be disregarded.

We use three uniform-volume facts, with **unnormalized Lebesgue measure** on any convex body $K$. Write $h_K$ for its support function, $v_K$ for halfspace depth in volume units, and $M_z^K=K\cap(2z-K)$.

* By [R191, §§1–2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) the transform $L_K a(\xi)=\int_K e^{x\cdot\xi-h_K(\xi)}a(x)\,dx$ has $L^2(dx)\to L^2(d\xi)$ norm at most $(2\pi)^{d/2}$, and
$\int e^{z\cdot\xi-h_K(\xi)}\,d\xi\gtrsim 1/v_K(z)$ for interior $z$.
* By the appendix of M, (A2), the kernel
$q^{-1}(q/v_K(x))^a$, with $q=v_K((x+y)/2)$, has bounded $L^2(K)$ norm as an operator for some $0<a<1$. In particular on common caps of volume $\le u$ it dominates $u^{-1}(u/v_K(x))^a$ for **every** $u>0$ since $q\le u$.
* By U (4)–(5), $|M_x^K|\asymp v_K(x)$, and if $x,y$ share a cap of volume $\le u$, then $y-x\in C(u/v_K(x))(M_x^K-x)$. Thus all such $y$ together have volume at most $Cu(u/v_K(x))^{d-1}$.

These statements are invariant under scaling the volume units, with the factors shown.

Partition the support into $S_1=K_1$, $S_i=K_i\setminus K_{i-1}$ for $i>1$. For $x\in S_i,y\in S_j$, $i\le j$, let $\lambda=(2+j-i)^{-1}$ and $z=(1-\lambda)x+\lambda y$. Convexity gives $z\in K_{i+1}$ and
$$
 h_{K_{i+1}}\ge(1-\lambda) h_{K_i}+\lambda h_{K_j}.
$$
When $R_t(x,y)=1$, the same halfspace cuts $K_{i+1}$ in volume $\le e^{i+1}t/M$. The transform bound therefore gives
$$
 R_t(x,y)\lesssim \frac{e^i t}{M}
 \int e^{(1-\lambda)(x\cdot\xi-h_{K_i}(\xi))}
       e^{\lambda(y\cdot\xi-h_{K_j}(\xi))}\,d\xi .
$$
The integral kernel on the right has $L^2(dx)$ bilinear norm at most $C[\lambda(1-\lambda)]^{-d/2}$, by the two transforms, dilation and Cauchy–Schwarz. Multiplying by $\sqrt{f(x)f(y)}$ to pass to $L^2(\nu)$, and using symmetry for $i>j$, shows that the block operator norm is at most
$$
 Ct(2+|i-j|)^{d/2}e^{-|i-j|/2}.
 \tag{4}
$$

For either ordering set $k=\max(i,j)$, $u=e^k t/M$. A common halfspace cuts $K_k$ in volume $\le u$, and $v(x)\ge Me^{-k}v_{K_k}(x)$. Hence the block with output weight $(u/v_{K_k})^a$ has norm $\le Ct e^{|i-j|/2}$ by M (A2) and the same square-root density change. This weight dominates $(t/v)^a$. Interpolate with (4) by Hölder on nonnegative bilinear tests, taking a small fixed positive fraction of the weighted estimate. We retain exponential decay in $|i-j|$ with a positive weight exponent $\alpha$. Summing the block norms by fixed difference $j-i$ proves the operator assertions in (3).

For the last assertion put $V_{ij}=\mathbf1_{S_i}R_t\mathbf1_{S_j\cap W(t)}$, where the middle operator acts on the right-hand indicator. The third volume fact gives
$$
 V_{ij}(x)/t\lesssim e^{k-j}(u/v_{K_k}(x))^{d-1}\qquad(x\in S_i).
$$
Thus, with $\epsilon=2a/(d-1)$, the weighted block estimate **before** interpolation shows
$$
 \int (V_{ij}/t)^{2+\epsilon}\,d\nu
 \lesssim e^{C|i-j|}\nu(S_j\cap W(t)).
$$
Interpolate this integral bound with the exponentially decaying squared bound from (4). For some $\eta>0$ the exponent $2+\eta$ now has right-hand side $C e^{-c|i-j|}\nu(S_j\cap W(t))$. For each fixed index difference the output supports are disjoint. Sum the integrals at that difference, then use the triangle inequality in $L^{2+\eta}$ over differences. This proves (3).

Two consequences, sufficient in place of sharp wet-part comparisons, are
$$
 w(s)\le C(s/t)^{2\alpha}w(t)\quad(0<s\le t\le1),
 \qquad w(\lambda t)\le C\lambda^2 w(t)\quad(0<t\le1,\ \lambda\ge1).
 \tag{5}
$$
Indeed $V_t=R_t\mathbf1_{W(t)}\ge t$ on $W(t)$, by enlarging a witnessing halfspace to mass $t$ (or trivially for $t=1$). Apply the weighted estimate there. Also $R_{\lambda t}\mathbf1_{W(t)}\ge t$ on $W(\lambda t)$: use a witnessing halfspace, enlarging or shrinking to find mass $t$ in $W(t)$ sharing a halfspace of mass $\le\lambda t$ with the given point. Apply the unweighted estimate. In particular $w(t)\lesssim t^{2\alpha}$ for $t\le1$.

## 4. Tuples and insertions

The tuple estimates also follow directly from the equal-mass family form of [Pafis, Theorem 1.4](https://arxiv.org/pdf/2611.29013#page=4), by covering the halfspaces by sets of mass $O(t)$ and summing their $q$-fold product masses. The tilted-tuple argument is given for completeness; the stochastic fluctuation theorem, not the standalone tuple bound, is the claimed advance.

For fixed $q\ge1$, the $\nu^{\otimes q}$-mass of ordered tuples in a common halfspace of mass $\le t$ is at most $C_{d,q} t^{q-1} w(t)$. If the halfspace is also required to contain a fixed $x$, the bound is
$$
 C_{d,q} t^{q-1} V_t(x).
 \tag{6}
$$
For $q=1$ these are immediate. For $q>1$ consider points $y_i\in S_{k_i}$, $1\le i\le q$. Write $h=\min k_i$, choose a minimizing index $b$, and take weights
$$
 \lambda_i=\frac1{2q(1+k_i-h)}
$$
with the remaining mass needed to reach one added to $\lambda_b$. Write $z=\sum_i\lambda_i y_i$. We have $\lambda_b\ge1/2$ and $\sum_i\lambda_i(k_i-h)\le1/2$, so
$$
 z,\quad z\pm \tfrac12\lambda_i(y_i-y_b)\in K_{h+1}\qquad (i\ne b).
$$
Indeed either perturbation keeps convex coefficients with level cost at most $h+1$. If the tuple qualifies, $z$ also lies in the common halfspace; hence $|M_z^{K_{h+1}}|\le2e^{h+1}t/M$ by central symmetry. The variables $z,(y_i-y_b)_{i\ne b}$ have change-of-variables determinant of modulus one. At fixed $z$, each difference lies in $(2/\lambda_i)(M_z^{K_{h+1}}-z)$. Their combined integration costs at most
$$
 C_{d,q}(e^h t/M)^{q-1}\prod_{i\ne b}(1+k_i-h)^d .
$$
The density product is bounded by $M^q\exp(q-\sum_i k_i)$. Summing over $b$ and the gaps $k_i-h$ absorbs all polynomial factors by exponential decay. The remaining measure for $z$ is bounded by
$$
 C_{d,q}t^{q-1} M \sum_{h\ge1} e^{-h}\mathbf1_{K_{h+1}}(z)\,dz
 \ \le\ C'_{d,q}t^{q-1}\nu(dz).
$$
Integrate over $W(t)$, or over $B_t(x)$ in the fixed-point case. This proves (6).

For the Poisson model let $D_x$ denote an add-one difference, keeping the parameter $n$ fixed. Write $F$ for any coordinate of $X$. Given an insertion $x$, let $H_j(x)$ count visible facets with exterior halfspace probability in $(t_j/2,t_j]$, $t_j=2^j/n$, $j\ge0$, grouping all probabilities $\le1/n$ in $H_0$. Visibility means that $x$ lies strictly on the exterior side of the facet. On full-dimensional configurations in general position,
$$
 |D_xF|\lesssim\sum_{j\ge0}(1+nt_j)H_j(x)
 \tag{7}
$$
by the argument of R191 §5: the added volume consists of pyramids over visible facets in their exterior halfspaces, lost faces lie on visible facets, and each new facet joins the insertion to an old ridge bordering a visible facet. This uses only simpliciality and applies to added $\nu$-mass as well.

For $t=t_j$, conditional on a count $N$ between $n/2$ and $2n$, the ordered-pair expansion gives
$$
 \mathbb E[H_j(x)^2\mid N]\lesssim (1+nt)^{2d}e^{-cnt}
     \left((V_t(x)/t)^2+V_t(x)/t\right).
 \tag{8}
$$
For overlap $l<d$ there are $O(n^{2d-l})$ pairs of $d$-subsets. Apply (6) first to the first subset, then to the $d-l$ fresh points of the second, ignoring shared points in this test. These restrictions on disjoint groups cost $O(t^{2d-l-2}V_t(x)^2)$. On the diagonal $l=d$ the single restriction costs $O(t^{d-1}V_t(x))$. The unused points must miss the open exterior halfspaces, determined by the defining points and $x$. For $j\ge1$ one of these has probability $>t/2$, giving the exponential; for $j=0$ a constant absorbs it. This proves (8).

Integrating, using (3) and support on $W(t)$, and summing square roots with (5), gives
$$
 n\int\mathbb E|D_xF|^2\,d\nu(x)\lesssim m.
 \tag{9}
$$
The omitted count tails cost exponentially little, since $|F|\lesssim n+(1+N)^d$ almost surely and similarly after insertion. By the Poisson variance inequality this proves the Poisson upper covariance bound.

For localization set
$$
 L=C_0\log m,\quad \tau=L/n,\quad b=m^\xi,\qquad
 S=\{x\in W(\tau): V_\tau(x)\le b\tau\},
 \tag{10}
$$
where $C_0$ is sufficiently large and $0<\xi<\min(1,\alpha)/(100d)$ is fixed. We take $n$ large so $L\ge1$, using §2. Then for some $c_0>0$,
$$
 n\int_{S^c}\mathbb E|D_xF|^2\,d\nu(x)\lesssim m^{1-2c_0}.
 \tag{11}
$$
For $t_j\le\tau$ the visibility tests vanish off $W(\tau)$. On its bad part, $V_\tau/\tau>b$ and $V_{t_j}/t_j\le L V_\tau/\tau$. Thus the parenthesis in (8) integrates over $S^c$ to at most $C L^2 b^{-\eta}w(\tau)$ by (3). Since $w(\tau)\lesssim L^2m/n$, this saves a power of $m$ after summation as in (9). For $t_j>\tau$ the unrestricted bounds with the exponential tail give any fixed power saving by taking $C_0$ large. Count tails are again negligible.

## 5. Localizing the scores without a bounded support assumption

Fix $o$ as the center of the normalized ball of (2) for the whole probability law, in original coordinates. In both models $\Pr(o\notin\operatorname{int}P)\le Ce^{-cn}$: it suffices to hit small fixed balls about the vertices of a simplex surrounding zero inside the normalized ball.

Use the facet scores of U §4, taking the side avoiding $o$ as exterior. For each unordered $d$-tuple whose exterior halfspace is empty of other points, the missing-probability score is $n$ times the $\nu$-mass of the cone of rays from $o$ through the simplex beyond its plane. The score is bounded by $n$ times the exterior mass and, when $o\in\operatorname{int}P$, these scores sum to the desired entry by radial decomposition. For face counts choose a fixed generic objective $c$ and write $v_1,\ldots,v_d$ for the tuple relative to $o$. Define $u_j$ by $v_k\cdot u_j=-\mathbf1_{\{j=k\}}$. The score for $f_i$ counts subsets $I$ of size $i+1$ with $c\cdot u_j<0$ for every $j\notin I$. In the polar polytope the tuple gives a vertex, and these $u_j$ for $j\notin I$ generate the feasible cone there of the face dual to $I$. Thus the score assigns each face to the unique maximizing vertex of its polar face. Ties can be avoided almost surely by a fixed objective by Fubini. Ignore degenerate tuples, a null event. These scores depend only on the tuple once emptiness is known.

Write $F_0$ for the sum for a coordinate restricted to exterior masses $\le\tau$. In both models
$$
 \|F-F_0\|_2\lesssim m^{-2}.
 \tag{12}
$$
To verify this, group the omitted tuples at $t=2^j\tau$, $j\ge1$, in $(t/2,t]$. For the number of such empty tuples the conditional second-moment estimate, $n/2\le N\le2n$, is
$$
 C e^{-cnt}\left[
 \sum_{l=0}^{d-1}n^{2d-l}t^{2d-l-2}w(t)^2
       +n^d t^{d-1}w(t)\right].
$$
This follows just as in (8) using the unrestricted tuple bound. The square root is $\lesssim m(1+nt)^C e^{-c'nt}$ by (5). Multiply by the score bound $C(1+nt)$ and sum, taking $C_0$ large. On exceptional count or interior events polynomial bounds in $n,N$ for both the full statistic and the scores make the $L^2$ error negligible. This proves (12). Importantly $F_0$ depends only on points in $W(\tau)$, including all emptiness tests.

In the Poisson model $\mathcal P$, let $G$ be the vector of conditional expectations of the truncated scores given the restriction of $\mathcal P$ to $S$. Use the version that integrates out the remaining independent Poisson input; these same functions can later be evaluated on fixed-size samples. Conditional Poisson variance on $S^c$ applied to the **original** coordinates, then (11), (12) and contraction of conditional expectation, give
$$
 \|X-G\|_2\lesssim \sqrt m\,m^{-c_0},
 \tag{13}
$$
decreasing $c_0$ if necessary. We record that $G$ has differences satisfying, for all fixed $k\ge1$,
$$
 \begin{aligned}
 \|D_xG\|_k&\lesssim_k A\,\mathbf1_S(x),\\
 \|D_zD_xG\|_k&\lesssim_k A\,\mathbf1_S(z)\mathbf1_S(x) R_\tau(x,z),
 \qquad A=(1+L)^{d+1} b^d .
 \end{aligned}
 \tag{14}
$$
The bounds hold off $\nu$-null sets of deterministic insertions. Before conditioning, every changed truncated tuple either contains $x$ or is invalidated by $x$ in its empty exterior halfspace. Its defining points and all points relevant to its emptiness test lie in $B_\tau(x)$. In particular the difference is unchanged by an additional $z\notin B_\tau(x)$. Its absolute value, with or without one extra point, is bounded by $C(1+L)(2+\mathcal P(B_\tau(x)))^d$. For $x\in S$ the count has mean $\le Lb$. Conditional expectation commutes with the deterministic insertions in $S$ by its chosen version and has no dependence on insertions outside $S$. Jensen gives (14).

## 6. Smooth comparison, including transfer

Write $\lambda=n\nu$. A convenient Poisson identity uses two copies $\mathcal P^1,\mathcal P^2$ sharing an intensity $v\lambda$ process, with independent private parts at intensity $(1-v)\lambda$. For functionals here,
$$
 \operatorname{Cov}(F,H)=
 \int\!\int_0^1 \mathbb E[D_xF(\mathcal P^1)D_xH(\mathcal P^2)]\,dv\,\lambda(dx).
 \tag{15}
$$
Differentiate the expected product in the common fraction: a shared insertion contributes the simultaneous change, and the two private derivatives cancel the one-sided increments. Integrate between independent and identical copies. All finite-intensity series allow differentiation by polynomial growth. Cauchy–Schwarz gives the variance inequality used above, also on restrictions after fixing the other points.

Set $T=(G-\mathbb E G)/\sqrt m$ in the Poisson law and $M_T=\operatorname{Cov} T$. Define the random matrix
$$
 K=\int\!\int_0^1
       \mathbb E[D_xT(\mathcal P^1)\otimes D_xT(\mathcal P^2)\mid\mathcal P^2]
       \,dv\,\lambda(dx).
$$
Then $\mathbb E K=M_T$. In the conditional version keep each point of the second copy independently with probability $v$ and add independent intensity $(1-v)\lambda$ to form the first. On inserting $z$ in the second, use the same construction, retaining the new point with probability $v$ in the first. Expanding the difference of the product, the changed factors have a second difference in (14); an unchanged or post-insertion first difference is bounded using both lines of (14). Jensen, Hölder with fourth moments and the integral triangle inequality give
$$
 \|D_z K\|_2\lesssim (A^2/m)\mathbf1_S(z)\,n V_\tau(z).
$$
Consequently by (3), (5) and (15),
$$
 \mathbb E|K-M_T|^2\lesssim A^4 m^{-2} n^3\tau^2 w(\tau)
 \lesssim A^4 L^4/m.
 \tag{16}
$$
Thus there is no need for a dependency graph with bounded geometric overlap at the tails of the density.

For a $C_b^3$ test $h$ and $Z_T\sim N(0,M_T)$ use the Ornstein–Uhlenbeck solution
$$
 u(y)=-\int_0^\infty
  [\mathbb E h(e^{-s}y+\sqrt{1-e^{-2s}}Z_T)-\mathbb E h(Z_T)]\,ds.
$$
It satisfies $M_T:\nabla^2u-y\cdot\nabla u=h-\mathbb E h(Z_T)$ by differentiation and Gaussian integration by parts, also for singular $M_T$. Derivatives through order three, starting at one, are bounded by the corresponding test bounds divided by the order. Apply (15) to the coordinates of $T,\nabla u(T)$ and expand the latter differences to first order. The leading term for $\mathbb E T\cdot\nabla u(T)$ is $\mathbb E[K:\nabla^2 u(T)]$; the remainder has bound
$$
 C\|h\|_{C_b^3}\lambda(S)(A/\sqrt m)^3
 \lesssim \|h\|_{C_b^3} L^2 A^3/\sqrt m
$$
by (14). Together with (16) this gives a smooth Gaussian comparison at a negative power of $m$, by (10). The replacement of $G$ by $X$ costs $O(m^{-c_0})$ in normalized $L^2$ by (13), and also in normalized covariance by (9). Gaussian smooth expectations change by at most $C\|\nabla^2 h\|_\infty$ times the change of covariance, by interpolation, Gaussian integration by parts and adding a vanishing positive diagonal if needed.

We give the fixed-size step explicitly. First,
$$
 \|T\|_4\lesssim (1+L) A .
 \tag{17}
$$
For a centered scalar coordinate $Y$ of $T$, apply (15) to $Y,Y^3$. Hölder and $|(y+u)^3-y^3|\le C |u|(y^2+u^2)$ give
$\|Y\|_4^4\lesssim \lambda(S)[(A/\sqrt m)^2\|Y\|_4^2+(A/\sqrt m)^4]$.
Use $\lambda(S)\lesssim L^2m$ to obtain (17).

On $W(\tau)$, the likelihood ratio for the fixed-size process against the Poisson one, as a function of the retained count $q$, is
$$
 D(q)=\frac{\Pr\{\operatorname{Pois}(n(1-p))=n-q\}}
               {\Pr\{\operatorname{Pois}(n)=n\}},
 \qquad p=w(\tau)\lesssim (L/n)^{2\alpha}
$$
with zero numerator for $q>n$. Stirling at the mode gives $\sup D\le1+C(p+1/n)$, hence $\|D-1\|_{2,\rm Pois}\le C\sqrt{p+1/n}$ since $\mathbb E D=1$. Keep Poisson centering in $T$ for this comparison. The change in smooth bounded test expectations is at most $C\|h\|_\infty\sqrt{p+1/n}$; its first and second moments change by at most $C(1+L)^2 A^2\sqrt{p+1/n}$ by (17). These are bounded by negative powers of $m$ since $m\le n$ and $\xi$ is as in (10). Also (13) transfers by first replacing each $F$ by $F_0$ via (12) in **both** models, then using bounded $D$ for the truncated difference. Recentering and replacing covariances as above, we have the upper covariance bound in both models and, for some $\gamma>0$,
$$
 \left|\mathbb E h((X-\mu)/\sqrt m)-\mathbb E h((Z-\mu)/\sqrt m)\right|
 \le C m^{-\gamma}\|h\|_{C_b^3}.
 \tag{18}
$$

## 7. Many isolated sites for a log-concave measure

Here $t=1/n$. We need the following replacement for the interior controls of a bounded container. Call $x\in W(t)$ eligible if
$$
 \int_{B_t(x)} V_t(y)\,\nu(dy)\le C_1 t^2 .
$$
By symmetry the integral of the left side over $x$ equals $\int V_t^2\,d\nu\lesssim t^2 w(t)$ by (3). With $C_1$ large the eligible set has mass at least $w(t)/2$.

For each eligible point we may choose a halfspace $H$ of mass $t$ containing it. Normalize **the restriction of $\nu$ to $H$** by (2), using affine coordinates $(u,z)\in\mathbb R^{d-1}\times\mathbb R$ in which $H=\{z\ge-h\}$, $h\ge1$. In the unit ball the transformed whole density $\psi$ is comparable to $t$ and its log is uniformly Lipschitz on the half ball. Write $D_s$ for the ball of radius $s$ in these coordinates, viewed as a site in the original space. Thus $D_1\subset H\subset B_t(x)$.

Fix a large dimensional constant $R_0>1$, then choose $\kappa>0$ with $\kappa R_0<1/4$ and $\kappa<1/2$. Define an exclusion region by a finite union of tilted halfspaces
$$
 A=\bigcup_{j=1}^{d-1}\bigcup_{\pm}\{z\pm\kappa u_j\ge-1/4\}.
$$
Every halfspace in the union contains $D_{1/8}$. Moreover
$$
 \nu(A)\le Ct,\qquad y=(u,z)\notin A\ \Longrightarrow\ z<-1/4,\quad |y|\le C|z|.
 \tag{19}
$$
The second assertion follows from the signed coordinate inequalities. Inside radius $R_0$, $A$ is contained in $H$. For $y\in A$ of larger radius, $y'=R_0 y/|y|$ belongs to $A\cap H$. By (2) for the restriction, $\psi(y')/\psi(0)\le e^{-cR_0}$ on choosing $R_0$ large. Log-concavity of the whole density along the ray yields $\psi(y)\le Ct e^{-c|y|}$. This proves the first assertion, including points arbitrarily far from the site.

We may retain $\asymp m$ sites such that the $D_{1/8}$ balls in their own affine charts are pairwise disjoint. Choose greedily while possible. At each step with chosen center label $x$, every new candidate $x'$ whose smaller ball meets this chosen ball has a halfspace $H'$ cutting the chosen $D_{1/4}$ in mass at least $ct$. Indeed the intersection supplies a point of $H'$ in $D_{1/8}$, and (2) bounds the density below in $D_{1/4}$. As $x'\in H'$ this implies
$$
 \nu(B_t(x')\cap D_{1/4})\ge ct .
$$
The set of $x'$ with this property has mass at most $Ct$, by integrating in $x'$ and using eligibility of $x$ and $D_{1/4}\subset B_t(x)$. Thus at least $cm$ choices are possible. There are at most $Cm$, since the disjoint balls each have mass $\gtrsim t$ and lie in $W(t)$. This argument only uses measurable bounding sets for the discarded candidates and does not need a measurable choice of charts.

Next thin so that, writing indices for the retained sites,
$$
 A_i\cap D_{1/16,j}=\varnothing\qquad(i\ne j).
 \tag{20}
$$
Indeed if $A_i$ meets $D_{1/16,j}$ then one constituent halfspace cuts the disjoint larger ball $D_{1/8,j}$ in mass $\gtrsim t$, now in the $j$th chart. By (19) the directed graph of such incidences has bounded outdegree. Every induced undirected graph therefore has bounded average degree, so deleting a vertex of bounded degree and its neighbors successively yields an independent subfamily of size $\gtrsim m$. Finally
$$
 \int\Big(\sum_i\mathbf1_{A_i}\Big)^2\,d\nu\lesssim m/n.
 \tag{21}
$$
In fact every $y\in A_i$ shares a halfspace of mass $\le Ct$ with **all** of $D_{1/8,i}$. The multiplicity is at most $C V_{Ct}(y)/t$ by disjointness; apply (3) and (5).

## 8. Independent smoothing increments, including the weighted volume

We adapt M §§2–3, explaining the density issue. In each local chart take a fixed regular horizontal $(d-1)$-simplex $W$ centered at zero in $z=0$, small enough to fit strictly in $D_{1/16}$. Take small open boxes at its vertices and a small open cylinder $B$ above the wall in the same ball. For any representatives from the wall boxes let $W'$ be their simplex. We require that every segment from a point of $B$ to a point outside $A$ cross the relative interior of $W'$. For the unperturbed wall, all points with $|u|<\rho$, $0<z<\rho$ have this property when $\rho$ is sufficiently small: the crossing has horizontal norm at most $(1+C)\rho$ by (19). Choose $B$ compactly contained in this open region. For a sufficiently small perturbation the wall has plane $z=l(u)$ with arbitrarily small affine coefficients. At an outside point $z-l(u)\le-c|z|$ by (19), whereas on $B$ the positive excess is at most $2\rho$. The same crossing bound with a fixed larger constant gives the conclusion by the projected inradius. All boxes and prototypes below can be shrunk together about zero, and the wall boxes further shrunk afterwards.

A site is active when its restriction to $A_i$ consists of one point per wall box and $r+1$ points in $B_i$, and nothing else. Reveal the sample outside all $B_i$ and the counts in them. By (20) activity is known. Reveal also the contents of inactive $B_i$. The active hidden samples remain independent, each with $r+1$ observations of the conditional law on $B_i$, in both models.

Every such fixed box has mass comparable to $1/n$, so under the Poisson law activity has probability bounded below. The number $H_*$ of active sites satisfies
$$
 \Pr(H_*<c m)\lesssim m^{-1}.
 \tag{22}
$$
Indeed the absolute covariance of two activity indicators is at most $2n\nu(A_i\cap A_j)$: resample the common restriction independently for one of them, and bound the chance that either common restriction is nonempty. Equation (21) therefore gives variance $O(m)$. Chebyshev gives (22) for Poisson; the likelihood ratio of §6 on $W(Ct)$ transfers it to fixed size since all $A_i$ lie in this wet part.

When $H_*\ge2$, remove all active hidden samples. Each active wall is a supporting facet, with the other wall sites ensuring full dimension. When reinserting the hidden points of one active site, the resulting hull is exactly the union of the previous hull and the patch $Q$ spanned by this wall and the hidden points, with common part the wall. Indeed segments between hidden and outside observations cross the relative interior of the wall. This extends to convex combinations: the crossing of a segment joining two convex combinations on opposite sides is a convex combination of the pairwise crossings, with weights proportional to the products of the coefficients times the sum of the two endpoint distances to the plane. Wall points can be mixed in separately. Thus the union is convex. By general position the boundaries glue along the wall deleting its facet but retaining its proper faces; no facet mixes an outside vertex and a hidden one, since it would meet the relative interior of the wall, now interior to the union. These insertions work in any order by (20). As $r-1\le d-2$, the independent changes of $X$ are
$$
 \left(-n\int_Q\psi(y)\,dy,\quad
       \big(f_j(Q)-\tbinom d{j+1}\big)_{0\le j<r}\right)
 \tag{23}
$$
in the respective charts, with the remainder fixed by the revealed data.

We show a uniform minorization of each change by a positive constant times the product of a uniform distribution on an interval of fixed length $\ell>0$ (location may depend on the chart and wall) and the uniform distribution on
$$
 a_k=\left(\binom{d+1+k}{j+1}-\binom d{j+1}\right)_{0\le j<r},
 \qquad k=0,\ldots,r .
 \tag{24}
$$
For the ideal wall take cyclic $d$-polytopes with $d+1+k$ vertices, obtained as moment-curve hulls. They are in general position by Vandermonde, and every subset of at most $r$ vertices is a face by a nonnegative polynomial with double roots at those parameters. Put one facet on the wall by an affine transformation with all other vertices above it. The projective transformation
$(u,z)\mapsto(u/(1+Tz),z/(1+Tz))$
fixes the wall and preserves the face lattice, placing all other vertices in the small allowed region at large $T$. Scale heights down as needed to arrange one common positive coordinate volume $v_*$ for all prototypes. Add $r-k$ interior fillers near an upper vertex to make $r+1$ hidden points. One cylinder $B$ as above can include all these configurations. This gives precisely (24).

All types persist under sufficiently small perturbations of the vertices and fillers. Coordinate volume is smooth there by triangulation and has nonzero derivative in some hidden height for each prototype: scaling all hidden heights scales the volume while the ideal wall stays fixed. Choose for each type an interval for such a height whose endpoint volumes lie on opposite sides of $[v_*-2\delta,v_*+2\delta]$ for some common $\delta>0$. Shrink boxes for the other coordinates and for the wall to preserve these strict inequalities and the types throughout each product box.

Now apply an additional common homothety by a fixed small factor $\theta$ about zero to the prototypes, boxes, wall and cylinder. In these smaller regions $\psi(\theta y)/\psi(0)$ is uniformly as close to one as desired by the log Lipschitz bound following (2). Work in the original prototype coordinates for the following variation. For a patch $Q'$ in them, consider
$$
 J(Q')=\int_{Q'}\psi(\theta y)/\psi(0)\,dy .
$$
This uniformly differs from $|Q'|$ by less than $\delta$ for $\theta$ small, so the images of the chosen height intervals still cover $[v_*-\delta,v_*+\delta]$ for every type and each fixed choice of the other coordinates. Along each interval $J$ is uniformly Lipschitz. Indeed the hull changes in Hausdorff distance by at most the displacement; the symmetric difference has volume at most a constant times this distance, by the parallel-volume bound for convex bodies in a fixed ball. Equivalently here each hull contains a uniformly sized ball, so its outer parallel body of width $u$ lies in its dilation by $1+Cu$ about that ball's center. The density ratio is bounded above.

No differentiability of the density is needed: for any Borel subset of the common image interval the Lebesgue measure of its preimage is at least its measure divided by the Lipschitz constant, by the one-dimensional Lipschitz image bound. The conditional hidden density in the prototype coordinates is bounded below on the product boxes by (2), uniformly in the chart. Integrate over the other coordinates to obtain the desired common density lower bound for $J$ for each type. The first entry of (23) is $-n\theta^d\psi(0)J$, with the common scale bounded above and away from zero for fixed $\theta$ by (2). This proves the stated minorization after taking a subinterval of fixed length. The earlier crossing condition is preserved, taking wall perturbations small enough relative to the final wall size; all choices depend only on $d$.

The differences $a_k-a_{k-1}$ form a basis of $\mathbb Z^r$: the matrix of columns has entries $\binom{d+k}{j}$, $0\le j<r$, $1\le k\le r$, of determinant one by Vandermonde at consecutive integers and the leading coefficients $1/j!$. The product component has covariance bounded below by $c I$; the same holds under the minorization by total variance. Conditional independence in (23) and (22) prove the lower covariance bound of (1).

## 9. From smooth estimates to total variation

For completeness we recall the smoothing step of M §4. Use independent Bernoulli choices of common success probability $p_0>0$ in the minorization. By (22) and a binomial lower-tail bound, except with probability $O(1/m)$ at least $c m$ independent product increments are present. Condition on the choices and all residual terms. With $s$ successes the resulting sum is a translate of the sum of $s$ copies of the same product law.

Translating this sum by $(h,k)\in\mathbb R\times\mathbb Z^r$ costs at most $C(|h|+|k|)/\sqrt s$ in total variation. For the continuous part use the symmetric unimodal density of a sum of centered uniforms, with maximum $O(1/\sqrt s)$ by Fourier inversion and $\int|\sin u/u|^sdu\lesssim s^{-1/2}$ for $s\ge2$ (Gaussian comparison near zero, strict bound below one on compact sets away from zero, power tail). For a shift by $a_j-a_{j-1}$ reveal all outcomes except the choices between those two types. Their number is binomial with mean $2s/(r+1)$; given this number the choices are fair, and the translation cost is at most the largest fair-binomial atom. This averages to $O(1/\sqrt s)$ by Stirling and a lower-tail bound. Use the fixed integer basis to obtain every shift.

Add independent $U$ uniform on $\{0\}\times[-1/2,1/2]^r$. For the resulting piecewise constant densities in each count coordinate, a fractional translation by $h\in[0,1]$ costs $h$ times the cost for a unit translation, by integration over the cells. Consequently for $Y=(X+U-\mu)/\sqrt m$ and every real vector $v$,
$$
 d_{\rm TV}(\mathcal L(Y),\mathcal L(Y+v))\lesssim 1/m+|v|.
$$
The normalized Gaussian in (18) satisfies this without the $1/m$ term by the lower covariance bound. Convolve both laws with a smooth compactly supported probability density of scale $\epsilon$. The two smoothing errors total $O(1/m+\epsilon)$. Testing the smoothed laws against indicators costs at most $C\epsilon^{-3}(m^{-\gamma}+m^{-1/2})$ by (18), since the smoothed indicators have $C_b^3$ norm $O(\epsilon^{-3})$ and the extra $U$ is bounded. Take $\epsilon=m^{-\min(\gamma,1/2)/4}$, undo centering and scaling, and apply $R$. As $R(X+U)=X$ almost surely this proves (1).
