# A degree bound for invariant degenerate Herman rings

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r500.md). This is not peer review or formal verification.

Proposed proof, pending external review. [Proof and literature review](../../../review/reports/r500.md). The invariant and periodic assertions have different scopes.

## 1. Statements and background

Let $f$ be a rational map of degree $d\ge2$ on the Riemann sphere. Use the definition in [Eremenko, *Analytic invariant curves for rational functions*, November 22, 2025, Question 2 (Bergweiler)](https://www.math.purdue.edu/~eremenko/dvi/invariant.pdf#page=1): a Jordan curve in the Julia set, not a circle or a boundary component of a rotation domain, on which $f$ is conjugate to an irrational rotation. See also [Fei Yang, p. 2](https://arxiv.org/pdf/2207.06770#page=2) for the definition and his construction of smooth examples.

**Theorem A (invariant curves).** The number is at most $d-2$, even if circles satisfying the other conditions are counted. No smoothness is required.

There is also a periodic problem. A cycle of period $p$ consists of distinct Jordan curves $\Gamma_0,\ldots,\Gamma_{p-1}$ cyclically mapped onto one another, with first return conjugate to an irrational rotation. We again require them to lie in the Julia set and not to be boundary components of rotation domains. Circles are allowed. Distinct curves in any such collection are disjoint: a point in the intersection would have dense orbit in each under a common return power. Each transition is a homeomorphism, since the full return is.

Write $\delta(f)$ for the number of classes of **infinite critical forward orbits** under eventual intersection. Thus $\delta(f)\le 2d-2$.

**Theorem B (all periods together).** The number of **cycles** with rectifiable curves having a one-sided oriented unit tangent at every point is at most $\delta(f)$. In particular this applies to regular $C^1$ curves and to cycles containing an analytic Jordan curve. A one-sided tangent here means the limit of normalized forward chords with respect to an orientation transported around the cycle. It suffices to have such tangents for one consistent choice of orientations. No absence of critical points on the curves is required.

The periodic question in [Oberwolfach Report 54/2009, p. 2958, Problem 2](https://publications.mfo.de/bitstream/handle/mfo/3156/OWR_2009_54.pdf?isAllowed=y&sequence=1#page=32) mentions analytic curves, irrational rotation number for a return, and exclusion of the closure of a Herman ring. The literal formulation has no finite bound: for Diophantine $\alpha$, the quadratic polynomial $f(z)=e^{2\pi i\alpha}z+z^2$ has a local Siegel linearizer $\psi$, and the curves $\psi(\{|w|=r\})$ for all sufficiently small positive $r$ are distinct invariant analytic Jordan curves. There are no actual Herman rings in degree two by [Shishikura, Theorem 3](https://www.numdam.org/article/ASENS_1987_4_20_1_1_0.pdf#page=6). Theorem B uses the Julia-set and rotation-domain exclusions and counts cycles, not all members separately. In the analytic case irrational rotation number of a homeomorphic return gives conjugacy by Denjoy or by [Yoccoz's theorem, surveyed by de Faria and Guarino, Theorem 4.1](https://arxiv.org/pdf/2103.01153#page=12); critical points of an analytic circle homeomorphism are nonflat. An intermediate image is injectively real-analytically parametrized, possibly with isolated zero derivatives, hence has one-sided tangents by Taylor expansion.

The proof of A is elementary. B uses a measure of exponent $-1$ and the transfer of quadratic differentials. The precedents include [Goncharuk–Yampolsky on negative-exponent automorphic measures](https://arxiv.org/pdf/2404.03780#page=1), [Epstein on the Fatou–Shishikura inequality](https://arxiv.org/pdf/math/9902158) and [Levin, Lemma 2.1, on fixed Cauchy transforms](https://arxiv.org/pdf/2002.03430#page=3). We include the measure and fixed-point arguments for the exact classes needed here. These are counts of Julia curves, not of the ordinary Herman-ring cycles bounded by Shishikura. [Lim, *Rigidity of J-rotational rational maps and critical quasicircle maps*, Propositions 2.10–2.11](https://arxiv.org/html/2308.07217v4#S2.SS2) gives a structural trichotomy for Herman rotation numbers and a general postcritical-set containment statement. We do not assert that the bound in A is attained, or assert B for arbitrary nonsmooth Jordan curves of arbitrary periods.

## 2. Counting invariant curves

Take any finite nonempty family of $m$ such curves. Their complement has $m+1$ regions. For a region $U$, the number of preimages in $U$ of a point $y$ off the curves, with multiplicities, has the form
$$
 n_U(y)=k_U+\mathbf 1_U(y),\qquad k_U\ge0.
 \tag{1}
$$
Indeed the degree of $f$ on $U$ and the degree of the identity there have the same boundary jumps: on each boundary circle the two maps agree up to a homotopy in that circle, as both have degree one. Equivalently, double $\bar U$ with an oppositely oriented copy along the boundary using these homotopies in joining cylinders. The map given by $f$ on the first copy and identity on the second has degree $n_U(y)-\mathbf 1_U(y)$, independent of $y$. This works for Jordan boundaries by the Schoenflies theorem.

If $k_U=0$, then $f$ is a conformal automorphism of $U$ by (1) and openness. This is impossible. Here are details that also apply later to iterates. Send a point outside $\bar U$ to infinity. On a boundary component parametrized counterclockwise, the winding of $f(z)-z$ is one: homotope the subtracted $z$ through the bounded Jordan disk to a fixed interior point while $f(z)$ stays on the boundary. Thus if $b$ is the number of boundary components the number of fixed points in $U$, counted with multiplicity, is $2-b$ by the argument principle. The map has no pole on $\bar U$; for rough boundaries the same calculation uses topological degree. Consequently $b\le2$. On the disk or annulus model the automorphism is an irrational rotation up to conformal conjugacy, by the classification of their automorphisms and the given boundary action (Riemann maps for Jordan boundaries extend homeomorphically there). Hence $U$ is in the Fatou set and, since its boundary lies in the Julia set, is itself a rotation domain. Its boundary components were excluded.

Summing (1) gives
$$
 d=1+\sum_U k_U\ge1+(m+1).
$$
This proves Theorem A.

## 3. Inverse-weighted measures on a cycle

For Theorem B fix any finite nonempty collection of cycles. Let $K$ be their union. Use a plane coordinate in which $K$ is compact. On one cycle $X\subset K$ let $T=f|_X$, $D=|f'|$ and $\ell$ be total arclength measure on $X$. The map $T$ is minimal and uniquely ergodic; write $\lambda$ for its invariant probability. In fact $T$ is conjugate to the cyclic permutation of $p$ copies of the circle with an irrational rotation on the last transition. In particular distinct points stay separated under all integer iterates. We first show
$$
 \int_X\log D\,d\lambda=0,\qquad
 \lim_{n\to\infty}\frac1n\log\max_X |(f^n)'|=0.
 \tag{2}
$$

The second expression has upper limit at most the first integral: truncate $\log D$ from below, use uniform ergodic averages for continuous functions, then decrease the truncation level to $-\infty$. The lower limit is nonnegative since $\int_X |(f^n)'|\,d\ell=\ell(X)$ by arclength change of variables. Thus the integral is finite and nonnegative.

For clarity, a positive integral would give uniformly contracting backward branches at a typical point, as follows. Write $x_j=T^{-j}x$, $d_j=D(x_j)$, $P_n=\prod_{j=1}^n d_j$. If the integral were positive, for some $a>0$ and a typical $x$ we would have
$$
 P_n\ge c e^{an},\qquad d_n\ge c e^{-an/4}
$$
with a constant $c>0$. These follow from the ergodic theorem and integrability of $\log^-D$ (or subtract consecutive asymptotics for $\log P_n$). For a fixed small $\eta>0$ with $\log(1+\eta)<a/4$, there is a constant $c_0>0$ such that the inverse sending $x_{j-1}$ to $x_j$ exists on the disk of radius $c_0d_j^2$ about $x_{j-1}$ and has derivative bounded by $(1+\eta)/d_j$. Indeed bound $f''$ on a fixed collar of $X$ and use a disk of radius $\epsilon d_j$ at $x_j$, where the derivative differs from $f'(x_j)$ by an arbitrarily small relative amount; the image contains the required disk by the boundary estimate. These inverses compose on a single sufficiently small disk of radius $r$ about $x$, because $r(1+\eta)^{j-1}/P_{j-1}\le c_0d_j^2$ for every $j$ (put $P_0=1$). The images shrink to a point in diameter. On a connected subarc through $x$ inside the disk, the inverse branches agree with the given inverse homeomorphisms, by continuation along the arc, contradicting separation under $T^{-n}$. This proves (2).

Define the positive operator on measures
$$
 L\mu=(T^{-1})_*\big((D\circ T^{-1})\mu\big).
$$
It is weakly continuous and $L^n\ell=|(f^n)'|^2\ell$. Thus $b_n=\|L^n\ell\|$ is at least $\ell(X)$ by Cauchy–Schwarz, and has subexponential growth by (2). Along a subsequence $b_N/\sum_{n<N}b_n\to0$, since otherwise those sums would grow exponentially. A weak limit of $\sum_{n<N}L^n\ell/\sum_{n<N}b_n$ along that subsequence is a probability $\mu$ with $L\mu=\mu$. Its support is all of $X$: the support is forward invariant by this equality and $T$ is minimal.

Let $\tau(x)$ denote the unit tangent specified in Theorem B, with transported orientation. It is Borel by its chord definition. Set $\nu=\bar\tau\mu$. The equality for $\mu$ implies that $\mu$ gives no mass to $D=0$ and
$$
 \int_{D>0}\frac{1}{D}\,d\mu\le1,\qquad
 f_*(\nu/f')=\nu\quad\text{off the critical values.}
 \tag{3}
$$
Indeed $T_*(\mu/D)$, omitting $D=0$, is the restriction of $\mu$ to the image of $D>0$. Use $\tau(Tx)=f'(x)\tau(x)/D(x)$ there for the phase. We allow a discrepancy on critical values. The total variation of $\nu$ has full support on $X$.

## 4. A dimension count

Let $V$ be the set of critical values. Choose a repelling periodic orbit $P_*$ of at least three points and let
$$
 P=P_*\cup\bigcup_{j=0}^{n-1} f^j(V),\qquad P'=P\cup f(P)\cup V.
$$
Such repelling cycles exist by the classical density theorem. For sufficiently large finite $n$,
$$
 |P'|-|P|=\delta(f).
 \tag{4}
$$
Indeed finite orbits eventually add nothing, and among finitely many starting points with a common infinite tail just the furthest advanced contributes one new point per further step. Choose the coordinate above to avoid $P'$ as well as $K$ at infinity.

For a complex measure $\xi$ in the span of the measures $\nu$ from §3, one per cycle, and the point masses on $P$, impose the three moment conditions $\int t^j d\xi(t)=0$ for $j=0,1,2$. This gives integrable quadratic differentials
$$
 q(z)\,dz^2=\left(\int\frac{d\xi(t)}{z-t}\right)dz^2.
$$
Indeed the kernel is locally integrable, and $q(z)=O(|z|^{-4})$ at infinity. The map is injective by $\bar\partial q=\pi\xi$ in distributions. The original measures are linearly independent by disjoint cycles and full total-variation support. Thus with $k$ cycles we have dimension at least $k+|P|-3$.

The usual transfer of quadratic differentials is
$$
 f_* q(z)=\sum_{f(w)=z}\frac{q(w)}{(f'(w))^2}
$$
in local coordinates at regular values. It contracts the $L^1$ norm by change of variables. Now $f_*q-q$ is holomorphic off $P'$: in an inverse-branch chart the measures of the $\bar\partial$ derivatives transform by $\xi\mapsto f_*(\xi/f')$, so use (3). This transformation follows directly by a distributional change of variables, or first for smooth densities and then by local approximation. Since $f_*q-q$ is integrable, it is meromorphic with at most simple poles on $P'$, a space of dimension $|P'|-3$ on the sphere.

If $k>\delta(f)$, (4) would give a **nonzero** differential with $f_*q=q$. We rule this out next.

## 5. Excluding a fixed differential

Equality in the triangle inequality implies that the contributions to $f_*q$ are nonnegative multiples of the same complex number almost everywhere. This holds also for every iterate. Hence the finite measure $|q|\,dA$ is invariant. If all cycle coefficients in $\xi$ were zero, $q$ would be meromorphic on the sphere and $(f^*q)/q$ would be a positive real constant by meromorphicity and equality in the triangle inequality. Integration gives $f^*q=dq$. This contradicts (2) on any of the cycles: choose a point where $q$ is finite and nonzero and returns arbitrarily close to itself; the derivative along such returns would grow as $d^{n/2}$ up to bounded factors.

Suppose then that some cycle coefficient is nonzero. There is a complementary component $U$ of $K$ on which $q$ is not identically zero, since $K$ has area zero. Such a $U$ meets the Julia set. Otherwise it is a Fatou component (its boundary lies in the Julia set), and is periodic by recurrence for the invariant finite measure $|q|\,dA$. Take an iterate fixing $U$ and all the curves. All preimages counted in $U$ have targets in $U$, so (1) for this iterate gives $k_U=0$, already excluded in §2.

Choose a curve $\Gamma$ in a cycle with nonzero coefficient. Some iterate $F=f^N$, with $N$ a multiple of all periods, has an inverse branch on a small neighborhood $W$ of a subarc of $\Gamma$ taking it into $U$ with nonvanishing holomorphic contribution
$$
 B=(F^{-1})^*q\quad\text{on }W.
$$
Indeed by Montel's theorem the images of $U$ under the multiples of the common period omit at most two points in union. Avoid the countably many forward images of critical points and of zeros and poles of $q$ in $U$. Shrink $W$ to a Jordan chart cut into two connected sides by $\Gamma$, meeting no other curve or point of $P$.

On the two sides $q=c_+B$ and $q=c_-B$ respectively, with constants $c_\pm\ge1$: this follows from equality in the triangle inequality for $F_*q$ and holomorphicity. They must differ, since otherwise $\bar\partial q=0$ on $W$ (the curve has area zero), contrary to full support in (3).

Choose $x$ on the subarc and a return $y=F^j(x)$ to the same subarc, $j\ge1$, avoiding forward images of critical points and $P$. This is possible by irrational rotation and exclusion of a countable set. Of all inverse branches of $F^j$ at $y$, only the one to $x$ lands in $K$. It preserves the two local sides, since the return preserves orientation on the curve. All others give contributions holomorphic across the target arc near $y$, with sum $A$. Writing $B_1$ for the pullback of $B$ by the branch to $x$, we obtain
$$
 c_+ B = c_+ B_1 + A,\qquad c_- B = c_- B_1 + A
$$
as holomorphic identities near $y$, by continuation from the respective sides. Thus $A=0$. But these other inverse branches include all the branches whose last forward $F$-step uses the branch supplying $B$. Their subtotal is $B$ by $(F^{j-1})_*q=q$, and they cannot cancel with any other terms by equality in the triangle inequality. This contradiction proves Theorem B.
