# The two-sided scaling profile of triangular percolation cluster numbers

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r404.md). This is not peer review or formal verification.

Research companion to [VOLUME](VOLUME.md), [FISHER](FISHER.md) and [SHORTCUTS](SHORTCUTS.md). We use the sharp critical normalizations of [ONE-ARM](../r398-triangular-one-arm/PROOF.md) and [four-arm normalization](FOUR-ARM.md). The latter **normalization** for four arms, not the dynamical content theorem, is needed here.

## 1. Statement

Consider independent site percolation on the unit triangular lattice at open probability $p$. Write $p_c=1/2$, $V$ for the number of sites in the open cluster of zero (zero if closed, allowing infinity), and
$$
 q_p(n)=\mathbb P_p(V=n),\qquad N_n(p)=q_p(n)/n,\qquad
 a=\frac5{48},\quad d=2-a=\frac{91}{48},\quad \zeta=\frac{a}{d}=\frac5{91},
 \quad \sigma=\frac{3}{4d}=\frac{36}{91}.
$$
Thus $N_n(p)$ is the expected number per site of open clusters of exactly $n$ sites.

**Theorem.** There is a continuous strictly positive function $F$ on $\mathbb R$, smooth off zero, with $F(0)=\zeta c_V$ in the normalization of VOLUME, such that
$$
        N_n(p)=n^{-187/91}\big\{F((p-p_c)n^\sigma)+o(1)\big\}.       \tag{1}
$$
The error inside braces tends to zero uniformly on $0\le p\le1$, even after multiplication by any fixed power of $1+|p-p_c|n^\sigma$. In particular (1) is a relative equivalent uniformly on compact scaling windows, not a relative estimate arbitrarily far out in the tails.

More generally with $\Delta$ the forward unit difference in $n$ **at fixed $p$**, for all fixed integers $j\ge0$,
$$
 n^{1+\zeta+j}\Delta^j q_p(n)=F_j((p-p_c)n^\sigma)+o(1)              \tag{2}
$$
with the same uniform weighted error. The functions $F_j$ are continuous and rapidly decreasing in the sense of bounds by every inverse power. They are given by
$$
 F_j(x)=\left.\partial_v^j\{v^{-1-\zeta}F(xv^\sigma)\}\right|_{v=1},
        \qquad F_0=F .                                             \tag{3}
$$

The original leading form is [Stauffer, *Scaling theory of percolation clusters*, §3.1, equation (15) (1979)](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=21), attributed there to his 1975 paper; we do not claim the accompanying analyticity assumption. For the exponents and the distinction between universal and lattice-dependent normalizations, compare [Ziff, *Correction-to-scaling exponent for two-dimensional percolation*, (1)](https://arxiv.org/pdf/1101.0807#page=1). This result concerns the leading scaling form on this lattice. We do not infer universality across lattices, smoothness through zero as a function of $p$, a correction exponent, or a formula for the far-tail asymptotic. The profile is characterized by truncated spatial moments below.

## 2. Near-critical inputs

In §§2–5 put
$$
             p=p_R=p_c+\lambda_R R^{-3/4},\qquad
             \lambda_R\to\lambda\in\mathbb R,\quad |\lambda_R|\le\Lambda,
                    \qquad R\to\infty
$$
with $R$ real. Use Euclidean disks in the spatial convergence argument. For Fourier estimates use as before boxes in the maximum norm in the lattice basis $1,e^{i\pi/3}$. Constant-factor changes in shape for bounds are harmless.

For reference see [van den Berg–Kiss–Nolin (VBKN), §§2.2–2.6](https://arxiv.org/pdf/1512.05335#page=8), especially (2.4), (2.5), (2.10), (2.17), Proposition 2.8 and Lemmas 2.9, 2.14–2.15. In particular near-critical precise ratios for single-source arms and the percolation function relative to arm probabilities are prior work. Denote by $L(p)$ the characteristic length, infinite at $p_c$. We use:

* $L(p)\asymp |p-p_c|^{-4/3}$ as $p\to p_c$, by (2.17) there and the sharp four-arm estimate of [Du–Gao–Li–Zhuang, Theorems 1.2–1.3](https://arxiv.org/pdf/2205.15901#page=3), with the shape adjustment in [four-arm normalization](FOUR-ARM.md) (or just comparison). In particular $L(p_R)\gtrsim_\Lambda R$.
* RSW for both colors and comparability to critical arm probabilities on scales up to any fixed multiple of $R$, with constants depending on that multiple and $\Lambda$. For RSW extend from scales below $L$ by gluing a bounded number of crossings. We use one-arm bounds $\asymp (u/v)^a$, alternating four-arm bounds $\asymp(u/v)^{5/4}$, polychromatic three-arm upper bound $C(u/v)^{1/2}$, and polychromatic six-arm upper bound $C(u/v)^{2+\beta}$ with some $\beta>0$, for $1\le u\le v$ in this range. Use quasi-multiplicativity and the critical results above, [Nolin, Theorems 20 and 26](https://arxiv.org/pdf/0711.4948#page=33) (three-arm exponent $2/3$, six-arm exponent $35/12$), [VBKN, (2.10), Lemmas 2.5–2.7](https://arxiv.org/pdf/1512.05335#page=11). For a single open site to reach scale $v$ the cost is comparable to $v^{-a}$.
* Convergence in the plane quad-crossing space at mesh $h=1/R$ to a law depending only on $\lambda$. Indeed in [Garban–Pete–Schramm (GPS), Definition 1.2](https://arxiv.org/pdf/1305.5526#page=5), $r(h)=h^2/\alpha_4^h(h,1)\sim c_4^{-1}h^{3/4}$ by [four-arm normalization](FOUR-ARM.md). The parameter used by GPS is therefore
$$
      \frac{-\operatorname{sgn}(\lambda_R)\log(1-2|\lambda_R|h^{3/4})}
           {r(h)}\ \longrightarrow\ 2c_4\lambda .
$$
Use [GPS Theorems 9.4, 9.5 and Proposition 9.6](https://arxiv.org/pdf/1305.5526#page=52): the limiting trajectory is almost surely continuous at a prescribed parameter, so evaluation at parameters tending to it is allowed. Only convergence on bounded regions is needed. Thus for finitely many good disk radii the joint tests in SHORTCUTS apply, also for the varying parameters.

Here is a useful microscopic estimate with the precise source convention. For a marked point $z$ in rescaled units let $z_R$ be a site within bounded lattice distance of $Rz$. Let $A_b(z)$ be the event of an open path from $z_R$ reaching Euclidean distance $\ge bR$ from $Rz$, including its starting site. For fixed small $b>0$,
$$
      R^a\mathbb P_p(A_b(z))
            =c_* b^{-a}(1+O_\Lambda(b^{3/4})+o_R(1)),             \tag{4}
$$
where $c_*$ is the Euclidean constant of ONE-ARM. One can use small-scale arm stability as in VBKN Lemma 2.14. We detail the estimate to avoid any inner convention issue. It suffices by sandwiching to take a test of radius $D=bR+O(1)$ centered at the source. Its critical probability is $\sim c_*D^{-a}$. At any probability between $p_c$ and $p$ the expected number of pivotal sites is $\lesssim_\Lambda D^{3/4-a}$, whence (4) by Russo's formula.

For the pivotal bound, the source itself costs $O(D^{-a})$ by the arm from a neighbor. For another pivotal at radius comparable to $k$ there are two open arms along a successful path and two closed ones along a separator in the failed configuration, up to their respective endpoints. Indeed the outer boundary of the failed cluster of the source gives a circuit of its closed neighbors surrounding the source: follow the exterior interface of its hexagons and take a surrounding simple cycle of the neighboring sites. The successful simple path starts inside that circuit and can be extended **geometrically** to infinity without meeting any of these closed neighbors beyond its terminal site $y$. To see this even at a circular cutoff, put the source at zero, $e=y/|y|$ in Euclidean norm, and let $m_0$ be the maximum projection on $e$ of a lattice step. Every neighbor of the failed cluster has projection strictly below $D+m_0$, whereas the ray of lattice steps starting from $y$ in a maximizing direction has projection at least $D+m_0$ from its first new vertex on. Planarity therefore forces the circuit to use the pivotal.

In a dyadic bulk band $k\le |x|<2k$ with $2k\le D/2$ impose four arms to $k/8$, and disjoint one arms from the source to $k/4$ and from $4k$ to $D$ (trivial on an empty range). Its cost after summing is $\lesssim k^{3/4}D^{-a}$. In the remaining outer bands, radius $\asymp D$, separate by dyadic distance $l$ to the cutoff, floored at one. For each site we need a one arm from the source to a small multiple of $D$, four arms locally to scale $l$, and from there three polychromatic arms to scale $D$: one open arm toward the source and the two portions of the closed circuit, which surrounds the source. Use fixed-factor buffers to make the tests disjoint, with trivial bounds on short ranges. There are $O(Dl)$ sites and the resulting bound is
$$
             C Dl\,D^{-a}l^{-5/4}(l/D)^{1/2}.
$$
Both dyadic sums give the asserted pivotal estimate.

## 3. Spatial moments including the outer cutoff

Write $D_K$ for the closed Euclidean disk of radius $K$ centered at zero, in rescaled units. We may take $K$ in an unbounded set of full measure, depending only on the limiting parameter, such that for almost every $\delta<K$ the annulus test $(\delta,K)$ at zero is good in SHORTCUTS. We prove that for each positive integer $m$,
$$
 R^a\,\mathbb E_p[(V/R^d)^m;\ \neg A_K(0)]                        \tag{5}
$$
has a limit depending only on $K,\lambda,m$. Here and below restricting to an event excluding infinite clusters means integration just on that event.

First fix distinct rescaled points $z_0=0,z_1,\ldots,z_m$ in the interior of $D_K$, and sites $z_{i,R}$ approximating them as in (4), with $z_{0,R}=0$. Write $G$ for their membership in one open cluster and $H=G\cap\{\neg A_K(0)\}$. We show that
$$
                         R^{(m+1)a}\mathbb P_p(H)                   \tag{6}
$$
converges, independently of the bounded rounding errors and the approximating sequence with given limiting parameter. Choose $b$ arbitrarily small so the disks of radii $2b$ are disjoint and strictly inside $D_K$, and such that almost every $\nu<b$ is good for the annulus $(\nu,b)$ at each of the marked points. The event $H$ requires every $A_b(z_i)$, independent tests at these points. Condition on their intersection.

Take $\delta\ll b$ good for the annulus $(\delta,K)$ and the pair tests of radius $\delta$ between zero and each other point. Replace $G$ by the conjunction of these open pair connections, and $A_K(0)$ by the open $(\delta,K)$ annulus event at zero. Call the replacement for $H$ (including the negation) $H_\delta$. This costs at most $C_m(\delta/b)^\xi$ in conditional probability, for some $\xi>0$ and large $R$. Indeed except on that error each marked point has an open surrounding circuit in the annulus from $2\delta$ to $b/2$ by RSW at disjoint scales and Harris under the increasing conditioning. Each circuit joins the marked site to any path entering its inner disk from outside, and the reverse implications are immediate.

Now replace the conditioning by the simultaneous annular one arms $(\nu,b)$ for $\nu\ll\delta$ good at all points. This costs at most $C_m(\nu/\delta)^\xi$ in the conditional probability of $H_\delta$, decreasing $\xi$ if necessary. We give details of the coupling. Within each disjoint neighborhood the two laws require reach to distance $b$ either from a site or from the disk of radius $\nu$. Between radii $3\nu$ and $\delta/2$ use disjoint geometrically spaced blocks of fixed large ratio, from inside to outside.

In a block first look for the innermost open surrounding circuit $\Gamma$ in a wide search annulus between radii $u$ and $l/16$, where $l/u$ is a large fixed constant. Reveal the circuit and its interior, leaving its exterior unexamined. This is an inward-determined choice by the inner envelope property of surrounding circuits. On either conditioning the circuit must connect inward to the specified source. Its strict exterior has product law conditioned on reaching distance $b$ from that circuit. For the innermost circuit $\tau$ in the trial annulus $[l,2l]$, the conditional law on successful trial records (circuit identity only) dominates a fixed positive multiple of the subprobability
$$
        \frac{\mathbb P_p(\tau\text{ innermost in }[l,2l],\
                                    D_{u/2}(z_i)\leftrightarrow b)}
             {\mathbb P_p(D_{u/2}(z_i)\leftrightarrow b)}.
$$
Here $D_s(z_i)$ denotes the disk at that point, and reach to $b$ is measured from the same point. Indeed an unrestricted path from that disk to distance $b$ must hit $\Gamma$, and from its last contact gives the continuation in the exterior with $\Gamma$ forced open. This does not change the trial annulus. The conditioning probability from $\Gamma$ is at most the arm probability from $l/8$ to $b$, comparable to the denominator by fixed factors and quasi-multiplicativity. The subprobability has mass bounded below by Harris and RSW.

Whenever both searches succeed, couple trial identities using this common part. On agreement the exteriors can be identical, because both trial circuits already connect inward. On failure reveal only the remainder of that block and continue with correct conditional marginals; all records are inside the next block. The chance of more than a quarter of searches failing in either marginal is exponentially small in the number of blocks, by taking wide search annuli, using independence under product law and Harris under the increasing conditioning. On the complementary event, failure to agree requires at least half as many unsuccessful paired trials as blocks; this also has exponentially small probability by successive conditioning. This proves the asserted power error after coupling in each neighborhood. On successful coupling $H_\delta$ is identical: reroute any excursions into different interiors on the common open circuits, starting or ending on the circuit if the endpoint is hidden inside a $\delta$-disk. All the common circuits are strictly inside their respective $\delta$-disks. In particular a path passing a third marked point causes no difficulty.

Under the new conditioning the probability of $H_\delta$ converges by SHORTCUTS, and the conditioning probabilities are bounded below for the fixed scales by RSW. For fixed $b$, taking $\delta$ small and then $\nu$ sufficiently small therefore gives convergence of the original conditional probability, with limit depending only on the marked points, $K,b,\lambda$. To undo the conditioning, (4) gives a relative normalizer error $O_{m,\Lambda}(b^{3/4})+o_R(1)$ compared with $R^{-(m+1)a}(c_* b^{-a})^{m+1}$. This suffices even without taking a sharp near-critical arm limit for each fixed $b$. Indeed (6) is bounded independently of $b$ by the disjoint arm tests at a fixed fraction of the marked-point separations. Therefore the scaled expression with the critical normalizers is bounded as well, so its absolute error is $O_{m,\Lambda,z}(b^{3/4})+o_R(1)$. Letting $b$ tend to zero proves the claim.

Expand (5) over $m$ sites in $D_K$ and use (6) in the cell integration of VOLUME §1. The same pointwise majorant by a product of nearest-neighbor distances to power $-a$ holds by the near-critical estimates of §2 at scales up to $O(KR)$. The same integration, including coincidences of assigned sites, proves convergence in (5) and the bound
$$
                \text{(5)}\le C_{K,\Lambda}^{m}m! .                 \tag{7}
$$

## 4. Removing the spatial cutoff

For arbitrary $p$, let $T=|p-p_c|^{-4/3}$ with $T=\infty$ at criticality. Write $\rho$ for the maximum radius in the lattice basis norm as in FISHER, infinity for an infinite cluster. The following bounds hold with either radius convention:
$$
 \mathbb P_p(u\le\rho<\infty)\le
 \begin{cases}
 C u^{-a},&1\le u\le T,\\
 C T^{-a}e^{-c u/T},&u\ge T,\ T<\infty.
 \end{cases}                                                       \tag{8}
$$
The first is §2. Away from a neighborhood of $p_c$ constants for bounded scales are harmless. When $u\ge T$ the cost of the initial arm to $T/C$ is at most $C T^{-a}$. Use disjoint tests farther out. For $p<p_c$ a crossing at scale $u$ has probability $O(e^{-c u/T})$ by VBKN (2.5). More precisely a path to distance $u$ crosses one of boundedly many rectangles in the annulus from $u/4$ to $u$, whose sides are fixed fractions of $u$, and the short-direction bound applies. For $p>p_c$ a finite cluster reaching $u$ has an exterior circuit of closed neighbors enclosing it. Its maximum radius is at least $u$ by convexity of the ball. In one of the dyadic scales $w\ge u$ it has maximum radius between $w$ and $2w$, forcing a closed crossing in one of boundedly many rectangles of scale comparable to $w$ outside distance $w/4$. Indeed take a point of maximum radius and follow the circuit until leaving a neighborhood of diameter $w/4$ around it, which is necessary since the circuit surrounds zero. Use a finite grid of squares near the annulus, much smaller than $w/4$, to extract a short-direction rectangle crossing. Summing the same exponential bounds for the closed color proves (8); probabilities away from $p_c$ are bounded by comparison with a fixed subcritical color probability. In particular the left side of (8) is always at most $C u^{-a}$.

Consider the measures on $(0,\infty)$
$$
           \mu_R(dv)=R^a\,\mathbb P_p(V/R^d\in dv,\ V<\infty).
$$
Their restrictions by the event $\neg A_K(0)$, for good $K$, converge vaguely by (5)–(7). Indeed after weighting by $v$ they converge weakly by moments and a uniform exponential moment, as in VOLUME §2; divide by $v$ for tests of compact support away from zero. Removing that restriction costs at most $C K^{-a}$ in total mass, by (8), **without counting infinite clusters**. Thus $\mu_R$ converges vaguely to a locally finite measure $\mu_\lambda$ depending only on $\lambda$.

## 5. Local limits in the window

For dyadic $r\le R$ put $M=r^d$ and consider
$$
           q_{p,r}(n)=\mathbb P_p(V=n,\ r\le\rho<2r).
$$
The arguments of FISHER §§2–5 give, for fixed $j\ge0$ and any $D>0$,
$$
 |\Delta^j q_{p,r}(n)|\le C_{\Lambda,j,D}\,
       r^{-a} M^{-1-j}\min\{1,(M/n)^D\},\qquad n\ge1.              \tag{9}
$$
In fact all crossings and local arms there use scales $O(r)$, so RSW and the moment bounds are uniform by §2. The phase coupling and circuit resampling use product law and monotonicity at the given $p$, with the bounded-scale consecutive values still having probabilities bounded below for $p$ near $p_c$. The tail estimate in FISHER (9) uses only the upper bound of VOLUME (2) inside $B_{2r}$, which again holds as in §3. Thus the Fourier and interpolation constants are uniform.

For the **last** dyadic $r\le R$ replace the shell by $\{r\le\rho<\infty\}$. The same bound holds **without** the minimum factor. Indeed this event, including finiteness, is determined outside the finitely many withheld circuit interiors between layers $r/8$ and $7r/8$, by rerouting on the circuits. Its occurrence still requires reach to $r$; FISHER (4) used only this necessity. The exterior record can now include the whole rest of the plane. On the event the known exterior contribution is finite, so FISHER (3) and (8) still apply. No near-critical RSW at unbounded multiples of $R$ is needed.

For $n/R^d$ in a fixed compact subinterval of $(0,\infty)$, sum the smaller shells with $D>1+j+\zeta$ and add the last; radius zero contributes nothing there for large $R$. This gives
$$
            |\Delta^j q_p(n)|\lesssim R^{-a-d(1+j)} .              \tag{10}
$$
On the grid $v=n/R^d$, linearly interpolate $R^{a+d(1+j)}\Delta^j q_p(n)$ for all $j$. By (10) for successive orders these functions are locally bounded and equicontinuous. Along any subsequence, on further extraction they converge locally uniformly for all $j$. The zeroth limit is the density $f_\lambda$ of $\mu_\lambda$, by Riemann sums against continuous compactly supported tests. Each successive limit is the derivative in $v$ of the preceding one by summing first differences. Thus $f_\lambda$ is smooth in $v>0$, and uniqueness yields
$$
 R^{a+d(1+j)}\Delta^j q_p(\lfloor vR^d\rfloor)
                    \ \longrightarrow\ \partial_v^j f_\lambda(v)    \tag{11}
$$
locally uniformly there. The same proof works for every sequence $\lambda_R\to\lambda$. Consequently the limits are jointly continuous in $(\lambda,v)$ and convergence is uniform on compact parameter and volume ranges: to see continuity take a diagonal sequence approximating the limits at varying parameters by sufficiently fine meshes, then apply (11). Uniform convergence on compacta follows by subsequence extraction.

Taking $F_j(x)=\partial_v^j f_x(1)$ gives (2) on compact scaling windows by $R=n^{1/d}$. Applying that result for $j=0$ back in (11) at general $v$ gives
$$
                        f_x(v)=v^{-1-\zeta}F_0(xv^\sigma).
$$
This proves (3) with $F=F_0$ and smoothness off zero (vary $v$ with $x=1$ or $-1$). At $x=0$ use FISHER (2).

## 6. Uniform weighted control outside the window

For $p\ne p_c$ sufficiently close to $p_c$, take $R=T=|p-p_c|^{-4/3}$, so $|\lambda_R|=1$. We now recover (9) with its full minimum factor also on the last shell $r\asymp T$, for arbitrarily large $n$. Write $B_s$ for the lattice-basis box of radius $s$. For integer $k\ge1$ and $K\ge1$ one has
$$
 \mathbb E_p|\mathcal C\cap B_{KT}|^k\lesssim_k
                   T^{-a}K^{2k}T^{dk},                            \tag{12}
$$
where $\mathcal C$ is the open cluster of zero, possibly infinite. Indeed use the disjoint arms of VOLUME §1, truncating their radii at $T$; the integrand in coordinates scaled by $T$ is bounded by a constant times
$\prod_{i=0}^k(1\wedge\delta_i)^{-a}$ with $\delta_i$ distance to the nearest other point, including the anchor at zero. To check the dependence on $K$, in the graph integration in VOLUME each leaf or cyclic-vertex integral is at most $C K^2$ by local integrability and Cauchy–Schwarz. One can leave the anchor fixed by integrating its attached component toward it; alternatively, in the common-translation trick use a translation uniform on a disk of radius $K$, dividing out a factor $\pi K^2$. The latter gives $O_k(K^{2k})$ as desired.

For $n\ge T^d$ put $K=(n/T^d)^{1/4}$. By (8), (12) and Markov's inequality
$$
       \mathbb P_p(n\le V<\infty)
          \lesssim_k T^{-a}\{e^{-cK}+(T^d/n)^{k/2}\}.
$$
This supplies every required polynomial tail for the last shell. Apply the same discrete interpolation as FISHER (10)–(12), using the last-shell difference estimates of §5. Hence (9) holds in full for all shells with this terminal one.

It follows by summation that for every $j\ge0$ and $H>0$,
$$
      n^{1+\zeta+j}|\Delta^j q_p(n)|
                       \le C_{j,H}(1+|p-p_c|n^\sigma)^{-H},
                   \qquad n\ge2,\quad 0\le p\le1.                 \tag{13}
$$
Indeed when $n\le T^d$ use the same summation as FISHER, including at $p=p_c$. When $n\ge T^d$ one obtains a bound by $C_{j,D}(T^d/n)^{D-1-j-\zeta}$ for every $D>1+j+\zeta$, and $|p-p_c|n^\sigma=(n/T^d)^\sigma$. For $p$ bounded away from $p_c$ use (8) alone since a finite cluster of volume $n$ has radius $\gtrsim\sqrt n$ for large $n$.

Passing to the limit at each fixed argument gives rapid decay of $F_j$. This and (13), with an extra power to spare, extend the compact-window convergence (2) to the asserted weighted uniform convergence. It remains to show strict positivity.

## 7. Three uniform facts about one hidden circuit

We prove positivity by exposing an exterior skeleton, then adjusting the typical total of many **independent** interior contributions. Fix $x\in\mathbb R$; our aim is to prove $F(x)>0$ at volume $n=\lfloor R^d\rfloor$ for $p=p_c+xR^{-3/4}$. We will use an integer scale $l\to\infty$ with
$$
                           |p-p_c| l^{3/4}\le1.
$$
Throughout §§7–8 the constants in RSW, arm and moment bounds up to any fixed multiple of $l$ can therefore be taken absolute, independent of $x$. Use the maximum norm in lattice coordinates for the geometry.

Let $\Gamma$ be any surrounding simple circuit in $B_l\setminus B_{l/2-1}$ with all vertices of norm at least $l/2$. Force the circuit open and give its strict interior independent bits of parameter $p$. Write $X$ for the number of strictly interior sites connected to it and $Y=X/l^d$.

**(i) Arbitrarily large normalized mass.** For every fixed $B<\infty$,
$$
                         \mathbb P(Y\ge B)\ge c(B)>0               \tag{14}
$$
uniformly for all sufficiently large $l$. To see this take $m^2$ disjoint boxes of radius $t=\lfloor l/(100m)\rfloor$ on a square array of spacing $6t$ in $B_{l/10}$, with $m$ fixed as large as needed. In full-plane product percolation, in each box require a surrounding open circuit between radii $t/2$ and $t$, and at least $c_0 t^d$ sites of its central box of radius $t/20$ having open arms to distance $3t$ from themselves. These increasing events have probabilities bounded below, by RSW and the first and second moments in FISHER §3 at parameter $p$ as in §5 above. Require also crossings joining the centers' neighborhoods for each neighbor pair of boxes, from within radius $t/4$ of one center to within that of the next, so that the circuits are joined. Finally require an open crossing starting inside one such circuit and extending beyond $B_l$. These last events have RSW lower bounds depending at worst on $m$. Harris gives a positive lower bound depending only on $m$ for their intersection. All counted sites are then connected to $\Gamma$, by stopping the open paths at first contact. The count is at least $c_0 m^2 t^d\gtrsim m^{2-d}l^d$, proving (14).

**(ii) Uniform characteristic gap. (iii) Integrable envelope.** Write $\phi(u)=\mathbb E e^{iuY}$. For $|u|\le\pi l^d$,
$$
     |\phi(u)|\le 1-c\min(u^2,1),\qquad
     |\phi(u)|\le C e^{-c|u|^{1/d}}.                              \tag{15}
$$
The small-frequency gap, say $|u|\le u_0$ for some fixed $u_0>0$, follows by the coupling in FISHER (5)–(7): with fixed positive probability a dominated second law coupled to the first differs from it in normalized mass between two positive constants. For $u_0$ sufficiently small, squared phase separation there is $\gtrsim u^2$. That proof uses only the near-critical estimates available here. In particular no upper moment bound on $Y$ for a worst-case $\Gamma$ is used.

For $u_0\le|u|\le\pi l^d$ use frequency $\theta=u/l^d$. Choose $t$ by the rule of FISHER §3, with its constant $\alpha$ made sufficiently small that $t\le l/10^5$ for this range once $l$ is large. In particular $t\asymp|\theta|^{-1/d}$, and the phase $e^{i\theta X_t}$ for the inside mass $X_t$ in any surrounding open circuit in a $t$-box has mean of modulus $\le1-c_1$. This includes the fixed-$t$ high-frequency rule there, with the bound uniform up to $\pi$.

Here we can place independent trials against the **given** $\Gamma$. Take columns $z_i$ in $[-l/10,l/10]$ spaced $60t$ apart. In the strip of first coordinates within $2t$ of each $z_i$ choose a vertex $v_i$ of $\Gamma$ of lowest positive height $y_i$. Such vertices exist by surrounding, and $y_i\ge l/2$. The box of radius $t$ about $(z_i,y_i-3t)$ is strictly inside $\Gamma$: in those columns a vertical segment down to the horizontal axis misses all circuit edges, since no positive-height vertex of $\Gamma$ in the wider strip is below $y_i$ and vertical steps are at most one. In the strip of radius $20t$ about that column there is a probability bounded below of an open surrounding circuit in this small box in its prescribed annulus connected to $\Gamma$. Indeed use the two-circuit construction in FISHER §2: in full-plane product law require also a surrounding circuit about $v_i$ between radii $9t,11t$ and a crossing from inside the small circuit to outside the larger. The larger circuit must hit $\Gamma$, which passes through $v_i$ and extends outside the larger box. Stop the connection at first contact with $\Gamma$, so only strict interior bits of this strip are needed with $\Gamma$ forced open. Replacing the small circuit by the outermost in its annulus preserves attachment.

The strip trials are independent. As in FISHER §4, now expose only the outermost circuits in the small boxes and all sites outside their hidden interiors. The number $N$ of such circuits attached to $\Gamma$ is exterior-measurable and dominates the number of successful trials, which need not be conditioned on. Hence
$$
        |\phi(u)|\le\mathbb E(1-c_1)^N
                   \le e^{-c_2 l/t}\le e^{-c_3 |u|^{1/d}}.
$$
This supplies the remaining gap and the envelope in (15).

## 8. Joining many reservoirs without conditioning their interiors

Use an integer $k\ge2$ and a constant $A\ge1$ to be chosen. Put
$$
                   l=\left\lfloor R/(Ak)^{1/d}\right\rfloor .
$$
Take $k$ sufficiently large depending on $x$, so that $|p-p_c|l^{3/4}\le1$. We will take $A$ large absolute and $k$ large **fixed**, then $R$ sufficiently large, so $n/l^d=(1+o(1))Ak$.

Take boxes $B_l(w_i)$ about $w_i=(8il,0)$ for $1\le i\le k$. Use the following event $E$:

* Each box has an open surrounding circuit in its annulus of radii $l/2,l$. Each consecutive pair has two such circuits joined by an open path within the rectangle from the first to the second center enlarged by $2l$ in both coordinate directions. Similarly zero is joined to a circuit of the first box in the corresponding enlarged rectangle with centers zero and $w_1$.
* A closed shield, specified below, surrounds the entire system inside the rectangle
$$
                  [-6l,(8k+6)l]\times[-6l,6l].
$$

Use top and bottom horizontal closed crossings in the strips of heights $[4l,6l]$ and $[-6l,-4l]$, across the full width, built by crossings of rectangles of width $4l$ spaced by $2l$ and vertical crossings in their overlaps. Require also closed vertical crossings from $-6l$ to $6l$ in the two end strips of width $2l$. These crossings meet by planarity and trap the whole central strip containing the open construction. Thus the shield uses $O(k)$ decreasing events supported disjointly from the open requirements. All events in the construction have supports of diameter $O(l)$; any patch of radius $l$ meets the supports of at most an absolute constant number of them.

Take the outermost annular circuits $\Gamma_i$. The event $E$ is determined by their exterior record (the same as in FISHER §4), including the rest of the plane. Indeed existence of a joining path between some such circuits is equivalent to joining the two outermost ones, since the respective boxes are disjoint and the rectangles include them in full. Excursions into hidden interiors can be rerouted on these open circuits. The same argument works for the path from zero. The initial open requirements are increasing. Each except the zero join has probability bounded below by RSW and Harris. For the zero join the bound is $c l^{-a}$, by requiring an open arm from zero to distance $l$, an open circuit around zero at radii $l/2,l$, one around $w_1$, and a horizontal crossing starting and ending within the two central boxes of radii $l/4$. The closed requirements have constant lower bounds by RSW. Hence
$$
                           \mathbb P_p(E)\ge c^k l^{-a}.           \tag{16}
$$
On $E$ all selected circuits belong to the cluster of zero and the shield makes this cluster finite. Given the exterior record $\mathcal R$,
$$
                       V=W+\sum_{i=1}^k X_i,
$$
where $W$ is the known exterior and circuit contribution and $X_i$ are independent with exactly the laws of §7 for $\Gamma_i$.

We need **typical**, not worst-case, upper moments. There is an absolute $C$ such that
$$
         \mathbb E_p\left[W/l^d+\sum_{i=1}^k(X_i/l^d)^4
                                  \ \middle|\ E\right]\le Ck .     \tag{17}
$$
Here is the uniformity in $k$. In the shield rectangle cover the part at distance at least $l/10$ from zero by $O(k)$ patches of radius at most $l/100$, choosing them to stay at distance at least $l/20$ from zero. Any site of the origin cluster there must have an arm to distance $l/100$ from itself. The number of such sites with a local arm in a patch, without requiring connection to zero, has unconditional fourth moment at most $C l^{4d}$. Indeed expand and impose disjoint arms to small fractions of nearest-neighbor distances, capped at $l/200$, and integrate as in VOLUME §1 without an anchor (a single arm suffices when there is only one distinct site).

For a conditional estimate, drop the zero-join event and the bounded number of other requirements whose supports meet this local test, retaining all others in $E'$. Then
$$
                       \mathbb P_p(E)\ge c l^{-a}\mathbb P_p(E')
$$
by Harris separately for each color and disjoint supports between colors. In the numerator retain also the necessary arm from zero to $l/1000$, independent of $E'$ and the local test, with probability $O(l^{-a})$. This pays for the zero join even when the patch is near the first box. Thus the conditional fourth moment of the cluster count in a patch is at most $C l^{4d}$. Inside $B_{l/10}$ about zero instead use the necessary disjoint local arm tests for every tuple of four sites **with zero included as anchor**. These tests are supported in $B_{l/2}$ and give an unconditional fourth-moment bound $C l^{4d-a}$ by the same integration as VOLUME §1. They are independent of all retained requirements after dropping the zero join; here the factor $l^{-a}$ in that moment bound itself pays for the join.

Each $X_i$ is bounded by the cluster count in its box, covered by boundedly many patches. Summing these fourth-moment bounds and using first moments over the whole shield rectangle proves (17). Therefore with conditional probability at least $1/2$ on $E$ the exterior record satisfies
$$
        W/l^d+\sum_{i=1}^k\mathbb E[Y_i^4\mid\mathcal R]\le 2Ck,
                     \qquad Y_i=X_i/l^d.                          \tag{18}
$$
The constants preceding the choice of $A$ are absolute under the local scale condition above.

## 9. Exact lattice mass by adjusting the means

Fix an exterior record satisfying (18). Work for the moment under its independent interior laws. Choose $A$ large enough in terms of $C$ that
$$
            W/l^d+\sum_i\mathbb E Y_i\le Ak/2;
$$
this follows by Hölder and (18). For $i\ge2$ replace the law of $Y_i$ by a mixture of its original law with weight $1-t$ and its law conditioned on $Y_i\ge4A$ with weight $t$. Leave $Y_1$ unchanged. All new laws have density between $1/2$ and an absolute $C_A$ relative to their originals for $0\le t\le1/2$, by (14). For $k$ sufficiently large and then $R$ sufficiently large, at $t=1/2$ the total normalized mean including the skeleton is at least $2A(k-1)>n/l^d$. Thus choose a common $t$ in this range making that mean exactly $n/l^d$, retaining independence.

Denote the new product law by $Q$, the means by $\mu_i$, and put
$$
             s^2=\sum_i \operatorname{Var}_Q(Y_i).
$$
Then
$$
     c k\le s^2\le C_A' k,\qquad
           \sum_i\mathbb E_Q |Y_i-\mu_i|^4\le C_A'k.                \tag{19}
$$
The upper bounds follow from (18) and the density bounds. The lower follows from (15) at zero, since the mixture retains at least half the original characteristic gap by the triangle inequality, and the real part after centering is at least $1-u^2\operatorname{Var}_Q(Y_i)/2$.

For completeness, Fourier inversion at this exact mean gives
$$
 l^d Q\big(\sum X_i=n-W\big)
     = \frac{1}{2\pi}\int_{-\pi l^d}^{\pi l^d}
                  \prod_i\mathbb E_Q e^{iu(Y_i-\mu_i)}\,du
     = \frac{1+o_k(1)}{\sqrt{2\pi}\,s}.                           \tag{20}
$$
The estimate holds uniformly for the indicated records, with $k$ sufficiently large and then $l$ sufficiently large. Indeed set $u=z/s$. For bounded $z$ the product tends to $e^{-z^2/2}$ by the fourth-moment bound in (19) divided by $s^4$ tending uniformly to zero (the Lyapunov central limit theorem, or Taylor expansion). For $|u|\le1$ the absolute value of the product is bounded by $\exp(-cku^2)\le\exp(-c' z^2)$ by the uniform characteristic gap. For $1\le |u|\le\pi l^d$ all but the first factor together cost $e^{-c(k-1)}$, and the first has the integrable envelope in (15) because it is **unchanged**. Even after multiplication by $s$ this last integral is negligible. This proves (20); in particular it has no growing error depending on the number of lattice frequencies.

Returning to the original laws costs at most a factor $C_A^k$ in this lower bound. Combining (16), (18) and (20), for a sufficiently large fixed $k$,
$$
             \mathbb P_p(V=n)\ge
                     c^k l^{-a}\,\frac{C_A^{-k} c'}{l^d\sqrt k}.
$$
Since $l$ is a fixed positive multiple of $R$ up to rounding, (11) gives $F(x)>0$. This proves the theorem.

## Reviewed companion from the December campaign

Full cold proof PASS conditional on incumbent reviewed R404/FISHER local-limit, circuit and multipoint inputs. Weighted Fourier smoothing: reveal at most m circuit interiors containing marks, remaining independent mass factors give exp(-cr|θ|^{1/d}) with moment bound; difference estimates and high-mass tail summation imply equi-Lipschitz rescaled weighted mass densities. Vague moment laws identify conditional empirical measure, tight supports and nonatomicity from uniform density bounds with shrinking diagonal tests. Exact radius exponential tail: fixed-scale box crossing mass lower bound using existing attached circuits and BK crossing count, coarse path must traverse many bad boxes, independent residue-class selection and root arm yield exp(-cK) finite-mass bound, Fourier first-difference interpolation restores exact n factor. No near-critical RSW for arbitrary K. Gyration/all-positive-moment and weak centered profile consequences valid. This extends scalar mass profile to exact-mass spatial measure. See [stauffer-exact-mass-conditioned-cluster-shape](supporting/stauffer-exact-mass-conditioned-cluster-shape.md).
