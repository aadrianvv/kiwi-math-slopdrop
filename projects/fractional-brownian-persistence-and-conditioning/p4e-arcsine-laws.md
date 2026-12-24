# Endpoint laws for three fractional Brownian functionals

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r028.md)

Let $B$ be standard fractional Brownian motion of index $0<H<1$ on $[0,1]$. Put
$$
     M=\arg\max_{[0,1]} B,\qquad
     Z=\sup\{t\in[0,1]:B(t)=0\},\qquad
     A=\int_0^1\mathbf1_{\{B(t)>0\}}\,dt .
$$
For each $U=M,Z,A$ there are $c_U>0$ and $\delta>0$ with
$$
          \Pr(U\le x)=c_U x^{1-H}(1+O(x^\delta))
                                 \qquad(x\downarrow0).               \tag{1}
$$
The laws of $M,A$ are symmetric about $1/2$ by stationary increments, time reversal and sign symmetry. The densities of $M,Z$ satisfy
$$
          f_U(x)=(1-H)c_U x^{-H}(1+O(x^\delta))
                                 \qquad(x\downarrow0)                \tag{2}
$$
for suitable versions and possibly smaller $\delta$. We also obtain the full density of $M$ in spectral form and a relative local limit for grid maximizers. For $A$ the [density argument](supporting/fractional/occupation-density.md) proves (2) as well, and [the supplement](supporting/fractional/occupation-smooth.md) gives smoothness and differentiated asymptotics. See [Sadhu and Wiese, §IV](https://arxiv.org/abs/2103.09032) for the scaling predictions for these three extensions of the arcsine law.

## 1. The time of the maximum

On the [two-sided state for $B$](p4f-two-sided-survival.md), write $K_t$ for killing on either normalized output becoming positive and $L_t$ for killing on just the positive-time output becoming positive. Work on the same stationary $L^2(\mu)$ with zero extension outside the respective survival domains. Put $a=1-H$. By the bilateral proof, for some $d>0$ and positive normalized eigenfunctions on the respective domains,
$$
 e^tK_t=f\langle g,\cdot\rangle+O(e^{-dt}),\qquad
 e^{at}L_t=f_+\langle g_+,\cdot\rangle+O(e^{-dt}) .
$$
For $t\ge0$ define
$$
             J(t)=\langle g,e^{at}L_t 1\rangle .
$$
At zero use $L_0$ equal to the identity on the single survival domain and zero off it. This function is continuous and strictly positive by the semigroup properties and positivity. Moreover
$$
       J(t)=J_\infty+O(e^{-dt}),\quad
       J_\infty=\langle g,f_+\rangle\langle g_+,1\rangle>0,
$$
since the double survival domain is contained in the single one.

For $0<x<1$ put $y=\min(x,1-x)$, $r=\log((1-y)/y)$. There is $C>0$ such that
$$
         f_M(x)= C y^{-1}e^{-ar}J(r).                                \tag{3}
$$
In particular this formula can be normalized to integrate to one. For the index $M_n$ of the maximum on $\{0,1/n,\ldots,1\}$,
$$
            n\Pr(M_n=k)=f_M(k/n)(1+O(l^{-\delta})),
            \qquad l=\min(k,n-k)\to\infty ,                          \tag{4}
$$
uniformly in $n,k$. Formula (3) gives (2) with $(1-H)c_M=CJ_\infty$.

By stationary increments and scaling, the probability for $M_n=k$ equals the probability of nonpositive values of a two-sided $B$ at every integer between $-k$ and $n-k$. There are almost surely no ties on a finite grid. By symmetry take $k=l$. The log-time interval $[0,u]$ for $u=\log k$ requires both tests, and $[u,u+r]$, $r=\log((n-k)/k)$, requires only the positive-time test. Let $U(u)$ be the transition with both tests on the log integer grid on $[0,u]$, and $v(u,r)$ the conditional probability of the single grid test on the second interval given its starting state. We need
$$
 \begin{aligned}
 e^u\langle1,U(u)\,\cdot\rangle
       &= C\langle g,\cdot\rangle+O(e^{-d'u}),\\
 e^{ar}v(u,r)&=e^{ar}L_r1+O(e^{-d'u}) ,
 \end{aligned}                                                       \tag{5}
$$
in dual norm and $L^2$ norm respectively, for some $d'>0$ uniformly in $r\ge0$.

For detail, on blocks of length $s\in[1,2]$ starting at log time $b$, either transition with grid tests differs from the corresponding continuous killed operator in norm by $O(e^{-d_1 b})$ by [bilateral §3](p4f-two-sided-survival.md#3-from-zero-to-the-required-levels). The estimate is uniform for real $b,s$, since the mesh bound is uniform, the modulus and regression estimates hold on intervals of length two, and the free transition density has a uniform $L^{2+\eta}$ bound for lengths at least one by composing the unit kernel with a free stationary transition and applying Jensen. To obtain the first line of (5), take unit blocks from zero, leaving a final block of length in $[1,2)$. The [normalized product estimate](supporting/fractional/moving.md#2-products-of-block-operators) gives convergence of the normalized unit-block product in operator norm to $f_0\langle g,\cdot\rangle$ with exponential error, with $C=\langle1,f_0\rangle>0$ by the positivity argument there. The final normalized block preserves this limit by the left eigenrelation. For the second line when $r\ge1$, take unit blocks from $u$ again leaving a final block of length in $[1,2)$. The sum of the normalized operator errors is $O(e^{-d_1u})$, and all continuous normalized subproducts have bounded norm by the spectral estimate. Expanding the product in these errors bounds the total difference in norm by $O(e^{-d_1u})$. When $r<1$, the initial test is present since $e^u=k$ is an integer. The stationary probability of disagreement is exponentially small in $u$ by the same mesh and regression argument, including when there is only one test. Conditional Jensen bounds the squared $L^2$ error by this probability. This proves (5).

Multiplying (5), using $\inf J>0$, gives (4) for the function on the right of (3). Finally the maximum time is unique almost surely. To see it, regress $B(t)$ on $B(1)$, whose coefficient $(t^{2H}+1-(1-t)^{2H})/2$ is strictly increasing. Conditional on the residual, the difference between maxima on disjoint closed intervals ordered with a positive gap is strictly monotone in $B(1)$. Countably many rational intervals suffice. Neither endpoint has positive probability of maximizing by the vanishing one-sided zero-level persistence on $[1,T]$, scaling and time reversal. Thus $M_n/n\to M$ almost surely by continuity. Riemann sums in (4) on compact interior intervals, or against compactly supported continuous tests, identify (3) as its density.

## 2. Last zero

Use the stationary one-sided log-time process $Y$ and its killed semigroup $P_t$ below zero from [the one-sided proof](p4a-one-sided-survival.md). With $a=1-H$, $Q(t)=\langle1,P_t1\rangle=C_0 e^{-at}(1+O(e^{-dt}))$ for some $C_0,d>0$. By sign symmetry,
$$
                        \Pr(Z\le e^{-t})=2Q(t).
$$
There is no issue at a touching point since the compact-interval maximum has no atom at zero by Gaussian regression. This gives (1).

The function $Q$ is convex. Indeed $Q(t)-Q(t+h)$ for $h>0$ is the probability of nonpositive values throughout $[-t,0]$ followed by a positive value somewhere on $[0,h]$, decreasing in $t$ by nesting. Thus $Q$ is locally absolutely continuous for positive arguments. Difference quotients on the two sides with step $e^{-dt/2}$ squeeze its right derivative to $-aC_0 e^{-at}(1+O(e^{-dt/2}))$. Changing variables gives (2). There are no endpoint atoms by the formula and $B(1)\ne0$ almost surely.

## 3. Positive occupation

Reversibility of the scalar stationary Gaussian process gives
$$
        A\ \overset{d}=\ \mathcal A
            :=\int_0^\infty e^{-s}\mathbf1_{\{Y(s)>0\}}\,ds.
$$
Here we use the *forward* Markov state representing $Y$. Put $v_t(z)=\Pr_z(\mathcal A\le e^{-t})$ given the starting state $z$, with the convention $v_t=1$ for $t\le0$. On a unit block containing a positive value, the event in $v_t$ requires the unweighted positive time on that block to be at most $e^{1-t}$ for the first block. The joint transition restricted to such an exceptional first block has operator norm $O(e^{-ct})$ for some $c>0$ as $t\to\infty$. Indeed set $h=2e^{1-t}$. If the maximum is greater than the modulus of continuity at scale $h$, then $Y$ is positive on an interval of length at least $h$ for $h<1$. The modulus exceeds $h^{H/4}$ with probability $O(h^{H/4})$ by the integrable $H/2$-Hölder seminorm. The maximum is in $[0,h^{H/4}]$ with probability $O(h^{H/4})$ by regression. As in [the grid comparison](supporting/fractional/moving.md#1-comparison-on-unit-intervals), interpolate against the free $L^{2+\eta}$ transition density. This yields the asserted bound.

The Markov property and the exponential time weight give
$$
       v_t=P_1 v_{t-1}+w_t,\qquad
       w_t\ge0,\qquad \|w_t\|_2\le C e^{-ct}\|v_{t-1}\|_2,
                          \qquad t\ge1.                              \tag{6}
$$
In fact the first term represents paths with no positive value on the block. On the other paths, the first block must be exceptional as above and the remaining weighted occupation must independently meet the residual bound $e^{-(t-1)}$ conditional on the block endpoint. Enlarge $C$ for bounded $t$. Write $R_s=e^{as}P_s$ and $u_t=e^{at}v_t$. The operators $R_s$ have uniformly bounded norm and converge exponentially in norm to their principal projection $\Pi$. Iterating (6) on each translate of the integer lattice yields $\sup_{t\ge0}\|u_t\|_2<\infty$. Indeed with $t=m+r$, $0\le r<1$, iteration bounds the norm by $C'+C'\sum_{j=1}^m e^{-cj}\|u_{j-1+r}\|_2$, so use the finite product $\prod_{j\ge1}(1+C'e^{-cj})$.

For any $L\ge1$ and $s\ge0$ one has
$$
                \|u_{L+s}-R_s u_L\|_2\le C e^{-cL}.                 \tag{7}
$$
For $s\ge1$ partition the prefix of length $s$ into blocks of lengths between one and two. The same exceptional-block estimate holds uniformly for these lengths with $e^{2-t}$ in place of $e^{1-t}$ by the length-two modulus bound, regression and uniform density moments. Thus the normalized recursion error for a block starting at time $b$ is $O(e^{-c(L+s-b)})$ by the uniform norm bound. Sum after multiplication by the bounded preceding $R_b$. For $s<1$ one may instead apply the estimate with two lengths $s+1$ and $1$, both ending at residual argument $L-1$. Subtract using $R_{s+1}=R_sR_1$.

It follows that $\|u_t-\Pi u_L\|_2\le C(e^{-cL}+e^{-d(t-L)})$ for $t\ge L\ge1$. This gives a common limit as $t\to\infty$ by the Cauchy criterion, then an exponential convergence rate by taking $L=t/2$. Its integral is strictly positive since $v_t\ge P_t1$ by avoidance of positive values up to time $t$. Taking the stationary integral proves (1) for $A$.

## 4. The other end for the last zero

For completeness the remaining last-zero endpoint has the different power
$$
      \Pr(Z\ge1-x)=D_H x^H(1+O(x^\delta)),\qquad
      f_Z(1-x)=H D_H x^{H-1}(1+O(x^\delta)),\qquad
      D_H=\sqrt{2/\pi}\,\mathbf E\max_{[0,1]}B .
$$
Let $\sigma=(1-x)^H$, $V=B(1-x)/\sigma$, and regress the rescaled increments on this standard normal,
$$
 x^{-H}(B(1-x+xt)-B(1-x))=W(t)+r(t)V,\qquad 0\le t\le1,
$$
where $W$ is independent of $V$. The left side has the law of $B$ on $[0,1]$. By the covariance formula $\|r\|_\infty=O(x^{1-H}+x^H)$ since $(1-x+xt)^{2H}-(1-x)^{2H}=O(x)$. The event of a zero is exactly that $-V$ belongs to the range of $x^H W/(\sigma+x^H r)$. For small $x$ the denominator is uniformly positive. The expected range length of $W/(\sigma+x^H r)$ differs from that of $B$ by $O(x^{1-H}+x^H)$, by the above coupling in expected supremum norm, and its supremum norm has uniformly bounded third moment. Integrating the normal density over the random interval therefore gives the probability formula by Taylor's theorem at zero and symmetry. For the density, $1-2Q(t)$ is concave in $t=-\log(1-x)$, so take difference quotients with step $t^{1+\delta/2}$ using the probability formula with error exponent $\delta$, reducing the exponent if necessary.

## Prior work and what is new

* **Exponent and logarithmic bounds.** For all three functionals the exponent $`1-H`$ is [Molchan, 1999, Theorem 2](https://doi.org/10.1007/s002200050669), with bounds $`x^{1-H}e^{\pm c\sqrt{|\log x|}}`$ as quoted in [Aurzada and Baumgarten, 2013, p. 10](https://arxiv.org/pdf/1301.0424#page=10). Their Proposition 8, (20)–(23), improves these to $`x^{1-H}|\log x|^{\pm c}`$, and their (24) is the last-zero/sign-persistence identity used in §2.
* **Scaling predictions.** [Delorme and Wiese, 2015](https://arxiv.org/abs/1507.06238), [Sadhu, Delorme and Wiese, 2017](https://arxiv.org/abs/1706.01675) and [Sadhu and Wiese, 2021, §IV, Eqs. (36)–(38) and (51)–(56)](https://arxiv.org/abs/2103.09032) predict, by perturbation theory and scaling, densities of order $`x^{-H}`$ at $`0`$ for all three times and of order $`(1-x)^{H-1}`$ at $`1`$ for the last zero. The results above prove these endpoint powers.
* **The argmax density.** A spectral-type representation of the argmax density for self-similar processes with stationary increments, with bounds on it and its derivatives, is in [Shen, arXiv:1604.04645, Theorems 3.5–3.6 and Remark 3.8](https://arxiv.org/abs/1604.04645). Uniqueness of the maximiser is classical ([Kim and Pollard, 1990, Lemma 2.6](https://doi.org/10.1214/aos/1176347498), as cited by Aurzada and Baumgarten). §1 gives a short proof. [Mönch, arXiv:2607.21374v2](https://arxiv.org/abs/2607.21374) studies the local structure at the maximiser for $`H<1/2`$ but gives no endpoint law for its location.
* **Method.** The proofs use the killed-semigroup spectral analysis of the [one-sided](p4a-one-sided-survival.md) and [two-sided](p4f-two-sided-survival.md) chapters. The double-test exponent one comes from [Aurzada and Buck, Theorem 1](https://arxiv.org/pdf/1710.05777#page=3). The occupation-density proof uses a Gaussian change of measure under a time reparametrization and an integration by parts in the time-change direction.
* **What is new here.** No earlier match was found for: the equivalents $`c_Ux^{1-H}(1+O(x^\delta))`$ with a power saving, the corresponding density equivalents, the spectral formula (3) for $`f_M`$ with the relative grid local limit (4), the smoothness of $`f_A`$ with differentiated asymptotics, and the last-zero law at the endpoint $`1`$ with the explicit constant $`D_H`$. The constants $`c_U`$ are not identified.

## Reproducibility

The proofs use no computation and no checks are bundled.

See the [source comparison](supporting/fractional/bilateral-prior.md).

See also the [joint height and location law](supporting/fractional/joint.md) and the [bridge endpoint estimate](p4g-bridge-maximum.md).
