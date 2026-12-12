# The first correction as the number of avoided ranks grows

For the constants of [../../p10b-bottom-ranks.md](../../p10b-bottom-ranks.md), we sharpen (2) to
$$
      C_{k,\rho}=1+\frac{\log k}{\pi\rho^{3/2} k}
                    +o\left(\frac{\log k}{k}\right)
            \qquad(k\to\infty,\ \rho>0\text{ fixed}).                \tag{1}
$$
This concerns the limiting constants, so population size goes to infinity first. The Poisson paths seen from their maxima are classical. See [Engelke, Kabluchko and Schlather (2011)](https://doi.org/10.1016/j.spl.2011.03.010) and [Engelke and Ivanovs, §2.5 and Theorem 2](https://arxiv.org/abs/1405.3443) for mixed moving maxima representations. We give a direct finite-interval argument for the identity needed here. The claimed refinement is the asymptotic in (1). See also the [comparison notes](bottom-prior.md).

## 1. Splitting at the tagged maximum

Use $V(t)=(Y_k(\rho t)/k)^{1/\rho}$, extended stationarily to both signs of time. The Poisson cloud is reversible, since each log-coordinate diffusion has drift $-1/2$ and is reversible for $e^{-x}dx$ (check the Gaussian transition density). One may generate independent past and future Brownian motions from its initial points with this drift. In the new time units (3) of ../../p10b-bottom-ranks.md reads
$$
      C_{k,\rho}=\lim_{T\to\infty}\frac2T\mathbf E\sup_{0\le t\le T}
                           e^{B(t)-t/2} V(t).
$$
Independently of this cloud, form $R(t)$ on the two half-lines from two independent Brownian motions with drift $1/2$ conditioned to stay positive, each entering from zero. We claim
$$
                    C_{k,\rho}=\mathbf E\sup_{t\in\mathbb R} e^{-R(t)}V(t).
                                                                         \tag{2}
$$

Here are details of the splitting identity. Write $\mu=1/2$, $h(x)=1-e^{-x}$ for $x>0$, and $\phi_t$ for the centered normal density of variance $t$. The killed transition density on $(0,\infty)$ at drift $\mu$ is
$$
 q_t(x,y)= e^{\mu(y-x)-\mu^2t/2}(\phi_t(y-x)-\phi_t(y+x)).
$$
The process $R$ on either half-line has transitions $q_t(x,y) h(y)/h(x)$ and entrance density $n_t(y)h(y)$ with
$$
 n_t(y)=\lim_{x\downarrow0}q_t(x,y)/x=2y\phi_t(y)e^{\mu y-\mu^2t/2}/t .
$$
For existence and continuous-path convergence from $x\downarrow0$, compare to the radius of three-dimensional Brownian motion starting at distance $x$. Its transition kernel is $(y/x)(\phi_t(y-x)-\phi_t(y+x))$ by polar integration. Thus on $[0,T]$ the density of the changed law depends only on the endpoint $y$, with factor $x h(y)e^{\mu(y-x)-\mu^2T/2}/(y h(x))$, continuously extended at zero. Gaussian tails justify the limit under coupling by translation of the Brownian motion. Similarly the law of drift $\mu$ killed at zero, started at $x$ and restricted to survival to time $T$, divided by $x$, tends to the finite entrance measure $\nu_T$ which is the law of $R$ tilted by $1/h(R(T))$. For this assertion the factor is $e^{\mu(y-x)-\mu^2T/2}/y$, uniformly integrable near zero by the bounded three-dimensional density for fixed $T$. Its mass
$$
 d(T)=\int_0^\infty n_T(y)dy
       =2\phi_T(\mu T)+2\mu\Phi(\mu\sqrt T)
$$
is $1+O(e^{-cT})$ for $T\ge1$ and $O(1+T^{-1/2})$ always.

Let $X=B-t/2$, $M=\max_{[0,T]}X$ and $\sigma$ its almost surely unique maximizing time. Under weight $e^M$, the joint measure of $\sigma=t$ and the two distance paths $M-X(t\mp s)$, running outwards, is
$$
                    \tfrac12\,dt\ \nu_t\otimes\nu_{T-t}.               \tag{3}
$$
To verify this against bounded continuous tests, average over first hitting times of levels $a\ge0$ with weight $e^a da/\epsilon$, requiring $M\in[a,a+\epsilon]$. For each path with unique positive maximum the hit approaches $\sigma$, so using distances from $a$ tends to the desired integral by domination by $e^M$. One may rescale each path to a unit duration to test continuity. The weight $e^a$ changes the pre-hit drift to $+\mu$. Reversing the pre-hit path and measuring distances below $a$ yields $\tfrac12 dt\,\nu_t$ after integrating in $a$. Indeed the forward distance from $a$ has drift $-\mu$, with killed kernel $q_s(y,x)$ from $x$ to $y$, and its first-hit density from $y$ at duration $s$ is $y\phi_s(y)e^{\mu y-\mu^2s/2}/s=n_s(y)/2$. Multiplying these densities at arbitrary intermediate times gives the asserted reversal, the integrated $a$ being its free endpoint. The post-hit distances plus $\epsilon$ have drift $\mu$ from $\epsilon$ restricted to survival, independently, and dividing their measure by $\epsilon$ gives the other entrance measure in the limit. The mass before taking this limit is bounded by $C(1+(T-t)^{-1/2})$ by the reflection formula for drifted Brownian motion. This gives integrable domination in $t$, proving (3).

By stationarity of $V$ independent of $X$, substitute in (3) the supremum of the product of $V$ with the exponentials of the negative distance paths. This functional is bounded by $\sup_{[-t,T-t]}V$ and has finite expectation. Replacing the two entrance measures by the probability laws of $R$ changes the integral divided by $T$ by $o(1)$: their product dominates those laws, the excess mass integrates to $O(1)$ by the bounds on $d$, and $\mathbf E\sup_{[-T,T]}V=O_k(\sqrt{1+T})$ by summing squared unit-window suprema. Under the probability laws the averaged supremum tends to the full-line expectation by sandwiching between any fixed central interval and the full line, using monotone convergence. This proves (2).

## 2. Motion of the reciprocal rank

In this section write $Y(t)=Y_k(\rho t)$ and $\alpha=1/\rho$. Define
$$
     u_l=k^{-1/2}l^{1/4},\qquad d_l=ku_l=\sqrt{k\sqrt l}.
$$
For each fixed $p\ge1$ we will use
$$
 \left\|\sup_{0\le t\le l}|V(t)-V(0)|\right\|_p
       \le C_p u_l\qquad (k^{-2}\le l\le 1).                         \tag{4}
$$
In the regime $l\to0$, $k\sqrt l\to\infty$, we also have
$$
 \frac{V(l)-V(0)}{u_l}\ \Longrightarrow\ N(0,v),\qquad
                  v=\alpha^2\sqrt{2\rho/\pi}.                         \tag{5}
$$
All constants may depend on $\rho$. Reversibility gives the same statements backwards.

**Conditional counts.** Condition on $Y(0)=y\in[k/2,2k]$. Apart from the point at $y$, we have $k-1$ independent uniform points below $y$ and a rate-one Poisson cloud above it. For $z\in[k/4,3k]$ let $N_z(t)$ count points at most $z$. A time interval of length $a\le1$ has conditional expected number of paths hitting $z$ at most $1+C k\sqrt a$. Indeed away from the single point the initial expected counting measure is bounded by twice Lebesgue measure, which is invariant in reciprocal coordinates. The integrated threshold-hit bound follows as in (9) of [../../p10b-bottom-ranks.md](../../p10b-bottom-ranks.md), with time scaled by $\rho$. Counts of either direction of endpoint change, or of hitting paths, are sums of independent indicators and a Poisson variable. For every fixed even $q>4$ their centered $L^q$ norm is at most $C_q(1+\sqrt{k\sqrt a})$ by expanding centered moments (or the Bernstein inequality for Bernoulli and Poisson sums). For an interval of length $l$ divide at dyadic levels $r$ with $k\sqrt{l2^{-r}}\ge1$. At each level, the largest centered endpoint increment has norm at most
$$
        C_q d_l\,2^{r(1/q-1/4)}.
$$
At the last level the maximum uncentered hit count has norm at most $C_q d_l^{4/q}$ since there are at most $d_l^4$ intervals and each has bounded moments. By telescoping, the centered process $N_z(t)-N_z(0)$ has supremum norm in conditional $L^q$ bounded by $C_q d_l$ on $[0,l]$. The deterministic conditional mean of that increment is bounded in absolute value by
$$
         1+C(|y-k|+1)\sqrt l,                                         \tag{6}
$$
because the discrepancy of the initial intensity from Lebesgue measure off the single point is at most $|k-1-y|/y$, and only paths crossing $z$ contribute.

At time zero and threshold $z=y\pm m$, $0<m\le k/4$, the conditional mean of $N_z(0)-k$ is $m$ for the plus sign and $-1-(k-1)m/y$ for the minus sign. Its fluctuation has $L^q$ norm at most $C_q(1+\sqrt m)$. Thus for $k\ge2$,
$$
 \Pr\{\sup_{t\le l}|Y(t)-Y(0)|>m,\ k/2\le Y(0)\le2k\}
     \le C_q\big[(d_l/m)^q +m^{-q/2}\big].
$$
Here Markov's inequality is applied to the deviations from the initial conditional mean, then (6) is averaged using $\|Y(0)-k\|_q=O_q(\sqrt k)$. The exceptional initial probability is exponentially small. Integrating up to $m=k/4$ gives (4) on the good range by the mean value theorem applied to $(Y/k)^\alpha$, taking $q>2p+4$. The omitted event has probability $O_q(k^{-q/2})$ for arbitrarily large $q$. All positive moments of $\sup_{t\le1}Y(t)/k$ are uniformly bounded by counting paths staying below a large threshold throughout the window, as for (8) of [../../p10b-bottom-ranks.md](../../p10b-bottom-ranks.md). Hölder therefore handles this omitted event.

**One-time limit.** For $|y-k|\le D\sqrt k$ with fixed $D$, take $z=y$. In the unconditioned Lebesgue cloud the mean number crossing from below to above by time $l$ equals the reverse crossing mean by invariance. The latter is
$$
         y\,\mathbf E(e^{B(\rho l)-\rho l/2}-1)_+
              \sim k\sqrt{\rho l/(2\pi)}.
$$
Conditionally, the count from above is still Poisson, and the count from below is independent binomial with mean multiplied by $(k-1)/y$ and success probability $O(\sqrt l)$. The point at $y$ costs at most one. Since $d_l\to\infty$, (6) is $o(d_l)$ in this range. Thus $(N_y(l)-k)/d_l$ tends to the centered normal with variance $\sqrt{2\rho/\pi}$ by the elementary Poisson and binomial central limit theorems. At $z=y+x d_l$ for fixed real $x$ the count differs by $x d_l+o_{\Pr}(d_l)$, since the intensity at time $l$ away from the distinguished contribution differs from one by $O_D(1/\sqrt k)$, and the interval count has variance at most its mean. Inverting the count proves the same centered normal limit for $(Y(l)-y)/d_l$. All estimates are uniform on the stated range of $y$ and $D$ can then tend to infinity. The mean value theorem gives (5).

## 3. Small minima on a time interval

For $z>0$ the probability from $y\ge z$ of ever hitting $z$ under the conditioned law is $(e^z-1)/(e^y-1)$ by the drifted Brownian hitting formula and conditioning. It is one for visiting $[0,z]$ if $y\le z$. Thus
$$
 \Pr\{\inf_{s\ge t} R(s)\le z\}
    \le (e^z-1)\int_0^\infty n_t(y)e^{-y}dy
    \le C(e^z-1)t^{-1/2} e^{-t/8}.                                    \tag{7}
$$
This bound works also starting at any $x>0$ at time zero. Indeed two copies started in order can be made to agree from their first meeting, preserving the order by continuity and the strong Markov property. The entrance law is the smallest by the same coupling.

For $0<a<b<\infty$, $l\to0$ and $0<z=o(\sqrt l)$,
$$
 \Pr\left\{\min_{al\le t\le bl}R(t)\le z\right\}
      \sim \frac{z}{\sqrt{2\pi l}}\int_a^b s^{-3/2}ds.                 \tag{8}
$$
For the half-line starting at $al$ the first bound in (7) loses at most $(e^z-1)\int_0^z n_{al}(y)e^{-y}dy=O(z^3/l^{3/2})$, and the integral over all heights is asymptotic to $\sqrt{2/(\pi al)}$ by rescaling. Subtract the half-line estimate starting at $bl$ for a lower bound. For an upper bound subtract instead the one starting at $(b+\eta)l$, adding back the intersection of a visit in $[al,bl]$ with a visit after $(b+\eta)l$. By the strong Markov property at the first such visit and (7), this intersection costs $O_\eta(z^2/l)$. Send $\eta\downarrow0$.

## 4. The order of the correction

For any compact time set $J$ define its gain
$$
       A(J)=\left(\sup_{t\in J}e^{-R(t)}V(t)-V(0)\right)_+,
       \qquad D(J)=\sup_{t\in J}|V(t)-V(0)|.
$$
If $J\subseteq[l,\infty)$, condition on the cloud. A positive gain requires a visit to height at most $\log(1+D(J)/V(0))$. By (7),
$$
      \mathbf E[A(J)\mid V]\le C\frac{e^{-l/8}}{\sqrt l}
                                  \frac{D(J)^2}{V(0)}.                \tag{9}
$$
Here and below $k$ can be taken sufficiently large that any indicated fixed inverse moments of $V(0)$ are bounded, by the gamma density. In particular (4) and Hölder bound the expected gain of each interval $[l,2l]$ for $k^{-2}\le l\le1/2$ by $C/k$. The interval $[0,2k^{-2}]$ likewise costs $O(1/k)$ by (4) alone. For the rest, cover $[1/2,\infty)$ by unit intervals. On each, $\|D(J)\|_4=O(k^{-1/2})$ by stationarity, (4) and $\|V(0)-1\|_4=O(k^{-1/2})$ from the gamma law. Thus these intervals cost $O(1/k)$ in total by (9). The same holds for negative times. Summing dyadically proves $C_{k,\rho}-\mathbf E V(0)=O((\log k)/k)$ by (2).

Conversely, let $l$ vary dyadically from $k^{-2}\log^2 k$ to $1/\log k$. By (8) the probability of hitting height at most $u_l$ in $[l,2l]$ is bounded below by $c u_l/\sqrt l$. At the first such time $t$, condition on $R$. By (5), uniformly in $l\le t\le2l$, the independent cloud has probability bounded below of $V(t)-V(0)>5u_l$ and $V(0)\le2$. Thus the gain exceeds $u_l$ with probability at least $c' u_l/\sqrt l$. The integral of the tail probability of the full gain over $[2^{-1/4}u_l,u_l]$ is at least $c''u_l^2/\sqrt l=c''/k$. These integration intervals have disjoint interiors. This already gives the matching lower order.

## 5. Evaluating the coefficient

Use dyadic intervals $[l,2l]$ with $l=2^{-m}$ in the middle range
$$
           k^{-2}\log^2 k\le l\le1/\log k.
$$
There are $2\log k/\log 2+o(\log k)$ of them. The estimates in §4 give total cost $O((1+\log\log k)/k)$ for all the discarded intervals. Work first on the positive half-line.

Fix $1\le a<b\le2$, set $J=[al,bl]$, and put $c_{a,b}=(2\pi)^{-1/2}\int_a^b s^{-3/2}ds$. For $U$ either the minimum or the maximum of $V$ on $J$, write
$$
             F_U=\left(U e^{-\min_J R}-V(0)\right)_+ .
$$
We have uniformly over the middle range for fixed $a,b$
$$
           k\mathbf E F_U
             =\frac{c_{a,b}}{2}\,\mathbf E
                       \left(\frac{U-V(0)}{u_l}\right)_+^2+o(1).        \tag{10}
$$
Indeed, condition on $V$ and integrate the probability of $\min_J R\le\log(U/(V(0)+x))$ over $0<x<(U-V(0))_+$. On $D(J)\le B u_l$, $1/2\le V(0)\le2$, the thresholds are $o(\sqrt l)$ uniformly for fixed $B$. Formula (8) and expansion of the logarithm give the leading conditional expression
$$
                \frac{c_{a,b}}{2\sqrt l}\frac{(U-V(0))_+^2}{V(0)}.
$$
The approximation is uniform there by the sequential form of (8), and $k u_l^2/\sqrt l=1$. The bound (9) holds for $F_U$ as well. After multiplication by $k$ the conditional bounds are uniformly integrable by (4) and the gamma inverse moments. Hence we can remove the truncations and replace $V(0)$ in the denominator by one since $V(0)\to1$ in probability. This proves (10).

Taking $U=V(al)$ in the right side instead changes the normalized squared positive-part expectation by $O((b-a)^{1/4})$ with constant independent of $a,b$, for sufficiently large $k$ at fixed $a,b$. This follows by Cauchy–Schwarz and (4) on the subinterval, which eventually has length at least $k^{-2}$. By (5) and uniform integrability the resulting expectation tends to $v\sqrt a/2$. Sandwiching $A(J)$ between these two tests yields
$$
           k\mathbf E A(J)=
            c_{a,b}\left(\frac{v\sqrt a}{4}+O((b-a)^{1/4})\right)+o(1). \tag{11}
$$
All the convergence statements are uniform over the displayed middle range, since every sequence from it satisfies both $l\to0$ and $k\sqrt l\to\infty$.

For an upper bound partition $[1,2]$ into finitely many such intervals, sum (11) in every middle interval and on both half-lines, and let the mesh go to zero after $k\to\infty$. The constant per middle interval on one half-line, in units of $1/k$, is bounded above in the limit by
$$
          \frac{v}{4\sqrt{2\pi}}\int_1^2\frac{ds}{s}
                       = \frac{v\log2}{4\sqrt{2\pi}} .                 \tag{12}
$$

To obtain the same lower bound, first shrink each of the finitely many partition intervals a little at both ends. They are now separated, including across boundaries of adjacent dyadic intervals. Retain the gain of each resulting $J$ only on $D(J)\le B u_l$, $1/2\le V(0)\le2$. The loss per piece in units of $1/k$ becomes arbitrarily small as $B\to\infty$ after the limit in $k$, by the uniform integrability used in (10). A retained positive gain is at most $Bu_l$ and requires a visit to $[0,2Bu_l]$ by $R$ on $J$. Set $\epsilon_l=u_l/\sqrt l$. The probability of such visits on two distinct pieces on scales $l\le l'$ is at most
$$
                         C_B\epsilon_l\epsilon_{l'} .
$$
For opposite half-lines this follows by independence and (7). On the same half-line order the pieces outwards. After the first visit there is a gap at least a fixed multiple of $l'$ before the second piece. Apply the strong Markov property and the uniform starting-point version of (7). The constant can depend on the fixed shrunken partition.

The maximum of all retained gains is at least their sum less the sum of pairwise minima. For each first piece the sum of the expected pairwise minima with pieces on scales $l'\ge l$ is bounded by
$$
          C_B u_l\epsilon_l\sum_{l'\ge l}\epsilon_{l'}
              \le C'_B k^{-1}\epsilon_l=o(1/k),
$$
using geometric decay on dyadic scales and $\sup_l\epsilon_l\to0$. Thus the summed lower estimate loses nothing at leading order. Send $k\to\infty$, then $B\to\infty$, then the shrinkage to zero and the mesh to zero. This proves (12) also as a lower bound. Combining both half-lines and the number of scales gives
$$
     C_{k,\rho}-\mathbf E V(0)
            \sim \frac{v}{\sqrt{2\pi}}\frac{\log k}{k}
             = \frac1{\pi\rho^{3/2}}\frac{\log k}{k}.
$$
Finally $\mathbf E V(0)=1+O(1/k)$ by the gamma moment identity. This proves (1).
