# The lower tail of the origin ranks and hitting a high-dimensional orthant

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r017.md)

Use the [origin problem](p10c-rank-persistence.md). Failure occurs as soon as the number of positive coordinates is at most $m=n-1$. Put
$$
 p_N=\Pr(\operatorname{Bin}(N,1/2)\le m),\qquad
 h=1-2m/N,\qquad D=Nh^2 .
$$
We treat $h>0$, $D\to\infty$ and $h\to h_0\in[0,1]$. Thus the threshold is below the mean by many standard deviations.

**Proposed theorem.** There is a constant $0<K(h_0)<\infty$ specified in §§2–4 such that
$$
              \beta_n(N)\sim K(h_0)\,D^2 p_N .                         \tag{1}
$$
In particular for the first time all $N$ coordinates become nonpositive,
$$
              \beta_1(N)\sim K(1)\,N^2 2^{-N}.
$$
The corresponding first spherical Dirichlet eigenvalue is asymptotic to $2K(1)N^3 2^{-N}$ by the standard cone relation $\lambda_1=2\beta(2\beta+N-2)$. See [Humbert and Raschel, Theorem 1](https://arxiv.org/abs/2411.17023) for earlier bounds on this eigenvalue. The exponential rate in $N$ was already known. The equivalent and the full rank range are the targets here.

*Statement in full (verification campaign).* Let $B_1,\dots,B_N$ be independent standard Brownian motions started at a fixed point with at least $n\ge1$ positive coordinates. The survival exponent $\beta_n(N)$ is defined by $\Pr\{\text{at least } n \text{ of } B_1(s),\dots,B_N(s) \text{ are positive for all } s\le t\}=t^{-\beta_n(N)+o(1)}$ as $t\to\infty$ at fixed $N$; it does not depend on the interior starting point ([P10c, §1](p10c-rank-persistence.md#1-a-dimension-free-transfer)). Put $m=n-1$. The theorem concerns any sequence $(N,m)$ with $N\to\infty$, $h=1-2m/N>0$, $D=Nh^2\to\infty$ and $h\to h_0\in[0,1]$; equivalently $(N/2-m)/\sqrt N\to\infty$, the whole lower tail beyond the $\sqrt N$ window treated in [P10c](p10c-rank-persistence.md). The constant is $K(h_0)=\lim_{L\to\infty}H(L)/L\in(0,\infty)$, with $H$ given by (3) for $h_0>0$ and by (4) for $h_0=0$, so $K(0)=4\mathcal H_{1/2}/\pi^2$ with $\mathcal H_{1/2}=\lim_{T\to\infty}T^{-1}\mathbf E\exp\sup_{t\le T}(\sqrt2B_{1/4}(t)-\sqrt t)$ the Pickands constant of index $1/2$. No continuity of $K$ in $h_0$ is claimed. The case $n=1$ is the first time all coordinates are negative (open or closed orthant give the same time almost surely), the problem of [Humbert and Raschel, (1)](https://arxiv.org/pdf/2411.17023#page=1), whose exponent $p_N/2$ in their (2) is $\beta_1(N)$. In the source's notation [Ben-Naim and Krapivsky (2010), §V](https://arxiv.org/abs/1009.0239), $\beta_n(N)$ is the exponent of $S_n(t)$, and the regime here is $z=(n-N/2)/\sqrt N\to-\infty$ jointly with $N$; for $n=1$ the source's cone approximation predicts $\beta_1\sim e^{-CN}$ with $C=-\ln\sin\tfrac12\approx0.735$ (its Eq. (21)).

## 1. Short windows

Let $R_N(t)$ count positive coordinates of $N$ independent stationary Ornstein–Uhlenbeck processes with correlation $e^{-|t|/2}$. Write $P_N(T)$ for the chance that $R_N\le m$ somewhere on $[0,T]$. We first find the finite positive limit
$$
              H(L)=\lim_N P_N(L/D^2)/p_N,\quad L>0.                  \tag{2}
$$
It is at least one, nondecreasing and subadditive by stationarity. Write
$$
 q(s)=\pi^{-1}\arccos(e^{-s/2}).
$$
A single coordinate changes sign between two fixed times separated by $s$ with probability $q(s)$ by the Gaussian quadrant formula, equally for either starting sign. It hits zero in that time with probability $2q(s)$ by the reflection principle after the Brownian time change. In particular $q(s)\sim\sqrt s/\pi$ at zero. Simultaneous zeros of different coordinates are almost surely absent and a path has no zero local extremum almost surely. We may always use dense time sets including endpoints.

## 2. A fixed fractional gap, including the orthant

Suppose $h_0>0$. Put $\rho=(1-h_0)/2$, $r=\rho/(1-\rho)$ and $b=\sqrt L/(\pi h_0^2)$. We claim
$$
 H(L)= e^{2h_0 b}\sum_{d\ge0}(1-r)r^d
              \Pr\{\min_{0\le s\le L} Z(s)\le d\},                    \tag{3}
$$
with all geometric mass at zero for $r=0$. To form $Z$, take a Poisson number of paths of mean $4(1-\rho)b$. Draw each path $x+B(s)$ independently on $[0,L]$ from Lebesgue measure $dx$ times standard Brownian law restricted to a hit of zero and normalized. The total restricted mass is $2\sqrt{2L/\pi}$ by reflection. Let $Z(s)$ count these paths that are positive at $s$.

Indeed set $q=q(L/D^2)$. Each coordinate is permanently positive on the window with probability $1/2-q$, permanently negative with the same probability and crossing with probability $2q$. Write $A$ for the number permanently positive. For fixed $d\ge0$,
$$
 \frac{\Pr(A=m-d)}{p_N}\ \longrightarrow\
       e^{2h_0 b}(1-r)r^d
$$
with impossible terms zero. The binomial mass at $m$ changes by the factor $(1-2q)^m(1+2q)^{N-m}\to e^{2h_0 b}$, and the successive downward ratios tend to $r$ when $\rho>0$, and are bounded by a sequence tending to zero when $\rho=0$. They are uniformly bounded below one in either case, giving summable domination.

Given $A=m-d$, among the remaining coordinates the number crossing is binomial with parameters $N-m+d$ and $2q/(1/2+q)$, giving the stated Poisson limit. Their paths have exactly the conditional single-path law. To see convergence of the signs, multiply each coordinate by $D e^{t/2}$ at time $t$ and change to time $s=D^2(e^t-1)$. The resulting paths have the form $x+B(s)$, with initial density $\varphi(x/D)/D$, where $\varphi$ is the standard normal density. The transformed interval length tends to $L$. Scale time and space by Brownian scaling to restore length $L$ without changing signs. Conditional on crossing, the new density relative to the restricted measure above tends, after normalization, to a constant in $L^1$ by dominated convergence. Thus convergence holds in total variation for the transformed paths and even the hitting event transfers. This proves (3).

## 3. A vanishing fractional gap

Suppose $h_0=0$. We get the fractional Brownian expression
$$
 H(L)=\mathbf E\exp\left(\sup_{0\le s\le L}
             \left\{\frac2{\sqrt\pi}B_{1/4}(s)-\frac2\pi\sqrt s\right\}\right), \tag{4}
$$
where $B_{1/4}$ is standard fractional Brownian motion of Hurst parameter $1/4$, with increment variance $|s-t|^{1/2}$. Thus $K(0)$ will be $4/\pi^2$ times the usual Pickands constant of index $1/2$.

Condition on $R_N(0)=j$, fixing the identities of the positives by symmetry. If $h(j-m)\to y\in\mathbb R$, the process
$$
              h(R_N(s/D^2)-j)
$$
converges on $[0,L]$ to $\pi^{-1/2}B_{1/4}(s)+\sqrt s/\pi$. The mean is $h(N-2j)q(s/D^2)$, giving the drift uniformly. For either initial sign the probability of a sign difference at scaled times $s,t$ is $q(|s-t|/D^2)$ by reflection symmetry of the entire path. Subtracting the squared mean difference costs $O_L(D^{-2})$ per coordinate in the variance. Thus the centered increment variance converges to $\sqrt{|s-t|}/\pi$, and the finite-dimensional central limit theorem applies by boundedness of each summand by $O(h)$.

Here are uniform tightness and tail details. In either initial-sign group of size $l$, let $M$ count paths hitting zero on the window. It is binomial of mean $\mu_l=2l q(L/D^2)\le C_L/h^2$. Only these paths contribute to the change in count. Conditional on $M$ their changes are iid functions with absolute value at most one. For a scaled subinterval of length $\delta$, the probability a crossing path hits zero there is at most
$$
           2q(\delta/D^2)/(2q(L/D^2))\le C_L\sqrt\delta.
$$
This uses symmetry to remove conditioning on initial sign. Consequently the brackets of infimum and supremum for a time mesh of size $\delta$ have squared $L^2$ width at most $C_L\sqrt\delta$, uniformly in $N$. The conditional expected supremum of the centered sum is $O_L(\sqrt M)$ and the expected modulus of that sum divided by $\sqrt M$ tends to zero as the mesh shrinks and $M\to\infty$.

For an elementary verification of these two estimates, telescope along nested dyadic time meshes down to level $J=\lceil 4\log_2(2M)\rceil$ for $M\ge1$. At level $i$ there are $O(2^i)$ differences of neighboring mesh evaluations, with variance per path $O_L(2^{-i/2})$. Bernstein's inequality and integration of the union bound give expected maximum of the centered sums
$$
            O_L(\sqrt{M(i+1)}\,2^{-i/4}+i+1).
$$
At the final mesh the same estimate applies to centered bracket widths, with an additional $O_L(M2^{-J/2})$ for the uncentered remainder. Sum from the coarsest level for the first estimate, or from the target mesh level for the modulus, including neighboring cells. The linear terms sum to $O(\log^2(2M))=o(\sqrt M)$. This proves both estimates.

Returning to the unconditional group centering adds $M-\mu_l$ times the conditional mean function, uniformly bounded and uniformly Hölder of exponent $1/2$ by the bracket estimate. Since $h\sqrt{\mu_l}$ is bounded, this proves tightness. For bounded $M$ the fluctuations of the conditional sum multiplied by $h$ vanish. Moreover for the combined process and **every** fixed $b>0$,
$$
 \sup_{N\ {\rm large},\,j}
 \mathbf E_j\exp\!\left(bh\sup_{s\le L}
       |R_N(s/D^2)-\mathbf E_j R_N(s/D^2)|\right)<\infty.           \tag{5}
$$
Indeed conditional bounded differences gives an exponential moment for the centered-sum supremum at parameter $bh$ bounded by $\exp(C_L b h\sqrt M+C b^2 h^2 M)$. The additional term costs at most $\exp(bh|M-\mu_l|)$. Cauchy–Schwarz and the binomial moment formula bound these expectations uniformly since $h^2\mu_l=O_L(1)$. This argument works in each initial-sign group.

Write $w_j=\Pr(R_N(0)=j)$. The binomial ratios give
$$
 w_m/p_N\sim2h,\qquad w_j/w_m\to e^{2y}\quad\text{if } h(j-m)\to y.
$$
Indeed the log successive ratio near $m$ is $2h+o(h)$ uniformly on bounded scaled sets because $Nh^2\to\infty$, and below $m$ the masses decay at least geometrically with ratio $e^{-2h}$. This also proves the first assertion by a Riemann sum. Above $m$ we have $w_j/p_N\le C h e^{3h(j-m)}$. For $j>m$ the mean count stays at least $m+(j-m)/2$ on the window for large $N$, since it moves toward $N/2$ by fraction $2q(s/D^2)$. By (5) the chance of hitting from such $j$ is at most $C_{b,L} e^{-bh(j-m)/2}$ for arbitrary fixed $b$. In particular the chance of hitting **and** starting above $m+v/h$ is at most $C_L p_N e^{-v}$ for $v\ge0$.

Thus summing the conditional limits, with integrable domination on the scaled mesh and excluding at most countably many discontinuity levels of the limiting minimum, gives
$$
 \int_{\mathbb R}2e^{2y}\Pr\left\{y+
    \inf_{s\le L}(\pi^{-1/2}B_{1/4}(s)+\sqrt s/\pi)\le0\right\}\,dy .
$$
Integration and symmetry give (4).

## 4. Separating windows

For fixed $T>0$ consider two windows of length $D^{-2}$ with start times separated by $l/D^2\le T$. For $l\ge1$ we have
$$
 \Pr(\text{hit in both windows})\le C_T p_N e^{-c_T\sqrt l}.         \tag{6}
$$
Constants may depend on the limiting regime. Write $q_l=q(l/D^2)\asymp_T\sqrt l/D$.

First let $h_0=0$. Consider just the two initial counts $U,V$. Given $U=j$, $V-j$ is the difference of independent binomials of sizes $N-j,j$ with common success probability $q_l$. Put $B=N h^2 q_l\asymp_T\sqrt l$. Choose a small fixed $\epsilon>0$. By §3 for $L=1$, the chance of hitting in either window while its own initial count exceeds $m+\epsilon B/h$ is at most $C p_N e^{-\epsilon B}$. Also
$$
 \Pr(U<m-B/(4h))\le C p_N e^{-B/2}
$$
by the downward binomial ratios. For $m-B/(4h)\le j\le m+\epsilon B/h$ the conditional mean of $V$ is
$$
 m+(j-m)(1-2q_l)+B/h\ge m+3B/(4h).
$$
The variance is at most $Nq_l=B/h^2$. Bernstein gives conditional probability at most $e^{-cB}$ of $V\le m+\epsilon B/h$ with $c>0$ uniform for $\epsilon\le1/4$. The chance of the indicated range of $U$ is at most $C p_N e^{3\epsilon B}$ by §3. Choosing $\epsilon<c/6$ proves (6).

For $h_0>0$ use the two counts $U,V$ of permanently positive coordinates in the respective windows. Both must be at most $m$. For a single coordinate the two indicators have common success probability $p=1/2-q(1/D^2)$ and mismatch probability in each direction $v=q_l/2+O(1/D)$ by comparison with the initial signs. Thus $v\asymp_T\sqrt l/D$ for all sufficiently large $l$. Smaller $l$ are covered by (2). Given $U=j\le m$, the difference $V-j$ is the difference of independent binomials with parameters $(N-j,v/(1-p))$ and $(j,v/p)$. Its mean is $v(Np-j)/(p(1-p))\ge cNv$ and its variance is $O(Nv)$. For $j\ge m-cNv/2$, Bernstein gives probability $O(e^{-c'Nv})$ of $V\le m$. The smaller $j$ have total probability $O(p_N e^{-c''Nv})$ by the geometric domination in §2. Since $Nv\asymp_T\sqrt l$ this proves (6).

By subadditivity
$$
 K(h_0)=\inf_{L>0} H(L)/L=\lim_{L\to\infty}H(L)/L<\infty.
$$
We now prove
$$
                   P_N(T)/(T D^2p_N)\longrightarrow K(h_0).         \tag{7}
$$
Covering by length $L/D^2$ windows gives the upper limit. For the lower limit take large integer $L$, $g=\lceil\sqrt L\rceil$, and pack windows of length $L/D^2$ separated by gaps $g/D^2$. Each splits into $L$ unit windows on the scaled clock. By (6), the sum of pair probabilities per packed window with all later ones is at most
$$
             C_T p_N L\sum_{l\ge g}e^{-c_T\sqrt l}=o_L(1)p_N .
$$
Two-term inclusion-exclusion gives lower limit at least $(H(L)-o_L(1))/(L+g)$. Let $L\to\infty$. This also proves positivity, by taking a single fixed large $L$ with $H(L)\ge1$ in the lower bound for $T=1$.

Finally $D^2p_N\to0$ by Hoeffding. Apply [the transfer inequality](p10c-rank-persistence.md#1-a-dimension-free-transfer) to $Q_N(T)=1-P_N(T)$, divide by $D^2p_N$ and send $T$ to infinity. This gives (1). $\square$

## 5. Joint time and dimension limits

Put $r_N=K(h_0)D^2p_N$. From the stationary start, [the transfer inequality](p10c-rank-persistence.md#1-a-dimension-free-transfer) and (1) give survival to logarithmic time $T_N$ tending to $e^{-s}$ whenever $r_N T_N\to s\in[0,\infty]$. We take $e^{-\infty}=0$.

For deterministic Brownian starts $x_{i,N}\in[a,b]\subset(0,\infty)$, the corresponding statement at physical time $t_N$ is
$$
 r_N\big(\log(1+t_N)-\log N\big)_+\longrightarrow s
 \quad\Longrightarrow\quad
 \Pr\{\text{survive through }t_N\}\longrightarrow e^{-s}.      \tag{8}
$$
This holds throughout the full range of the theorem, including $h_0=0$. In the orthant case $r_N\log N\to0$, so one can omit the delay there.

**Early times.** We first give a bound useful also in the central window. For any fixed $C\ge0$, uniformly for counts $n\le N/2+C\sqrt N$ and sufficiently large $A$,
$$
 \Pr\{\text{failure by }N e^{-A}\}
 \le C_1 e^{-c_1 N}+C_1\exp(-c_1 e^A).                         \tag{9}
$$
The constants may depend on $a,C$. Decreasing all starts to $a$ can only increase failure. Choose $u_0>0$ so small that each particle stays positive throughout $[0,e u_0]$ with probability at least $3/4$. The binomial tail on this interval is exponentially small.

On any $[u,eu]$ with $u\ge u_0$, the expected positive count at every time exceeds $N/2$ by at least $cN/\sqrt u$, by the normal distribution. The expected supremum of the absolute deviations from the time-dependent mean is at most $C'\sqrt N$, uniformly in $u$. Indeed after rescaling to $[1,e]$ these indicators test Brownian motion against $-a/\sqrt u$. The probability of a hit of that level on a subinterval of length $\delta$ is $O(\sqrt\delta)$ by the bounded starting density and the expected maximum displacement. The dyadic mesh proof in §3 with $M=N$ and this hit estimate gives the asserted bound. Changing one path changes the supremum by at most one. For $u\le Ne^{-A}$, the bounded differences inequality now gives failure probability at most $\exp(-c'N/u)$ on this block once $A$ is large. Sum over $u=u_0 e^j$, $j\ge0$, up to $Ne^{-A}$. The exponents grow geometrically going backwards, giving (9).

**Transition to equilibrium.** Take $A=A_N\to\infty$ with $A=o(\log N)$ and $r_N A\to0$. This is possible since $r_N\to0$. On $[Ne^{-A},Ne^A]$ use the same Brownian paths with the initial offsets removed. Their signs form the stationary problem in time $\log t$, since $e^{-v/2}B_i(e^v)$ are independent stationary Ornstein–Uhlenbeck processes. Failure for the original paths implies failure for the unshifted ones on this interval, of probability at most $\lceil 2A\rceil P_N(1)=o(1)$ by (7). Together with (9) this shows that failure before $t_*=Ne^A$ is negligible.

At $t_*$, the vector of positions divided by $\sqrt{t_*}$ has independent unit-variance Gaussian entries with means $x_{i,N}/\sqrt{t_*}$. Its relative entropy against standard Gaussian measure is at most $b^2 e^{-A}/2$, so the total variation distance tends to zero by Pinsker's inequality. This uses the unconditioned law, since dropping the earlier survival requirement costs $o(1)$. For later times the normalized coordinates evolve by the same Ornstein–Uhlenbeck transition law in logarithmic time. Thus the desired probability differs by $o(1)$ from stationary survival for $(\log(t_N/t_*))_+$, taken to be zero duration when $t_N\le t_*$. For zero duration the stationary survival probability is $1-p_N\to1$. The difference between the two durations in (8) and this comparison is at most $A+1$, negligible after multiplication by $r_N$. This proves (8).

See also the [uniform relative estimate for the orthant](supporting/ranks/orthant.md) for all times and arbitrary nonnegative starts other than the zero vector.

For the associated occupation problem see [the uniform profile](p10e-occupation-times.md).

The same constant $K(1)$ governs [first reversal of particle order](p10h-reversal.md). A [test on the faces](supporting/inversions/separate.md) gives $K(1)\ge 1/(\pi^2/2+\pi)$.

## Prior work and what is new

* **Orthant case.** [Humbert and Raschel, *On the first hitting time of a high-dimensional orthant*, arXiv:2411.17023, Theorem 1 and Corollary 2](https://arxiv.org/pdf/2411.17023#page=2), Electron. Commun. Probab. 30 (2025), [doi:10.1214/25-ECP688](https://doi.org/10.1214/25-ECP688), prove $\log\lambda_1/N\to\log\tfrac12$ and $cN2^{-N}\le\lambda_1\le CN^3 2^{-N}$ for the Dirichlet eigenvalue of the complement of the orthant on the sphere, and $p_N\sim\lambda_1/N$. In the notation here this is $c'2^{-N}\le\beta_1(N)\le C'N^22^{-N}$. The theorem above shows that their upper order is the true one and identifies the limiting coefficient $K(1)$. Their introduction (p. 3) lists the joint limit $N,t\to\infty$ as an open problem; §5 treats it for deterministic starts in a fixed compact subset of $(0,\infty)$, and the [supporting orthant note](supporting/ranks/orthant.md) for all nonnegative starts. Their Theorem 1 already shows that the rate $C=-\ln\sin\tfrac12$ of the cone prediction (21) of [Ben-Naim and Krapivsky (2010)](https://arxiv.org/abs/1009.0239) is not the true rate $\ln2$.
* **Ingredients that are not new.** The cone relation $\lambda_1=2\beta(2\beta+N-2)$ is (3) of Humbert and Raschel, from [Bañuelos and Smits (1997)](https://doi.org/10.1007/s004400050111) and DeBlassie (1987). The sign-change probability $q$ is Sheppard's quadrant formula; the limit (4) is the classical Pickands constant of index $1/2$ ([Pickands (1969)](https://doi.org/10.1090/S0002-9947-1969-0250367-X)); Bernstein's and the bounded-differences inequalities, Pinsker's inequality and Fekete's subadditivity lemma are standard. The transfer between exponents and finite-time stationary survival is [P10c, §1](p10c-rank-persistence.md#1-a-dimension-free-transfer).
* **What this writeup adds.** The equivalent $\beta_n(N)\sim K(h_0)D^2p_N$ throughout the lower tail of the origin problem, with $K(h_0)$ given by a Poisson cloud of sign-changing Brownian paths for $h_0>0$ and by $4/\pi^2$ times the Pickands constant $\mathcal H_{1/2}$ for $h_0=0$; in particular $\beta_1(N)\sim K(1)N^22^{-N}$ and $\lambda_1\sim2K(1)N^32^{-N}$ for the orthant; and the joint time–dimension limit (8). The campaign review found no earlier statement of these equivalents (searches in the [report](../../review/reports/r017.md#5-prior-work)). The value of $K(1)$ is not determined.

**Reproducibility.** The proof uses no computation and none is bundled.

## Reviewed companion from the December campaign

P10d already gave exact sharp orthant spherical eigenvalue; new exact cube potential endpoint Hölder application with exponent alpha=2 beta. Alternate rare-event derivation is not a new rank; K1643 short proof included. See [mazya-cube-holder-orthant-exponent](supporting/mazya-cube-holder-orthant-exponent.md); [mazya-cube-holder-p10d-corollary](supporting/mazya-cube-holder-p10d-corollary.md).

## Reviewed companion from the December campaign

Short corollary giving the exact cube potential endpoint application; same upgraded package as K0752, not a separate rank. See [mazya-cube-holder-p10d-corollary](supporting/mazya-cube-holder-p10d-corollary.md).
