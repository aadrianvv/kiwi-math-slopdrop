# R007: a Gaussian reserve that smooths the untruncated macroscopic endpoint

**Proof status:** mathematical assembly using separately verified couplings, not yet one joined Lean theorem or a badge for R007. This addresses a specific gap: atomlessness on every fixed cap does not imply atomlessness when the cap expands. The argument below has no cap-width-dependent loss. It concerns a signed partition row before exact-size conditioning, not a simultaneous conditioning of two areas.

## Claim

Let $H_k=\sum_i\min(i,k)(Y_i-X_i)$ for two independent Boltzmann wings at temperature $M$; their geometric tail parameters are $e^{-i/M}$. Fix $a>0$, any nonempty deterministic set $D_M\subseteq [aM,d]\cap\mathbb N$, and arbitrary deterministic offsets $b_k$. Write $B_M=\min_{k\in D_M}(H_k/M^{3/2}-b_k)$. In the physical coupling, let $A$ be acceptance at a nonnegative reference wall. Uniformly in the wall and offsets, for all fixed $\epsilon>0,\delta\ge0$,
$$
\sup_u P(A,\ |B_M-u|\le\delta)
\le P(A)\big[C_a(\delta+\epsilon)+o_{a,\epsilon}(1)\big].
$$
The window must contain a complete dyadic packet below $aM$, as it does eventually for the full arrays in this regime. There is no factor $|D_M|$.

## Replace just one packet

Choose a power of two $L$ with $a/8\le L/M\le a/4$. Every tested cut sees indices $L,\ldots,2L-1$ with weight exactly $i$. This packet therefore enters *all* the cuts through the same scalar. On the existing independent-packet construction, replace only this scalar by its variance-matched Gaussian sum
$$
S_M=\sqrt2\int_{L/M}^{2L/M}\sigma_M(x)\,dW(x),\qquad \sigma(x)=x/(2\sinh(x/2)).
$$
Here $W$ is the rescaled physical difference white-noise channel and $\sigma_M(x)=\sigma(i/M)$ on its $i$th physical cell. Fix either of the standard adjacent-endpoint cell conventions throughout; the compact subintervals below are strict, so a one-cell shift at the packet boundaries is immaterial. The normalization follows from $i(Y_i-X_i)/M^{3/2}=(i/M)(Y_i-X_i)/\sqrt M$ and $\operatorname{Var}[(i/M)X_i]=\sigma(i/M)^2$. Write the resulting minimum as $V_M+S_M$. The remaining term $V_M$ uses only other packets and their independent auxiliaries, *before* imposing any wall.

The retained-wall one-packet estimate, with the original sampler and conditional local moment comparison (5), gives
$$
P(A,\ |B_M-V_M-S_M|>\epsilon)=o_{a,\epsilon}(1)P(A).
$$
Indeed the unnormalized physical packet discrepancy is of order $L^{1/2-1/192}$ in uniformly high moments, and is divided by $\sqrt M$. This bill is paid under the full wall, before deleting any tests.

## Exhibit a normal invisible to every exterior monitor

Outside the log interval of the chosen packet, each reference load $\min(1,t/x)$ restricts to that packet as a multiple either of $1$ or of $1/x$. Let $A_{\rm out}$ drop just this packet's interior monitoring. Its log length is $\log 2$, so the one-unit deletion bound gives $P(A_{\rm out})\le C_0 P(A)$ with $C_0$ independent of window and nonnegative baseline.

To avoid moving projections take one of **two fixed rescaled physical subintervals**:
* if $a/8\le L/M\le3a/16$, take $I=(a/5,6a/25)$;
* if $3a/16\le L/M\le a/4$, take $I=(7a/25,a/3)$.

Both lie strictly inside the corresponding packet. In $L^2(I,dx)$, put $h=\sigma-\operatorname{proj}_{\operatorname{span}(1,1/x)}\sigma$. It is nonzero: otherwise continuity gives $\sigma(x)=A_0+B_0/x$ throughout $I$. Clearing denominators, the real analytic functions $x^2$ and $2(A_0x+B_0)\sinh(x/2)$ coincide throughout $\mathbb R$. Evaluations at $1$ and $-1$ give $B_0=0$; evaluating at $2$ and using $\sinh(1)=2\sinh(1/2)\cosh(1/2)$ would give $\cosh(1/2)=1$. Thus $\langle \sigma,h\rangle=\|h\|^2>0$.

Extend $h$ by zero. The variable $Z=W(h/\|h\|)$ is a standard normal, independent jointly of the sheet on $h^\perp$, other independent channels, and independent auxiliary draws. Since the exterior loads are orthogonal to $h$, $A_{\rm out}$ is measurable with respect to that data, as is $V_M$. No claim about independence *under the undeleted wall* is used.

There is no need to divide an absolute Riemann-error probability by a rare survival probability: the actual **piecewise** Gaussian sum satisfies
$$
S_M=\alpha_M Z+S_M^\perp,\qquad
\alpha_M=\sqrt2\,\langle \sigma_M,h\rangle/\|h\|.
$$
Uniform convergence $\sigma_M\to\sigma$ on the two fixed inner intervals gives $|\alpha_M|\ge\|h\|/\sqrt2$ eventually. For the two alternatives this leaves one positive lower bound depending only on $a$. Independently conditioning on the complementary data now yields
$$
P(A_{\rm out},|V_M+S_M-u|\le\eta)
\le {2\eta\over\sqrt{2\pi}|\alpha_M|}\,P(A_{\rm out}).
$$
Take $\eta=\delta+\epsilon$, use the deletion price, and include the coupling error. The claimed bound follows. Since the bound is uniform in the number of cuts and in the amount of the early profile retained, it survives the endpoint-truncation limit.

## Inputs and boundary of the claim

The literal cut identity is in R007/ExactEndpointPacket, the exact variances are in PhysicalCellScale and PhysicalVarianceRiemann, and the geometric product-packet comparison and Gaussian deletion estimates are in the R007 coupling modules. The result is a boundary regularity input for the sharp one-partition sign asymptotic. It is not that asymptotic on its own. In particular nothing here gives a two-size local limit conditional on comparison, or independence of the compared endpoint events.