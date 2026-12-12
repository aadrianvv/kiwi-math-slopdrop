# Inversions below the central window

Keep the notation $b_m(N),\mu_N,\sigma_N,J$ of [the central result](inversion.md). We study thresholds below the window in [Ben-Naim (2010), Eqs. (27)–(29)](https://arxiv.org/abs/1010.2563). Write $d=\mu_N-m$. The following three regimes cover the lower side outside the window, up to subsequences.

1. If $d/\sigma_N\to\infty$ and $d=o(N^2)$, then $b_m(N)\sim d^2/(8J\sigma_N^2)$.
2. If $m/N^2\to\alpha\in(0,1/4)$, then $b_m(N)/N\to\mathcal E(\alpha)\in(0,\infty)$, given by the variational problem in §2.
3. If $1\le m=o(N^2)$, then $b_m(N)\asymp N^3/(N+m)$ with absolute constants. For $1\le m=o(N)$ we obtain $b_m(N)\sim N^2/4$ in §4. At $m=1$ the classical ordered-chamber exponent is $N(N-1)/4$.

We use the Gaussian variational characterization from the [rank argument](../ranks/ranks.md), with $\gamma$ denoting standard Gaussian measure on the line. The energy identity below uses the standard killed Dirichlet form on an open Lipschitz domain, the closure of the gradient form on smooth compactly supported functions. The principal eigenfunction $F\ge0$, extended by zero to the whole space, satisfies
$$
 \int F^2 d\gamma^N=1,\qquad
 b=b_m(N)=\tfrac12\int|\nabla F|^2d\gamma^N,\qquad
 D(F^2\gamma^N\|\gamma^N)\le4b .
$$
Here $D$ denotes relative entropy and the last bound is the Gaussian log-Sobolev inequality. Smooth functions supported in the interior give upper tests via the Rayleigh quotient. Write $\mathbf E_F$ for expectation under $F^2\gamma^N$, $\mathbf E$ for the original law. Gaussian integration by parts and the entropy bound apply by ordinary Sobolev approximation. In particular
$$
 \mathbf E_F\sum_i X_i^2\le C(N+b)
$$
by testing relative entropy against $\sum_i X_i^2/4$.

## 1. Moderate deviations

Put $w_i=N+1-2i$, $W=\sum_i w_i^2$, $f(x)=\Phi(x)-1/2$, and write
$$
 I-\mu_N=\sum_i w_i f(X_i)+D_N.
$$
Here $D_N$ is the degenerate pair sum of the central proof. For the one-coordinate stationary Ornstein–Uhlenbeck semigroup $P_s$ put
$$
 U=\int_0^\infty P_s f\,ds,\qquad
 I_0=\langle f,U\rangle=\int_0^\infty R(s)\,ds/12=J/6 .
$$
By the Gaussian spectral gap the integral converges in $L^2$, and $\langle f,g\rangle=\frac12\langle U',g'\rangle$ for Gaussian Sobolev functions. The derivative $U'$ is bounded since $\|(P_s f)'\|_\infty\le e^{-s/2}\|f'\|_\infty$. Also $W\sim12\sigma_N^2$.

### Upper bound

Use independent stationary paths on $[-A,T+A]$, for fixed $A,T>0$. Put
$$
 Y_i=\int_{-A}^{T+A} f(X_i(s))ds,\qquad
 I_A=\int_0^A R(s)ds/12,\qquad
 \theta=\frac{(1+\epsilon)d}{2I_A W}.
$$
Tilt each path by the probability density $1-\theta w_iY_i$. These densities converge uniformly to one since $d=o(N^2)$. The expected value of the linear part at each time in $[0,T]$ is then at most $-(1+\epsilon)d$ by covariance integration. Each bounded degenerate pair kernel has expectation under the tilt of size $O_{A,T}(\theta^2 |w_i w_j|)$ by cancellation of the constant and linear terms, so their total is $O_{A,T}(\theta^2 N^4)=o(d)$.

The expected supremum on $[0,T]$ of the fluctuations about the tilted mean is $O_{A,T}(N^{3/2})$. To see this, decompose all pairs into $O(N)$ matchings, for instance by a greedy edge coloring with $2N$ colors. Within each matching the indicator paths are independent. Each has probability $O(\sqrt h)$ of a change on any subinterval of length $h\le1$, by the bounded tilts and the stationary Gaussian difference process. For completeness, on a unit interval split into dyadic meshes down to level $L=\lceil4\log_2(2N)\rceil$. At level $j$ the largest absolute centered increment of the sum between adjacent mesh points has expectation
$$
 O\big(\sqrt{N(j+1)}2^{-j/4}+j+1\big)
$$
by Bernstein's inequality and integration of the union bound over $2^j$ edges. The same estimate at the last level applies to the counts of pairs with any tie in a cell, after adding $O(N2^{-L/2})$ for the mean. These bound the unobserved variation. Summing along the dyadic ancestors and including the initial fluctuation gives $O(\sqrt N)$ per matching. Consequently the tilted survival probability tends to one since $d\gg N^{3/2}$ with diverging ratio.

The entropy cost is at most $(1+o(1))\theta^2 W(T+2A)I_0$ by Taylor expansion and $\mathbf E Y_i^2\le2(T+2A)I_0$. As in §3 of the central proof, projection to the survival indicator and the transfer inequality give
$$
 \limsup \frac{bW}{d^2}\le
        \frac{(1+\epsilon)^2(T+2A)I_0}{4T I_A^2}.
$$
Let $T\to\infty$, then $A\to\infty$, $\epsilon\downarrow0$. This gives the upper bound $b\le(1+o(1))d^2/(4I_0W)$.

### Lower bound

We first show $\mathbf E\exp(c|D_N|/N)\le C$ for absolute constants. For even $p\le N$, expand $D_N^p$ as in the central proof. There are at most $p$ distinct indices in nonzero terms, so
$$
 \mathbf E |D_N|^p\le C^p\sum_{j=1}^p\binom Nj j^{2p}
                    \le (C' Np)^p.
$$
Indeed $N^j j^{2p-j}\le N^p p^p$ when $j\le p\le N$. For $p>N$ use $|D_N|\ll N^2$. The moment bounds give the exponential estimate by the series expansion. Relative entropy thus gives
$$
 \mathbf E_F|D_N|\le CN(b+1)=o(d)
$$
by the upper estimate and $d=o(N^2)$. As $I<m$ on the support, the linear part has negative expectation of magnitude at least $d-o(d)$.

Since $b=o(N)$,
$$
 \mathbf E_F\sum_i w_i^2 U'(X_i)^2=(2I_0+o(1))W.
$$
Indeed the sum of the marginal relative entropies is at most $4b$ by entropy subadditivity. Apply Pinsker and Cauchy–Schwarz, using boundedness of $U'$, $\sum_i w_i^4=O(W^2/N)$ and $\int U'^2d\gamma=2I_0$. Finally Gaussian integration by parts gives
$$
 d-o(d)\le\left|\int F\sum_i w_i U'(X_i)\partial_i F\,d\gamma^N\right|
          \le \sqrt{2b(2I_0+o(1))W}.
$$
This proves the equivalent.

## 2. A fixed fraction of all possible inversions

Let $\pi$ be a probability on $[0,1]\times\mathbb R$ with uniform first marginal. Define
$$
 \mathcal I(\pi)=(\pi\otimes\pi)\{((s,x),(t,y)):s<t,\ x>y\}.
$$
Our answer is
$$
 \mathcal E(\alpha)=\inf_{\mathcal I(\pi)\le\alpha}
      \frac12\int_0^1\int |f_s'(x)|^2\,d\gamma(x)ds,
 \qquad \pi(ds,dx)=ds\, f_s(x)^2\gamma(dx),                          \tag{1}
$$
where $f_s$ are nonnegative normalized Gaussian Sobolev functions for almost all $s$ and candidates without such densities have infinite energy. The infimum is finite: use sufficiently many equal successive groups of $s$ and put each group's density on its own compact interval in increasing order. Only pairs within groups can contribute. It is positive: if energy tends to zero then the spectral gap gives convergence of $f_s$ to one in integrated squared norm by nonnegativity and normalization, hence $\mathcal I\to1/4$ by total variation.

### Upper bound

In (1) one may impose $\mathcal I<\alpha$. Indeed shifting the conditional distributions to the right by $\epsilon s$ has energy tending to the original energy. The new square-root density is $f_s(x-\epsilon s)\sqrt{\varphi(x-\epsilon s)/\varphi(x)}$, and in its derivative the only additional term inside the weight is $(\epsilon s/2)f_s(x-\epsilon s)$. The shift strictly decreases $\mathcal I$ for every $\epsilon>0$. A positive measure of pairs $s<t$ have conditional Lebesgue densities positive on a common set of positive measure, by Fubini applied to their positivity sets in a sufficiently large bounded interval. For each such pair $0<x-y<\epsilon(t-s)$ occurs with positive conditional probability by subdividing that interval finely. No pair gains an inversion.

Approximate the densities by averaging $f_s^2$ over successive equal short intervals of $s$, taking square roots again. This converges in integrated $L^1$ for the densities by dyadic conditional expectations. The energy cannot increase, by differentiation of a Hilbert-space norm. The resulting finite list of square roots may be approximated in Sobolev norm by smooth compactly supported functions and renormalized. The strict constraint persists by total variation.

Assign these one-dimensional tests to the indices according to $i/N$ and use their product as a trial function. Multiply it by a smooth cutoff of
$$
          N^{-2}\sum_{i<j}\chi(X_i-X_j),
$$
where $0\le\chi\le1$ is smooth, one on the nonnegative axis and zero below $-\delta$. Choose $\delta>0$ small enough that the limiting expectation under the squared product remains strictly below $\alpha$, by dominated convergence. The cutoff equals one up to a slightly higher level and vanishes above a further level still strictly below $\alpha$. This gives a compact interior test for all large $N$. The squared norm tends to one by concentration (changing one variable changes the statistic by at most $1/N$). The gradient acting on the cutoff has norm $O_\delta(N^{-1/2})$ in the squared product measure. Taking the quotient, then approximating the infimum, proves the upper bound.

### Lower bound

Under $F^2\gamma^N$ put $\pi_N=N^{-1}\sum_i\delta_{(i/N,X_i)}$. The bound on second moments and $b=O(N)$ give tightness of the laws of $\pi_N$ as random probability measures. Along a subsequence realizing the lower limit take a weak limit in law $\pi$. Its first marginal is uniform and $\mathcal I(\pi)\le\alpha$ almost surely by lower semicontinuity of the mass of the open set in the definition. Indeed $\mathcal I(\pi_N)=I/N^2$.

For smooth bounded $h=h(s,x)$ of compact spatial support define
$$
  L_h=\partial_x h-xh-2h^2,\qquad
  D_h(\pi)=\int L_h\,d\pi .
$$
Gaussian integration by parts and completing squares give for every bounded smooth field $(H_i)$ with bounded first derivatives
$$
 \frac bN\ge \frac1N\mathbf E_F\sum_i(\partial_i H_i-X_i H_i-2H_i^2).
$$
Take any finite list $h_1,\dots,h_r$, including zero. Form weights $p_j$ proportional to $\exp(\lambda D_{h_j}(\pi_N))$ for fixed $\lambda>0$, and put $H_i=\sum_j p_j h_j(i/N,X_i)$. Each $\partial_i p_j=O_{\lambda,h}(N^{-1})$. By concavity of the negative square and the elementary entropy inequality for these weights, we obtain
$$
 \frac bN\ge\mathbf E_F\max_{j\le r}D_{h_j}(\pi_N)
                    -\frac{\log r}{\lambda}-O_{\lambda,h}(N^{-1}).
$$
Pass to the limit in law, let $\lambda\to\infty$, then exhaust a countable dense list of smooth test functions (in the uniform norm with first derivatives on fixed compact supports). Thus the lower limit is at least $\mathbf E\sup_h D_h(\pi)$.

This supremum is at least the energy in (1). To see this assume it is finite. Optimizing over scalar multiples of $h$ shows the functional $h\mapsto\int(\partial_xh-xh)d\pi$ is bounded on $L^2(\pi)$. Write it as $\int gh\,d\pi$ with $g\in L^2(\pi)$ by density and the Riesz theorem. The supremum is $\int g^2d\pi/8$. Disintegrating and testing products gives the distributional identity $\partial_x\pi_s=-(x+g)\pi_s$ for almost every $s$, first on a countable dense set of spatial tests. On bounded intervals this implies $\pi_s$ has a density of locally bounded variation, by integrating the measure on the right and using that a distribution with zero derivative is constant. The derivative is then locally integrable. Its density relative to $\gamma$, say $p_s$, satisfies $p_s'=-gp_s$. The square root has derivative $-g\sqrt{p_s}/2$, as follows by approximating it locally by $\sqrt{p_s+\epsilon}$ and using dominated convergence for the squared derivatives. Thus the energy is finite and equals $\int g^2d\pi/8$. This proves the claimed lower bound, hence (1).

## 3. Sparse thresholds

Let $r=\max(1,\lfloor m/N\rfloor)$, $q=\lceil N/r\rceil$. Divide the labels in order into groups of size at most $r$. Assign each group a separate ordered interval of length $q^{-1/2}$ with all intervals inside $[-2\sqrt q,2\sqrt q]$. On each interval take a smooth compactly supported bump normalized in Lebesgue squared norm by dilation, and divide it by $\sqrt\varphi$ to obtain the normalized Gaussian test. Its derivative energy is $O(q)$ by differentiating. The product test is supported in the survival cone since pairs within groups number at most $N(r-1)/2<m$. This proves $b\ll Nq\ll N^3/(N+m)$.

For the converse, almost surely under $F^2\gamma^N$ all values are distinct. If $R_i$ is the rank of $X_i$ from smallest upwards then $\sum_i |R_i-i|\le2I<2m$, since adjacent swaps can sort the permutation using exactly $I$ swaps. Set $k=\lceil 32(1+m/N)\rceil=o(N)$ and $B=C\sqrt{1+b/N}$ with sufficiently large absolute $C$. With probability at least $3/4$ all sorted values of ranks between $N/8$ and $7N/8$ lie in $[-B,B]$, by the second moment bound. Use the indices $N/4\le i\le 3N/4$. For each such index predict $X_i$ by the interval between order statistics of **the other coordinates** of ranks $i-k$ and $i+k$. On the specified event the sum of these interval lengths is at most $C' k B$. Indeed in the full order each interval is contained between ranks $i-k$ and $i+k+1$, so each spacing is counted at most $2k+1$ times. At most $2m/k\le N/16$ indices have $|R_i-i|\ge k$, and every other central index is in its predicted interval. Thus for an independent uniform index the probability of being central and inside its prediction of length at most $C''kB/N$ is at least an absolute positive constant.

On the other hand, let $\psi=F\sqrt{\prod_i\varphi(X_i)}$ denote the wave function in Lebesgue space. Then $\sum_i\int|\partial_i\psi|^2\ll N+b$ by the second moment bound. On a slice fixing all other coordinates, the probability integral over the predicted interval of length at most $C'' kB/N$ is at most this length bound times $2\|\psi\|_2\|\partial_i\psi\|_2$, with norms on the slice, by the one-dimensional Sobolev inequality. Integrate and average over indices, using Cauchy–Schwarz. This yields
$$
                   1\ll(kB/N)\sqrt{1+b/N}\ll(k/N)(1+b/N).
$$
Since $k=o(N)$, the required lower bound follows.

## 4. Sublinear inversion budgets

In fact if $1\le m=o(N)$ then
$$
                          b_m(N)\sim N^2/4.
$$
Thus the leading energy of the fully ordered chamber survives even though the number of permitted inversions may diverge. Monotonicity and the classical ordered-chamber exponent give the upper bound. We give a local proof of the lower bound.

Use the unit wave function $\psi$ of §3. Gaussian conjugation, or integration by parts, gives
$$
 b+N/4=\int_{\mathbb R^N}\left(\tfrac12|\nabla\psi|^2
                            +\sum_i X_i^2|\psi|^2/8\right)dX.
$$
We record a finite-dimensional cell estimate. On the unit cube in $r$ variables let $e_r(\kappa)$ be the infimum over unit $L^2$ functions $u\in H^1$ of
$$
             \frac12\int|\nabla u|^2
               +\kappa\int_{\{\text{at least one inversion}\}} |u|^2 .
$$
No boundary condition is imposed on the cube faces. Then
$$
 e_r(\kappa)\uparrow E_r:=\frac{\pi^2}2\sum_{j=0}^{r-1}j^2
                          \qquad(\kappa\to\infty).
$$
Indeed, bounded-energy sequences are precompact in $L^2$ and any limit as the penalty diverges must vanish off the ordered simplex. Lower semicontinuity and the reverse test by such functions give convergence to the constrained infimum. The constrained functions have zero trace on the separating walls. Antisymmetric reflection across those walls, with renormalization, gives an equivalent minimization over antisymmetric functions on the full cube, by the Sobolev gluing property. Conversely their restrictions extend by zero across the walls. In the product cosine basis for the Neumann cube, antisymmetry forces all indices distinct. The smallest energy is $E_r$, attained by antisymmetrizing the first $r$ modes.

Fix $L>1$ and partition the real line into intervals $B$ of length $a=L/\sqrt N$. Split the full configuration space according to each label's interval, ignoring null faces. Write $n_B$ for each cell count in this assignment. Choose $R$ large enough depending on $L$ that $E_R/(2R)\ge L^2/2$. Then take $\kappa$ large enough that $e_r(\kappa)\ge E_r-1$ for every $1\le r\le R$.

For $1\le n_B\le R$ apply the cell estimate to all its labels. For $n_B>R$ split them into disjoint batches of $R$ and one possibly smaller remainder in fixed label order. Apply the estimate to each nonempty batch. These inequalities follow by fixing all coordinates outside the batch, rescaling to unit length and integrating. The penalties are multiplied by $a^{-2}$. The sum of the penalized indicators is at most the total inversion count, hence at most $m$ on the support. The corresponding kinetic lower bounds before subtracting penalties, per unit squared norm in the assignment, are at least
$$
 a^{-2}\begin{cases}
       E_{n_B}-n_B, & n_B\le R,\\
       n_B E_R/(2R)-n_B, & n_B>R.
       \end{cases}
$$
In the second line the complete batches cover at least half the labels. Put $\lambda=N/2$, $V_B=\inf_{x\in B}x^2/8$. The kinetic estimate plus the cell potential therefore gives at least
$$
 \lambda n_B-a^{-2} n_B
     -\sum_{j\ge0}\left(\lambda-V_B-\frac{\pi^2j^2}{2a^2}\right)_+
$$
for either case. Sum over cells and integrate over the assignments to obtain
$$
 b+N/4\ge N^2/2-a^{-2}(N+\kappa m)
     -\sum_B\sum_{j\ge0}\left(\lambda-V_B-\frac{\pi^2j^2}{2a^2}\right)_+.
$$
The double sum divided by $N^2$ tends, at fixed $L$, to
$$
       \frac1L\int_{-2}^2\sum_{j\ge0}
       \left(\frac12-\frac{y^2}8-\frac{\pi^2(j/L)^2}2\right)_+dy,
$$
by Riemann summation with $y=x/\sqrt N$. Replacing the sum divided by $L$ by its integral over $j/L\ge0$ costs $O(1/L)$ by monotonicity. The resulting double integral is $1/4$, by polar coordinates after scaling the two variables by $1/2$ and $\pi$. Since $m=o(N)$, taking $N\to\infty$ and then $L\to\infty$ gives the lower bound.
