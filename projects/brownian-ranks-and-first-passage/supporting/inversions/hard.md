# Inversions below the central window

Keep the notation $b_m(N),\mu_N,\sigma_N,J$ of [the central result](../../p10g-inversions.md). We study thresholds below the window in [Ben-Naim (2010), Eqs. (27)–(29)](https://arxiv.org/abs/1010.2563). Write $d=\mu_N-m$. The following three regimes cover the lower side outside the window, up to subsequences.

1. If $d/\sigma_N\to\infty$ and $d=o(N^2)$, then $b_m(N)\sim d^2/(8J\sigma_N^2)$.
2. If $m/N^2\to\alpha\in(0,1/4)$, then $b_m(N)/N\to\mathcal E(\alpha)\in(0,\infty)$, given by the variational problem in §2.
3. If $1\le m=o(N^2)$, then $b_m(N)\asymp N^3/(N+m)$ with absolute constants. For $1\le m=o(N)$ we obtain $b_m(N)\sim N^2/4$ in §4. For $m/N\to a\in(0,\infty)$ the limit of $b_m(N)/N^2$ is $F(a)$, and for $m/N\to\infty$ with $m=o(N^2)$ we get $b_m(N)\sim C_*N^3/m$. See §§5–6 for these limits and variational formulas. At $m=1$ the classical ordered-chamber exponent is $N(N-1)/4$.

We use the Gaussian variational characterization from the [rank argument](../../p10c-rank-persistence.md), with $\gamma$ denoting standard Gaussian measure on the line. The energy identity below uses the standard killed Dirichlet form on an open Lipschitz domain, the closure of the gradient form on smooth compactly supported functions. The principal eigenfunction $F\ge0$, extended by zero to the whole space, satisfies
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
where $f_s$ are nonnegative normalized Gaussian Sobolev functions for almost all $s$ and candidates without such densities have infinite energy. To see finiteness, use sufficiently many equal successive groups of $s$ and put each group's density on its own compact interval in increasing order. Only pairs within groups can contribute. For positivity, observe that if energy tends to zero then the spectral gap gives convergence of $f_s$ to one in integrated squared norm by nonnegativity and normalization, hence $\mathcal I\to1/4$ by total variation.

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

## 5. Exact limits for linear and intermediate sparse budgets

There exist a function $F:(0,\infty)\to(0,\infty)$ and a constant $C_*\in(0,\infty)$ such that
$$
 \begin{array}{ll}
 b_m(N)/N^2\to F(a), & m/N\to a\in(0,\infty),\\
 b_m(N)\sim C_* N^3/m,& m/N\to\infty,\quad m/N^2\to0.
 \end{array}
$$
In particular $F$ is continuous, $F(0+)=1/4$ and $a F(a)\to C_*$ as $a\to\infty$. The constant also has the characterization
$$
                 C_*=\lim_{\alpha\downarrow0}\alpha\mathcal E(\alpha)
$$
in terms of the one-coordinate variational problem (1). These last assertions follow from the limits by diagonal selection using §§2 and 4. For example, given $\alpha_j\downarrow0$, choose $N_j$ large enough for $\alpha_jN_j\to\infty$ and for $b_{\lfloor\alpha_j N_j^2\rfloor}(N_j)/N_j$ to be within $1/j$ of $\mathcal E(\alpha_j)$.

Here is the proof. In the first regime put $R=1$. In the second put $R=m/N$ and $a=1$. Thus
$$
             D=N/R\to\infty,\qquad m/(NR)\to a.
$$
Changing variables in the Gaussian conjugation of §4 to $u_i=\sqrt D X_i$ gives
$$
 e=\frac{b_m(N)+N/4}{ND}
   =\frac1N\int\left(\frac12|\nabla\psi|^2+
             \sum_i V(u_i/D)|\psi|^2\right)du,\qquad V(y)=y^2/8,       \tag{2}
$$
where $\psi$ now denotes the normalized rescaled wave function. By §3, $e$ stays bounded above and away from zero in either regime with fixed $a$. We will transfer the lower limit of $e$ along any sequence to an upper bound along every other sequence in the same regime with the same $a$. Use primes for the former, called the source, and no primes for the latter, called the target.

### Two cell estimates

For a normalized function $v$ on $(0,L)^n$ consider particles sampled with density $|v|^2$. No boundary condition is imposed. Write $E=\frac12\int |\nabla v|^2$ and let $J_v$ be their expected number of inversions, in label order. With absolute constants,
$$
            1\lesssim\frac{1+J_v/n}{n}\left(1+L\sqrt{E/n}\right).
                                                                  \tag{3}
$$
Indeed, take $k=\lceil 32(1+J_v/n)\rceil$. If $k\ge n/16$ the inequality holds at once. Otherwise use the prediction intervals of §3 with $n$ in place of $N$. The expected number of rank errors of size at least $k$ is at most $2J_v/k\le n/16$. The sum of the central interval lengths is at most $(2k+1)L$ deterministically. Thus a uniform index has probability bounded below of being central and inside its predicted interval of length $O(kL/n)$. On a slice use
$$
         \|w\|_\infty^2\le L^{-1}\|w\|_2^2+2\|w\|_2\|w'\|_2,
$$
then integrate and average as in §3 to get (3).

Second, given $0<\eta<1/10$, we can change $v$ into a normalized function with zero trace on every outside face of the **same** cube by a common increasing coordinate change. All pair order probabilities are preserved and its kinetic energy is at most
$$
                    (1+C\eta)E+C_\eta n/L^2.                       \tag{4}
$$
For one coordinate take $q(x)=\min(1,(\operatorname{dist}(x,\{0,L\})/(\eta L))^{3/4})$, and set $y=\int_0^x dt/q(t)$. Replace $w(x)$ by $\sqrt{q(x)}w(x)$ in the $y$ variable, an isometry. The trace is zero at both ends. The integral of the squared new derivative is
$$
        \int_0^L |q w'+q'w/2|^2 dx .
$$
Here $\int|q'|^2\le C/(\eta L)$, so the slice estimate above and Young's inequality bound this by $(1+C\eta)\|w'\|_2^2+C_\eta L^{-2}\|w\|_2^2$. The new interval has length $(1+6\eta)L$. Compressing it back to length $L$ costs a factor $(1+6\eta)^2$ in kinetic energy. Tensoring these isometries yields (4), first for smooth functions and then by density.

We will use also the following elementary marginalization. If some coordinates are dropped, replacing a wave function by the square root of the marginal density of the remaining coordinates does not increase the kinetic energy in any remaining coordinate. This follows by differentiation of the Hilbert-space norm in the dropped variables. It preserves any zero outside trace in a remaining coordinate, by the same argument applied after extension by zero.

### Preparing source cells

Fix small $\eta>0$. Choose $L$ large enough that the last error in (4) is at most $\eta n$. Partition the source line into intervals of length $L$. Under $|\psi'|^2$ (prime indicating the source), condition on each particle's interval. In each interval take the square root of the conditional marginal density, keeping the labels in their original relative order, and translate to $(0,L)$. Thus each interval carries a probability law of cell states $(n,v)$, including the empty cell. The sum of the expected occupancies is $N'$. The sum of expected cell kinetic energies is at most the source kinetic energy by restriction and marginalization. The sum of expected within-cell inversion counts is at most $m'$ since these pairs are disjoint subsets of all pairs. These are inequalities in expectation only, which is enough here.

Replace by empty states all cells outside $[-TD',TD']$ (including partial boundary cells), choosing $T$ sufficiently large. The expected lost mass is at most $\eta^2N'$ by the potential bound in (2) for large $D'$. We may also replace all states having $n>KR'$ by empty states at an additional expected loss at most $\eta^2 N'$ for sufficiently large fixed $K$. In fact states with $J_v>A nR'$ contribute mass at most $m'/(AR')$. Choose $A$ large first. On the other discarded states (3) implies $E/n\ge c(K/(LA))^2$ for $K$ sufficiently large compared to $A\ge1$, so their mass is controlled by the total kinetic energy. Finally apply (4) to every remaining state. This preserves intra-cell inversions and increases the total expected kinetic energy by $O(\eta N')$, with constants depending at most on a common bound for $e'$.

### Sampling the target cells

Take source systems along a subsequence realizing their lower limit. For every target system take a sufficiently far source along it so that $D'\ge D$ and $R'\ge R$. This is possible in both regimes. In the macroscopic variable $u/D$ partition $[-T,T]$ into finitely many intervals of equal length $h$ so small that $V$ oscillates by at most $\eta$ on each. Use the same partition in $u'/D'$. Assign cells by their centers, retaining only whole cells inside the respective outer windows. In each block the counts of available cells (including empty ones) are $hD/L+O(1)$ and $hD'/L+O(1)$.

Independently for each target cell choose a uniform source cell in its block and draw its prepared state. Retain each of the $n$ particles independently with probability
$$
                          p=(1-\eta)R/R'.
$$
Take the marginal square root and relabel in relative order. This multiplies occupancy in expectation by $p$, kinetic energy by at most $p$, and expected inversions by exactly $p^2$. If the new size exceeds $K_1 R$, set the state to empty. Choose $K_1$ sufficiently large that this costs at most $\eta^2 N$ in total expected occupancy. Indeed the binomial second moment is at most $np(1+KR)$, so the lost expectation per state is at most $np(1+K)/K_1$ for $R\ge1$.

Write $M$ for the resulting total size, $J$ for the sum of the states' expected inversion counts, and $H$ for total kinetic plus potential energy in their target positions. With expectations over these independent choices, for large target systems,
$$
 \begin{split}
 (1-\eta-4\eta^2)N&\le\mathbf E M\le (1-\eta+o(1))N,\\
 \mathbf E J &\le ((1-\eta)^2 a+o(1))NR,\\
 \mathbf E H &\le (e'+O(\eta)+o(1))N .
 \end{split}                                                     \tag{5}
$$
Indeed the sampling factor for sums is $(1+o(1))D/D'$ in every block. Multiplying it by $pN'$ gives $(1-\eta+o(1))N$, and multiplying by $p^2m'$ gives the second line. In moving potential terms from source to target the per-particle change is bounded by $\eta+o(1)$ from the block choice and the vanishing macroscopic cell width. This applies also to changes of position within the same cell in (4).

There are $O_{T,L}(D)$ independent states with sizes at most $K_1 R$ and expected inversion counts at most $K_1^2 R^2$. Hence $(M-\mathbf E M)/N$ and $(J-\mathbf E J)/(NR)$ tend to zero in probability by the variance bound. Condition on both errors being at most $\eta^2\min(1,a)$ in absolute value. The probability tends to one, so by nonnegativity one can choose a deterministic outcome in this event with $H\le(e'+O(\eta)+o(1))N$.

### Filling the gap and enforcing the constraint

There are between zero and $(\eta+6\eta^2)N$ missing particles for sufficiently large systems. Insert extra cells of unit length at a cell boundary nearest zero, translating cells on the right to make space. Put the missing particles in groups of size at most $\lfloor R\rfloor$, using one cell per group with independent copies of a fixed normalized smooth bump supported inside. The displacement in macroscopic units is $O(\eta)+O(1/D)$, so the increase in old potential energy is $O(\eta N)+o(N)$ by Cauchy–Schwarz and (5). The new particles cost $O(\eta N)$ energy. Give all cells successive labels in spatial order, keeping the relative labels within each. Take the product of the cell wave functions extended by zero. Its total kinetic plus potential energy is at most $(e'+O(\eta)+o(1))N$.

All cross-cell inversions are excluded. The extra groups contribute zero inversions for $R=1$ and at most $(\eta+6\eta^2)NR/2$ for $R\to\infty$, when $a=1$. By (5) with the chosen errors, the expected inversion count under the squared product is thus at most $m-c_a\eta NR$ for small fixed $\eta$ and large systems. We still have to enforce a hard bound.

Use a smooth $0\le\chi\le1$ equal to one on $[0,\infty)$ and zero on $(-\infty,-\delta]$, with $|\chi'|\le C/\delta$. Replace the within-cell inversion count by the sum of $\chi(u_i-u_j)$ over the corresponding pairs $i<j$. The increase in expectation is at most $C\delta K_1 NR$, by the slice bound $\|w\|_\infty^2\le2\|w\|_2\|w'\|_2$ on the line for each first coordinate, summing over at most $K_1R$ partners and applying Cauchy–Schwarz using the total kinetic bound. Fix $\delta$ so small this uses at most a quarter of the slack. The smoothed count divided by $NR$ has variance $O(1/D)$ with constants fixed, again by independence of the cells and their size bounds. Multiply the product by a smooth cutoff of this normalized count, equal to one up to $m/(NR)-c_a\eta/2$ and zero from $m/(NR)-c_a\eta/4$ onwards. The resulting squared norm tends to one, and derivatives hitting the cutoff have total squared norm $O(1/N)$ since each coordinate derivative is $O(1/N)$. The result is a valid Dirichlet trial function. Indeed on the product of the open cell intervals the cutoff ensures the survival constraint even counting ties, and the original product has zero outside trace. Approximating it in Sobolev norm by smooth compactly supported functions there and multiplying by the same cutoff gives interior tests.

The Rayleigh quotient in (2) gives $\limsup e\le\liminf e'+O(\eta)$. All constants in this final error are independent of $\eta$ (the other parameters were fixed before the system sizes went to infinity). Sending $\eta\downarrow0$ proves the two limits.

## 6. Variational formulas without particle limits

### Linear budgets

Use a finite partition of a bounded macroscopic interval, with zero densities outside it. Choose a common $L>0$. On each block prescribe a finite probability mixture of cell states $(n,v)$, $n\ge1$ and $v$ normalized in $H^1_0((0,L)^n)$ in the sense $\|v\|_2=1$, also allowing the empty state. Use the cell quantities $E,J_v$ of §5, zero in the empty state. With piecewise constant densities
$$
             (\rho,k,j)=\mathbf E(n,E,J_v)/L
$$
define the value $\int_{\mathbb R}(k+\rho V)\,dy$. Then $F(a)$ is the infimum of these values under $\int\rho=1$ and $\int j\le a$.

For the upper bound on $F(a)$, repeat the sampling proof of §5 with $R=1$, using the specified mixture directly in each cell according to its macroscopic center. The sums of expected counts, energy and inversions divided by $N$ converge to the displayed integrals by Riemann summation. The cell populations are uniformly bounded. Thinning at $1-\eta$ and then filling in single particles as there gives the bound on taking $\eta\downarrow0$.

For the reverse bound use the prepared states of §5 from systems with $R'=1$ and thin at $1-\eta$ to ensure $\int j\le a$. Take one block of width $L/N'$ per source cell at its rescaled location. There are finitely many cells and the mixtures may be made finite. Indeed for any common occupancy $n$, replace the random state by the square root of the mixture of its squared densities, retaining the relative label order. This preserves $J_v$ in expectation and does not increase energy, by the Hilbert-space norm inequality. The missing mass $q=1-\int\rho$ is $O(\eta)$. The value is at most $e'+O(\eta)+o(1)$ by the cell estimates and vanishing potential oscillation. To fill the missing mass with the same $L\ge1$, use a block of length $qL/\lfloor L\rfloor$ at zero with $\lfloor L\rfloor$ particles in ordered disjoint unit intervals in each cell using fixed smooth bump functions. Translate the blocks to the right of zero to make space. The cost is $O(q)$ as in §5 and no inversions are added. This gives the reverse bound on taking limits.

### Intermediate budgets

Use probability laws $\pi(ds,dx)=ds\,u_s(x)^2dx$ on $[0,1]^2$ with uniform first marginal, $u_s\ge0$ in $H^1_0(0,1)$ for almost every $s$, and finite kinetic energy $T(\pi)=\tfrac12\int\int |u_s'(x)|^2 dx\,ds$. Put
$$
 g=\inf_{\pi} \mathcal I(\pi)^2 T(\pi).
$$
Then
$$
 C_*=\inf_{\rho\ge0,\ \int_{\mathbb R}\rho=1}
         \left\{g\left(\int_{\mathbb R}\rho^{5/3}\right)^3
                         +\int_{\mathbb R}\rho(y)V(y)\,dy\right\}.       \tag{6}
$$
In particular $g>0$ since $C_*>0$.

To prove this, use $C_*=\lim_{\alpha\downarrow0}\alpha\mathcal E(\alpha)$. In (1) conjugate by $\sqrt\varphi$ then rescale to $y=\sqrt\alpha x$. Thus $\alpha\mathcal E(\alpha)+\alpha/4$ is the infimum of
$$
                \alpha^2 T(\nu)+\int V(y)d\nu(s,y)
$$
over laws as above on $[0,1]\times\mathbb R$ with $\mathcal I(\nu)\le\alpha$. The identity follows by the same integration by parts as in §4, with the energy and second moment finite by Gaussian Sobolev approximation or the entropy bound.

Take near minimizers with bounded displayed cost. Partition the $y$-axis into intervals of fixed length $\ell$. On each interval of mass $r>0$ take the conditional joint law, transforming its first coordinate by its own conditional distribution function. This preserves the order almost surely and makes that coordinate uniform since its law is absolutely continuous. Its conditional quantile recovers the old coordinate almost surely. Thus the mass-weighted sum of these conditional kinetic energies is the original kinetic energy, by restricting the square roots and renormalizing. Write $I$ for the conditional inversion probability in each cell. We have $\sum r^2 I\le\alpha$, and $I>0$ by the overlap argument of §2. Use the one-coordinate change (4) on each cell with $L=\ell$, then rescale to unit length. The change preserves $I$. Hence
$$
  (1+C\eta)\alpha^2 T(\nu)+C_\eta\alpha^2/\ell^2
       \ \ge\ g\sum\frac{r\alpha^2}{\ell^2 I^2}
       \ \ge\ g\left(\sum r^{5/3}\ell^{-2/3}\right)^3 .
$$
The second step is Hölder with $\sum r^2 I/\alpha\le1$. For the density equal to $r/\ell$ in each cell, the last expression equals the first term of (6), and its potential integral differs from the original by $O(\ell+\ell^2)$ using the bounded second moment. Let $\alpha\downarrow0$, then $\ell,\eta\downarrow0$ for the lower bound.

For the upper bound it suffices to take $\rho$ constant on finitely many bounded intervals and zero elsewhere, by truncation, averaging and normalization. On each positive block write $\rho$ for its value, $S=\int\rho^{5/3}$ and $b=\rho^{2/3}/S$. Fix a unit trial law $\pi$ for $g$ with $I=\mathcal I(\pi)>0$. Partition each block into equal cells of length at most $\alpha b/(\rho I)$, rounding the required number upwards, so the lengths are asymptotic to this bound. Give each cell of length $\ell$ mass $r=\ell\rho$, and place a copy of $\pi$ in it with its first coordinate scaled to a subinterval of length $r$ in $[0,1]$. Assign these subintervals successively in spatial order. The total inversion probability is $\sum r^2 I\le\alpha\sum r b=\alpha$. The potential term tends to $\int\rho V$ and the scaled kinetic term tends to
$$
     I^2 T(\pi)\int \rho^3/b^2=I^2 T(\pi) S^3 ,
$$
since each copy costs $\alpha^2 r T(\pi)/\ell^2$. Taking infima proves (6).

The outer minimum in (6) can be taken explicitly. For
$$
 R^4=\frac{16000g}{81\pi^2},\qquad
 \rho_0(y)=\frac{8}{3\pi R}(1-y^2/R^2)_+^{3/2},
$$
we have $\int\rho_0=1$, $\int y^2\rho_0=R^2/6$ and $(\int\rho_0^{5/3})^3=1000/(243\pi^2 R^2)$ by beta integrals. The functional is convex. Its first variation at this density is $5g(\int\rho_0^{5/3})^2\rho_0(y)^{2/3}+y^2/8$, equal to $R^2/8$ on the support and at least that elsewhere. The supporting tangent inequality integrated against any competing density of mass one proves optimality. Thus $C_*=R^2/24=5\sqrt{10g}/(27\pi)$. The inner constant $g$ remains variational.
