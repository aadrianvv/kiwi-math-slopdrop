# Two-sided fractional Brownian survival and its integral

Let $0<H<1$ and let $B$ be two-sided fractional Brownian motion, with $B(0)=0$ and $\mathbf E(B(t)-B(s))^2=|t-s|^{2H}$. Write $I(t)=\int_0^t B(v)\,dv$, with the oriented integral on the negative axis. For $X=B,I$ respectively put
$$
      (p_X,\theta_X)=(H,1),\quad (1+H,1-H).
$$
For each choice there are constants $C_X,\delta_X>0$ such that
$$
 \Pr\{X(t)\le1,\ -T\le t\le T\}
   = C_X T^{-\theta_X}(1+O(T^{-\delta_X})).                       \tag{1}
$$
This strengthens the exponent results of [Molchan](https://doi.org/10.1007/s002200050669) and [Molchan for the integral](https://arxiv.org/abs/1611.02521), see also [Eq. (1.3)](https://arxiv.org/pdf/1806.04949#page=1). We give a short identification of the exponents within the proof.

The same conclusion, with possibly different positive constants, holds when testing $X(\pm t)\le b_\pm(t)$ on $1\le t\le T$, either continuously with continuous barriers or only at integer times. We allow distinct deterministic barriers with $|b_\pm(t)|\le C t^{p_X-\epsilon}$ for some $\epsilon>0$. Integer testing of $I$ here samples the continuous integral.

## 1. Independent even and odd coordinates

Use log time $s$ and put $Y_\pm(s)=e^{-Hs}B(\pm e^s)$,
$$
            E=(Y_++Y_-)/2,\qquad O=(Y_+-Y_-)/2 .
$$
These are independent stationary Gaussian processes by simultaneous sign reversal of the time arguments in the covariance. For lag $t\ge0$, the same-side covariance of the $Y$'s is $\frac12 e^{-Ht}+\frac12 e^{Ht}(1-(1-e^{-t})^{2H})$, and for opposite sides replace $1-e^{-t}$ by $1+e^{-t}$. Hence
$$
 \begin{aligned}
 r_E(t)&=\tfrac12 e^{-Ht}-\tfrac12\sum_{j\ge2\ {\rm even}}
                   {2H\choose j}e^{-(j-H)t},\\
 r_O(t)&=H e^{-(1-H)t}+\tfrac12\sum_{j\ge3\ {\rm odd}}
                   {2H\choose j}e^{-(j-H)t}.
 \end{aligned}
$$
The series converge absolutely including at zero, using $|{2H\choose j}|=O_H(j^{-1-2H})$. For $H\le1/2$ each covariance is a positive sum of exponentials, omitting zero terms. Realize each by independent unit-variance Ornstein–Uhlenbeck coordinates of the indicated rates, weighted by the square roots of the coefficients, exactly as in [the one-sided proof](p4a-one-sided-survival.md). Use independent noises for the two families throughout.

For $H>1/2$ both covariances have the form
$$
              w e^{-at}-\sum_j d_j e^{-\lambda_j t}
$$
with $d_j>0$, $\lambda_j=j-H>a$ and $(w,a)=(1/2,H)$ or $(H,1-H)$ respectively. Each right derivative at zero vanishes, since the increments have variance $O(t^{2H})$ by the same property for $Y_\pm$. Thus $\sum_j d_j\lambda_j=wa$. For each family use independent unit-variance OU coordinates $V_j$ of rates $\lambda_j$, and add one state coordinate
$$
     X_a(t)=\sum_j b_j\int_{-\infty}^t e^{-a(t-s)}V_j(s)\,ds,
       \qquad b_j=\sqrt{d_j(\lambda_j^2-a^2)}.
$$
This is the desired output $E$ or $O$. By [the convolution formula](p4a-one-sided-survival.md#1-the-realization), each summand has covariance $d_j((\lambda_j/a)e^{-at}-e^{-\lambda_j t})$, so the variances sum and the construction is in mean square. All outputs have their continuous modifications.

For $X=I$ add to each family one further scalar coordinate
$$
        W_F(t)=\int_{-\infty}^t e^{-(1+H)(t-s)}F(s)\,ds,
                     \qquad F=E,O .
$$
These exist in mean square and have continuous versions by the evolution equation. Substitution in the integral defining $I$ gives the normalized outputs
$$
     e^{-(1+H)t} I(\pm e^t)= W_O(t)\pm W_E(t).                       \tag{2}
$$
For $X=B$ the outputs are $E\pm O$. In each model call the term with common sign the common output.

## 2. Compact transitions and positive killed kernels

Take all the indicated coordinates as the state, adding $W_E,W_O$ only for $I$. They are Markov by the linear evolutions with independent future innovations. As in [§2 of the one-sided proof](p4a-one-sided-survival.md#2-compact-transitions), the stationary joint endpoint density at any positive lag relative to the product of the stationary state laws is strictly positive and belongs to $L^{2+\eta}$ for some $\eta>0$ depending on the lag. We detail the checks needed for the added coordinates.

The finitely many scalar filters have a positive definite conditional covariance given the ordinary coordinates at the same time. Indeed look in each Brownian noise at the impulse responses at lag $u>0$ of its own ordinary coordinate and of each successive scalar filter in its family. The ordinary response is $\sqrt{2\lambda}e^{-\lambda u}$. The first filter convolves it with a nonzero multiple of an exponential, and the second, when present, convolves again. Thus these functions begin with nonzero multiples of $1,u,u^2$ respectively at zero, giving linear independence on every $(0,t)$. This rules out any nonzero linear combination of the filters equaling a mean-square linear combination of the ordinary coordinates by comparing noise coefficients separately. The same calculation on innovations during an interval of length $t>0$ excludes any nonzero linear functional of the terminal state being determined by the initial state.

Whiten the finite residual vector after regression on the ordinary coordinates. In these coordinates the cross-covariance at lag $t$ is Hilbert–Schmidt because the ordinary block is diagonal with entries $e^{-\lambda t}$ square summable, and there are only finitely many added rows and columns. Its norm is strictly below one by compactness and the innovation calculation. The Gaussian singular-value argument of the one-sided proof and [the higher moment calculation](supporting/fractional/moving.md#1-comparison-on-unit-intervals) now apply.

Kill when either normalized output is positive. We may also kill using just the positive-time output. In each case take the state domain where all tested outputs are strictly negative. Strict positivity of the surviving kernel almost everywhere on the product of the domain with itself follows by the [endpoint-preserving translation](p4a-one-sided-survival.md#3-killing-and-strict-positivity) in the common family. Indeed, prescribe a smooth negative bump $g$ on the open interval flat at both endpoints as the change of common output. Solve backwards through every scalar filter of rate $a$ and nonzero input coefficient $b$ by requesting the incoming change $(g'+ag)/b$, updating $g$ at each step. For a weighted ordinary sum use one ordinary coordinate and divide by its weight. At the final ordinary coordinate of rate $\lambda$, a prescribed change $v$ is obtained by adding drift $(v'+\lambda v)/\sqrt{2\lambda}$ to its Brownian noise. All changes vanish at the endpoints. Every continuous path strictly negative in the tested coordinates at both endpoints passes the entire test after some positive integer multiple of this translation. Equivalence of each translated law proves the assertion.

Write $K_t$ for either resulting killed semigroup, zero extended outside its domain in the stationary space $L^2(\mu)$. Thus [the spectral argument](p4a-one-sided-survival.md#4-the-exponent-and-the-prefactor) yields
$$
   e^{\theta t}K_t=f\langle g,\cdot\rangle+O(e^{-\delta t})
                       \qquad(t\ge1)                                \tag{3}
$$
in operator norm, for positive right and left eigenfunctions on the domain with $\langle g,f\rangle=1$. Here $\theta>0$ since survival tends to zero by stationarity and ergodicity of the free state, which is a function of independent two-sided white noises under shifts.

## 3. From zero to the required levels

For continuous monitoring from time zero at level one impose survival first on $[-1,1]$. This has positive probability by the Gaussian small-ball property. Translate the common output at log time zero by $-1$ so as to add $-e^{-p_X s}$ to both future normalized outputs. For $I$ translate just $W_O$, for $B$ with $H>1/2$ just the even $X_H$, and for the remaining $B$ cases translate the ordinary rate-$H$ coordinate of the even family by $-\sqrt2$. Each translation has an $L^2$ density relative to stationarity by ordinary Gaussian regression and the nonsingularity just proved. The surviving translated subprobability thus has a nonzero $L^2$ density supported in the domain, independent of subsequent innovations. Formula (3) gives (1) with the two-output spectral exponent.

For tests starting at time one, [the moving-boundary argument](supporting/fractional/moving.md) applies with both outputs, or just one. For clarity, each tested output has a positive correlation bounded below with its own initial value on the unit log interval, for $I$ by integrating the strictly positive same-side fBm covariance. Thus by Gaussian regression its maximum over any initial subinterval has probability $O(\eta)$ to be in $[-\eta,\eta]$. Its $H/2$-Hölder seminorm has finite expectation by Gaussian moment bounds. A union bound over the two outputs therefore gives exponentially small stationary probability of disagreement between the actual tests on log block $[m,m+1]$ and continuous zero tests, since the normalized barriers are $O(e^{-\epsilon m})$ and the integer mesh is $O(e^{-m})$. Interpolation against the free $L^{2+\eta}$ density gives an exponentially small operator-norm error. The normalized product argument in §§2–3 of that proof gives the same exponent and a power-saving remainder, including the final partial block. The leading coefficient is positive by the common bump of §2 on the finite initial blocks, restricting both endpoints to states strictly below the endpoint barriers. These sets have positive stationary mass by independence and nondegeneracy of the common and opposite-sign terms.

## 4. Identifying the exponents

For $B$, the two-sided zero-barrier integer-grid exponent is one by [Aurzada and Buck, Theorem 1](https://arxiv.org/pdf/1710.05777#page=3), applied to fractional Gaussian noise, whose partial sums have variance $n^{2H}$. This identifies the common exponent in (1). When only the positive-time output is tested its exponent is $1-H$ by [the one-sided theorem](p4a-one-sided-survival.md).

For $I$, here is a direct identification using the slope functional of [Aurzada and Buck, §4](https://arxiv.org/pdf/1710.05777#page=12) on sampled continuous integrals. Temporarily call the two-output exponent $\theta$. For $n\ge2$ form the least concave majorant of $(k,I(k))$, $0\le k\le n$. Its slope drop at $1\le k<n$ is
$$
 \left(\min_{1\le j\le k}\frac{I(k)-I(k-j)}j
       -\max_{1\le j\le n-k}\frac{I(k+j)-I(k)}j\right)_+ .
$$
Indeed this is the length of the interval of supporting slopes through that point. The sum of drops equals the first slope minus the last. Its expectation is twice $\mathbf E\max_{1\le j\le n}I(j)/j$ by stationary increments of $B$ and reflection in time, since $I(k+t)-I(k)-tB(k)$ has the law of $I(t)$. This expected sum is $\asymp n^H$. The upper bound follows from the supremum of $|B|$ up to $n$ and the lower bound by keeping just $j=1,n$ and taking the expected maximum of two centered Gaussians whose difference has standard deviation $\asymp n^H$.

By the same increment identity, the expected drop at $k$ equals
$$
 \int_{\mathbb R}\Pr\{ I(j)\le a j,\ -k\le j\le n-k,\ j\in\mathbb Z\}\,da .
$$
Restrict $|a|\le1$ and impose $I(j)\le-|j|$ through radius $n$. By §3 each expected drop is at least $c n^{-\theta}$, hence $\theta\ge1-H$. Conversely restrict the tests to radius $l=\min(k,n-k)$. This symmetric probability is maximized at $a=0$ by log concavity in $a$ (Prékopa's theorem) and time reflection. It is also bounded by $C e^{-c a^2}$ using $j=\pm1$. Splitting the integral at $|a|=C'\sqrt{\log(2n)}$ gives an upper bound $C''\sqrt{\log(2n)}\,l^{-\theta}+O(n^{-2})$ per drop by §3. Summing contradicts the lower bound of order $n^H$ if $\theta>1-H$. Thus $\theta=1-H$ as asserted. This calculation makes no claim to determine the one-sided integrated exponent.

See the [source comparison](supporting/fractional/bilateral-prior.md).
