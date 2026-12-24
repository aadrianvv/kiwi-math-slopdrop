# Exact macroscopic point masses for centered-walk LIS

This is a short supplement to [both tails of centered-walk LIS](borjes-schawe-hartmann-centered-walk-lis-sharp-tails.md). Let \(L_n\) use the weak convention from that note, with iid centered increments of finite positive variance. For every integer sequence \(k_n/n\to t\in(0,1)\),
\[
 \lim_{n\to\infty}-\frac1n\log\Pr(L_n=k_n)=I(t),                    \tag{1}
\]
exactly the cumulative rate of the main theorem. This directly covers the **point-mass** quantity simulated for the uniform-increment walk by [Börjes–Schawe–Hartmann (2019), §III.B and Fig. 7](https://arxiv.org/pdf/1901.05235#page=6); for their continuous increments the strict convention is the same. In particular its small positive macroscopic density exponent is 2, not their finite-size fit \(2.9\), with the logarithmic correction \((\log(1/t))^{-3/2}\) in the spread-out class up to constants. The left tail at genuinely sublinear thresholds is a different regime. No uniform point-mass approximation at sublinear \(k\) is asserted.

### 1. Strictness of the horizon comparison

The main theorem gives convex \(I\) with \(I(0)=0\), \(I(t)>0\) for \(t>0\). Also
\[
 \lim_{t\downarrow0} I(t)/t=0.
\]
To see this without assuming either logarithmic mean order, the centered CLT gives \(\lim_n\Pr(S_n>B)=1/2\) for every finite \(B\). Hence \(\Pr(\sup_n S_n=\infty)\ge1/2\), and this is a tail event (every finite prefix change adds only a finite constant to the remaining values). Thus \(\sup_n S_n=\infty\) almost surely and there are infinitely many strict record times. For arbitrarily large integer \(K\), choose \(m\ge K^2\) so large that a middle block with \(m\) observations has score at least \(K\) with probability at least \(3/4\). Intersect with middle confinement at distance \(D\sqrt m\) from its start, including its endpoint at the \(m\)th increment, using Doob's inequality with fixed \(D\) to retain probability at least \(1/2\). The independent first and last blocks of \(m\) increments with positive displacements exceeding \(2D\sqrt m\) and \(3D\sqrt m\) have probabilities bounded below by the CLT. As in the main note, this gives an anchored \(K\)-link chain in \(3m\) increments with probability at least a fixed \(p_0>0\). The finite-block rate inequality gives \(I(K/(3m))/(K/(3m))\le-\log p_0/K\), which tends to zero; monotonicity of the quotient by convexity gives the claimed limit.

The quotient \(I(t)/t\) is now strictly increasing on \((0,1]\): equality at two positive arguments would attain the convex chord equality between zero and the larger argument, making \(I\) linear on that full interval, contrary to its positive values and vanishing initial slope. Therefore for \(t<s<1\),
\[
 s I(t/s)>I(t).                                                     \tag{2}
\]

### 2. First hit, then paste a decreasing suffix

Let \(T_k\) be the first observation count with \(L_{T_k}=k\). The walk score increases by at most one per new observation. For fixed small \(\delta>0\) with \(t<1-\delta\), put \(n_-=\lfloor(1-\delta)n\rfloor\). Then
\[
 \Pr(n_-<T_{k_n}\le n)
   =\Pr(L_n\ge k_n)-\Pr(L_{n_-}\ge k_n)
   =\exp[-n I(t)+o(n)].
\]
Indeed the cumulative rate statement holds for varying densities converging to an interior point by monotonicity and continuity of \(I\), and the earlier tail has the strictly larger rate \((1-\delta) I(t/(1-\delta))\) by (2).

Conditional on \(T_{k_n}=j\) and the prefix through \(S_{j-1}\), require the remaining \(n-j\) increments all strictly negative. Their conditional probability is \(q^{n-j}\), \(q=\Pr(X_1<0)>0\), by the stopping-time property. This suffix is strictly decreasing and entirely below \(S_{j-1}\). Any increasing chain containing a suffix point can contain only one, its last, and cannot already contain the higher \(S_{j-1}\). Replacing its last value by \(S_{j-1}\) is valid and produces a chain of the same length in the prefix. Thus the final score is exactly \(k_n\). On the relevant time event \(q^{n-j}\ge q^{\delta n+1}\), so
\[
 \limsup_n -n^{-1}\log\Pr(L_n=k_n)\le I(t)+\delta|\log q|.
\]
Let \(\delta\downarrow0\); the opposite bound follows from the cumulative tail. This proves (1).

### 3. Moment-only tail powers at noncritical polynomial thresholds

The main block proof in fact gives, for **all** centered finite-variance laws (including singular laws whose logarithmic orders oscillate),
\[
\begin{aligned}
 \lim_{n\to\infty}\frac{\log[-\log\Pr(L_n\ge\lceil n^\gamma\rceil)]}{\log n}
     &=2\gamma-1,&\quad& 1/2<\gamma\le1,\\
 \lim_{n\to\infty}\frac{\log[-\log\Pr(L_n\le\lfloor n^\gamma\rfloor)]}{\log n}
     &=1-2\gamma,&&0\le\gamma<1/2.
\end{aligned}
\]
Use \(a_m=\mathbb E L_m=m^{1/2+o(1)}\) from [Angel–Balka–Peres](https://arxiv.org/pdf/1407.2860#page=4), including their standard record lower bound. Their restart inequality and Paley–Zygmund give uniform exponential moments and positive rich-event probability relative to \(a_m\), without an exact logarithmic rate. Both CLT-buffer and confined descending constructions therefore work verbatim at this mean scale, using \(a_{\lfloor M/3\rfloor}=M^{1/2+o(1)}\) for the buffered scores. In the first line take blocks of length \(n^{2(1-\gamma)+\eta}\) for the upper probability bound (block average much smaller than the target density), and \(n^{2(1-\gamma)-\eta}\) for the lower (anchored chain density much bigger). The probability exponents are then of order the number of blocks, \(n^{2\gamma-1\mp\eta}\). In the second line take block length \(n^{2\gamma+\eta}\) for the upper bound (independent chance of a score above \(n^\gamma\)) and \(n^{2\gamma-\eta}\) for the lower (all confined descending), with exponents \(n^{1-2\gamma\mp\eta}\). Choose \(\eta>0\) small so those powers of block length are strictly between 0 and 1, use multiples of three for the buffered case, and let \(\eta\downarrow0\). The \(k=n\) and \(k=1\) endpoints are the respective all-nonnegative and all-negative events from the main theorem. The same inversion at fixed small macroscopic density \(t\), with block lengths \(t^{-2\pm\eta}\), gives \(\lim_{t\downarrow0}\log I(t)/\log t=2\) under only the two moments. The sharp logarithmic factors require the extra arithmetic or spread-out hypotheses of the main note.
