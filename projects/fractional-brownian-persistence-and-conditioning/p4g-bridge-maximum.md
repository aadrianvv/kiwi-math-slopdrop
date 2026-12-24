# The time of the maximum of a fractional Brownian bridge

Let $B$ be standard fractional Brownian motion of index $0<H<1$ and let $B^\circ$ denote its bridge on $[0,1]$ given $B(1)=0$. Write $\theta=1-H$, $\alpha=\theta/H$. The time $\tau^\circ$ of the bridge maximum has a density with
$$
              f^\circ(t)\sim c_H^\circ t^{1-2H}\qquad(t\downarrow0)
                                                                    \tag{1}
$$
for a strictly positive finite constant. The same holds at the other end by reversal. This proves the endpoint power predicted by [Delorme and Wiese, §V.A, (81)–(82)](https://arxiv.org/pdf/1605.04132#page=9). We will give a representation for the coefficient.

Write $M_U,\tau_U$ for the maximum and its time for a standard motion $U$ on $[0,1]$. The maximum is strictly positive by [one-sided survival](p4a-one-sided-survival.md) and is unique by regression on the final value, whose coefficient is strictly increasing. Indeed the maxima on two disjoint closed intervals with a positive gap can tie for at most one value of the final coordinate, conditional on the residual. Countably many intervals suffice. The maximum value has no atoms by the same regression on intervals away from zero. The maximum time has a density by [the unconditioned argument](p4e-arcsine-laws.md). For each $d<1$ the bridge restricted to $[0,d]$ is absolutely continuous relative to unconditioned motion. Indeed the conditional variance of $B(1)$ given this restriction is positive, as a smooth Cameron–Martin function can vanish through $d$ and equal one at time one, by the Fourier construction in [the wall proof, §2](p4d-excursions.md). Thus the density of this restriction is the conditional normal density at zero divided by $\varphi(0)$, with $\varphi$ the standard normal density. This identity at zero follows by continuity for bounded continuous tests. Positivity of the maximum, uniqueness and absolute continuity of its location follow for the bridge by taking $d\uparrow1$, since neither zero endpoint can maximize.

## 1. The beginning and the end of one conditioned motion

We work with upper walls by sign symmetry. Fix $K>0$. Under conditioning by $M_U\le K t^H$, as $t\downarrow0$ we have joint convergence of
$$
                  (M_U/t^H,\tau_U/t)\ \Longrightarrow\ (S_K,R_K)      \tag{2}
$$
with the path $U$ and any finite list of its controlled Gaussian coordinates from [the wall proof, §1](p4d-excursions.md). In the limit the pair on the right is independent of the latter path and coordinates. Both entries are strictly positive and finite. The path limit is the negative meander.

To see this consider first any fixed initial segment of the process $t^{-H} U(ts)$ in the variable $s$. This is standard motion conditioned below $K$ until $1/t$. Its law on the segment converges in total variation by [the initial-law argument](p4c-meander.md), after scaling the wall to one. The independence assertion for this segment follows by inserting a bounded test on it in the conditional moment generating function argument of [the wall proof](p4d-excursions.md). Here are details. In the Cameron–Martin identity for a linear combination of the controlled coordinates with covariance function $h$, the test is translated by $t^{-H}h(ts)$, uniformly vanishing on the segment since $|h(u)|\le C u^{\min(2H,1)}$. Take bounded Lipschitz tests so this error vanishes. As in that argument, drop the shifted barrier except in the final $l$ full log-time blocks, at cost $O(e^{-c l})+o(1)$ in the normalized expectation. The same error estimate holds with a bounded test since disagreement probabilities bound the absolute error, using the positive kernels for the symmetric differences in the telescoping expansion. At fixed $l$ the initial segment test and terminal state at the entrance to those last blocks factor in the limit by the rank-one product estimate for survival to that time. The only remaining shift is tested in the last blocks. Letting $l\to\infty$ gives factorization of the limiting mixed expectations. The uniform exponential moments from the wall proof allow identification by moment generating functions. Include evaluations of $U$ among these coordinates and use the meander tightness to obtain the joint assertion with the full path.

We can take maxima on growing initial segments in this conclusion. After rescaling to wall one and writing the horizon as $T$, the conditional probability of a nonnegative value at some time in $[R,T]$ is $O(R^{-c})$ for $T\ge R\ge e^2$. Indeed on the unit log block starting at $j$, the normalized output must have supremum between zero and $e^{-Hj}$ for such a visit on survival. By regression and kernel interpolation as in [the moving boundary estimate](supporting/fractional/moving.md), the corresponding transition divided by $e^{-\theta}$ has norm $O(e^{-c j})$. The surrounding normalized products are uniformly bounded, and the survival probability is comparable to $T^{-\theta}$. Sum over full blocks and cover a final partial block by the unit interval ending at $\log T$. This proves the estimate. The same tail bound passes to the limiting initial process on finite segments by total variation and then to infinite time. On compact initial intervals its law is absolutely continuous by the initial-law formula. Its maximum is positive and unique and is attained in finite time almost surely. Truncation now proves (2).

The pair has the useful representation
$$
           \Pr(S_K\le s)=(s/K)^\alpha\quad(0<s<K),\qquad
           R_K=S_K^{1/H} W,                                         \tag{3}
$$
where $W>0$ is finite and independent of $S_K$, with law independent of $K$. The first assertion follows by taking ratios of the two one-sided probabilities. Given $S_K\le s$ the pair has law $(S_s,R_s)$ by conditioning in (2), and this equals $(s S_1,s^{1/H}R_1)$ in law by scaling. Thus the conditional distribution of $R_K/S_K^{1/H}$ given $S_K\le s$ does not depend on $s$ or $K$, giving (3).

## 2. Randomizing where the arms end

Take $a$ in $J=[b,2b]$ with $b>0$ sufficiently small. In [§§2–3 of the wall proof](p4d-excursions.md) use the two arms of length $a$ and set $Z=B(1)=0$. Under the independent reference law let $U,V$ be the two standard motions. The actual bridge on its two arms has values $a^H U(u)$ and $a^H V(u)$ at times $au$ and $1-au$, with the reference law multiplied by likelihood $L_a$ from (5) there. Write $T_a(v)=a+(1-2a)v$, $0\le v\le1$. In the middle, at times $T_a(v)$, the bridge has conditional mean $m_a(v)$ from §3 there, plus an independent centered residual of law $\nu_a$. Define
$$
     F(a,m,h)=\nu_a\{\xi:\ \max_{0\le v\le1}(\xi(v)+m(v))\le h\}.
$$
This function is continuous when $m(0),m(1)<h$, using the uniform norm on $m$. In fact $\nu_a$ varies weakly continuously as verified below, and the maximum has no atom at $h$ by the positive interior Cameron–Martin bump of the wall proof.

We give details to ensure the conditioned limits in that proof permit a **random** $a$. Under the independent reference arms conditioned by $M_U,M_V\le x$ we have
$$
                 \sup_{x>0}\mathbf E[\sup_{a\in J} L_a^2
                           \mid M_U,M_V\le x]<\infty .                \tag{4}
$$
Indeed the covariance expansion $D_a$ in (4) of the wall proof uses the same fixed controlled vectors for all $a$. Its coefficients are constant multiples of powers of $a$ with strictly positive exponents, so the sum of their suprema in absolute value is small by taking $2b$ small. The inverse expansion for $D'_a$ has the same absolute majorant property by summing the Neumann series. The determinant varies continuously and stays bounded away from zero. The Jensen estimate there for the exponential of the quadratic form now applies to the absolute majorant, proving (4). The quadratic series tails tend to zero in expected uniform norm by the same coefficient sums and the uniform second moments. Hence the likelihood field has a continuous version and converges in law on $C(J)$ as $x\downarrow0$, jointly with the controlled coordinates by finite truncation.

The mean field converges in law on $C(J\times[0,1])$. To check tightness, write it as in §3 there using the cross-covariance vector of $B(T_a(v))$ with the two arms and $Z$, then applying $(I+D_a)^{-1}$ and setting $Z=0$. Each arm component of the vector changes by at most
$$
                C_b (|a-a'|+|v-v'|)^H
$$
times a controlled unit vector. For example, putting $T=T_a(v)$ and writing $R$ for the fractional Brownian covariance, its left component has covariance against $U(u)$ equal to $a^H R(T/a,u)$. The right component has covariance against $V(u)$ equal to $a^H[R((1-T)/a,u)-R(1/a,u)]$ by reversal of increments. For arguments $s\in[1,1/b]$ the representer of $R(s,\cdot)$ is the projection of a motion at $s$ onto its unit segment, hence is $H$-Hölder in Hilbert norm. For $u\le1/2$ the formula gives $|R(s,u)|\le C_b u^{\min(2H,1)}$ and $|\partial_s R(s,u)|\le C_b u$. For $u\ge1/2$ use the norm bound. This proves the controlled estimates. The scalar component also varies Hölder continuously. The coefficients in $D_a$ have summable absolute derivative bounds on $J$, by geometric convergence on a slightly larger interval. This holds for $D'_a$ as well by termwise differentiation of the Neumann series. Thus applying the inverse preserves the estimates up to constants. The conditional moments in (3) of the wall proof and Kolmogorov's criterion now give tightness in the two parameters, with finite-dimensional convergence as there. The residual covariance is continuous in $a$ from the same formulas. For each fixed $a$ residual increments have variance at most $|v-v'|^{2H}$ by projection, proving weak continuity of $\nu_a$.

It follows from §1, finite truncation and tightness that for $x=K t^H$ the fields $L_a,m_a$ converge jointly with both pairs in (2), and their limits are independent of those pairs. Denote the field limits by $L_a^*,m_a^*$. Their law is independent of $K$. At the ends of the middle interval $m_a^*$ is strictly negative simultaneously for all $a\in J$, since the two values are $a^H$ times the two negative meander endpoints. These identities follow for all $a$ by continuity from a countable dense set.

Write $D_H,C_H$ for the constants in [the wall proof](p4d-excursions.md), and $D^\circ=D_H/\varphi(0)$. For every fixed $a\in J$ we have
$$
              \mathbf E[L_a^* F(a,m_a^*,0)]
                         =D^\circ a^{2\theta}/C_H^2 .               \tag{5}
$$
Indeed the probability that the bridge maximum is at most $a^H x$ is asymptotic to $D^\circ (a^H x)^{2\alpha}$ by (1) of the wall proof. It is also $\Pr(M_U\le x)^2$ times the conditioned mean of $L_a F(a,m_a,a^H x)$. Use (4), continuity at the limiting arguments and $\Pr(M_U\le x)\sim C_H x^\alpha$.

## 3. Extracting a density

Let $w$ be a continuous probability density supported inside $(b,2b)$. Average the decomposition of §2 over $a$ with this density. A bridge maximum occurring before $b$ must occur on the left arm, at time $a\tau_U$. The other arm and the middle must both stay below $a^H M_U$. Changing variables $t=a\tau_U$ for each reference sample gives a version of the density for $0<t<b$,
$$
      t f^\circ(t)=
        \mathbf E\!\left[
          a w(a)\mathbf1_{\{M_V\le M_U\}}
                     L_a F(a,m_a,a^H M_U)\right]_{a=t/\tau_U}.       \tag{6}
$$
The substitution is inside the expectation and the integrand is zero for $a\notin J$. The identity follows by testing against bounded nonnegative functions of the time and using Tonelli. The continuous field versions ensure measurability. This version is continuous for $0<t<b$ by dominated convergence. On $M_V\le M_U$ both arm endpoints are strictly below the threshold almost surely, and (4) supplies an integrable majorant. The averaging requires only convergence in law of the early maximum time.

First restrict (6) to $M_U,M_V\le K t^H$. Divide by $t^{2\theta}$. By independence the two conditioning probabilities give a factor tending to $C_H^2 K^{2\alpha}$. Use §2 for the remaining expectation. There is no limiting tie of the two scaled maxima by (3), the threshold in $F$ tends to zero, and $a w(a)$ vanishes near the ends of $J$. Thus (4), joint convergence and (5) give the limit
$$
      D^\circ K^{2\alpha}
         \mathbf E\!\left[
          R_K^{-1-2\theta}w(1/R_K)
          \mathbf1_{\{\widetilde S_K\le S_K\}}\right],              \tag{7}
$$
where $\widetilde S_K$ is an independent copy of $S_K$.

The discarded part is negligible uniformly as $K\to\infty$. To see this take a dyadic range $k t^H<M_U\le 2k t^H$, $k\ge K$, and put $x=2k t^H$. On the support of (6), $\tau_U\le t/b$ and $M_V\le x$. We have
$$
       \Pr(M_U\le x,\ \max_{[0,t/b]}U> k t^H)
                      \le C\Pr(M_U\le x)e^{-c k^2}.                  \tag{8}
$$
For $x\le1$ rescale to wall one and horizon $T=x^{-1/H}$. The extra event requires crossing $1/2$ by time $1/(b(2k)^{1/H})\le1$ for large $K$, of unconditional probability at most $C e^{-c k^2}$ by self-similarity and the Gaussian supremum bound. The subprobability density at physical time one with both survival and this test has $L^2$ norm at most the square root of that probability by conditional Jensen. The remaining survival transition has norm $O(T^{-\theta})$ by the bounded normalized products of the wall proof. This gives (8) after decreasing $c$. For $x>1$ the same supremum estimate alone suffices. Apply Cauchy–Schwarz under the two independent conditions of maximum at most $x$, using (4) and (8). Since $\Pr(M_U\le x)\le Cx^\alpha$, the dyadic contribution divided by $t^{2\theta}$ is at most $C k^{2\alpha}e^{-c' k^2}$, as needed.

Finally integrate out $\widetilde S_K$ in (7) and use (3). Writing $r=m^{1/H}W$ inside the integral, (7) becomes
$$
      D^\circ\alpha\,\mathbf E\int_0^K
                 m^{2\alpha-1}r^{-1-2\theta} w(1/r)\,dm .
$$
Let $K\to\infty$ and substitute $u=1/r$. Since $\alpha H=\theta$ the result is
$$
                   c_H^\circ=\theta D^\circ\,\mathbf E[W^{-2\theta}] .
$$
This is positive because $0<W<\infty$ almost surely, and finite by the uniform tail estimate and the finite truncated limits. This proves (1).

## Sources and scope

[Delorme and Wiese (2016)](https://doi.org/10.1103/PhysRevE.94.052105) study the bridge maximum time, maximum value and positive occupation. Their [equations (81)–(82)](https://arxiv.org/pdf/1605.04132#page=9) display the logarithmic endpoint term in the first-order expansion around $H=1/2$ and resum it into the power $1-2H$. Our result concerns the endpoint equivalent for the maximum time for every fixed $0<H<1$. It makes no claim to determine the full distribution or validate the shape function in that expansion. The Brownian bridge case is classical and has constant density one.

The comparison covered both local collections, Semantic Scholar citing titles for arXiv:1605.04132, arXiv including the October–December 2026 math.PR and cond-mat.stat-mech listings through 12 December, zbMATH, Crossref, DataCite including dissertation filters, GitHub README and Zenodo metadata. Searches included fractional Brownian bridge, time and location of the maximum, argmax, arcsine and extreme-value statistics. No prior proof of this all-index density equivalent surfaced. Some requests failed or were rate limited, including Crossref dissertation searches and OpenAlex. These checks cannot rule out overlooked work.
