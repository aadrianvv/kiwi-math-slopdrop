# Persistence under arbitrary fractional integration of fractional Gaussian noise

Write $B_h$ for fractional Brownian motion of index $0<h<1$. For $k>0$ put
$$
      X_{k,h}(t)=\int_0^t(t-x)^{k-h}\,dB_h(x),\qquad
      \alpha=k+1-h.
$$
This is $\Gamma(\alpha) I_{\alpha,h}$ in [Molchan's notation](https://arxiv.org/abs/2509.10265v1). Here $k$ denotes the self-similarity index, $\alpha$ the multiplicity of integration of the noise. Write
$$
 \Pr\{X_{k,h}(t)\le1,\ 0\le t\le T\}=T^{-\Theta(k,h)+o(1)}.
$$
The following estimate implies the strict monotonicity postulated after Statement 1.2 in [the September 2025 version](https://arxiv.org/pdf/2509.10265v1#page=4), also after Statement 1.3 in [the November 2026 revision](https://arxiv.org/pdf/2509.10265v12#page=5).

**Theorem.** For fixed $h$ and $0<k_0\le k<l\le\infty$,
$$
       \Theta(k,h)-\Theta(l,h)\ge c(k_0,h)(k^{-1}-l^{-1})
$$
with a positive constant. When $k_0>1$ there is a matching upper bound with a different constant. Here $\Theta(\infty,h)$ is the stationary persistence rate of the limiting covariance $C_h$ of (1). In particular $\Theta(\alpha+h-1,h)>\Theta(\alpha-h,1-h)$ when $h<1/2$ and $\alpha>1-h$.

## 1. The covariance from its two endpoint terms

The integral can equivalently be defined by integration by parts,
$$
 X_{k,h}(t)= t^{k-h} B_h(t)
   -(k-h)\int_0^t (t-x)^{k-h-1}(B_h(t)-B_h(x))\,dx ,
$$
which converges by Hölder continuity with any exponent in $(\max(0,h-k),h)$. This gives continuity by truncating the singularity uniformly on compacts and using the same Hölder bound at zero. Put $D(s,t)=\mathbf E X_{k,h}(s)X_{k,h}(t)$, $V=D(1,1)$, and $D(s,t)=V(st)^k r(\log(t/s))$ by scaling. The unit-variance stationary process $V^{-1/2}e^{-kx}X_{k,h}(e^x)$ has covariance
$$
 \boxed{\displaystyle
 r(t)=\mathbf E C_h(T(t,E)),\qquad
 C_h(t)=\frac{\cosh((h-1/2)t)}{\cosh(t/2)},\qquad
 T(t,v)=2\operatorname{arsinh}\big(e^{v/(2k)}\sinh(t/2)\big)}
 \tag{1}
$$
where $E$ has the mean-one exponential distribution. The formula at $k=\infty$ defines a stationary covariance by passage to the limit.

First let $h>1/2$. Integrating the mixed derivative of the fractional Brownian covariance gives
$$
 D(s,t)= h(2h-1)\int_0^s\!\int_0^t
      u^{k-h}v^{k-h}|s-t-u+v|^{2h-2}\,dv\,du .
$$
This follows first for endpoint-truncated kernels by step approximation, then by the integration-by-parts formula in $L^2$ and monotone convergence. Moving $s,t$ together leaves the integrand unchanged. Only two beta-integral boundary terms remain, giving
$$
 (\partial_s+\partial_t)D
 = A\big(s^{k-h}t^{k+h-1}+t^{k-h}s^{k+h-1}\big),\qquad
 A=h(2h-1)\operatorname{Beta}(k+1-h,2h-1).
$$
Here the derivative denotes the common shift derivative, including on the diagonal. Indeed on a new edge of length comparable to the old side, only the far corner may have a singularity, whose integral over an endpoint segment of length $\eta$ is uniformly $O(\eta^{2h-1})$. On the diagonal this gives $V=A/k$. Off it, substituting the scaling form gives differentiability of $r$ at positive arguments, since the log ratio has nonzero shift derivative, and
$$
                 r(t)-k^{-1}\tanh(t/2) r'(t)=C_h(t).
$$
Since $\partial_v T=k^{-1}\tanh(T/2)$, integration of the derivative of $e^{-v}r(T(t,v))$ proves (1).

For fixed $k>0$, both $D$ and the expression $V(st)^k\mathbf E C_h(T(\log(t/s),E))$ are real analytic in $0<h<1$. For $D$, insert the integration-by-parts representation and use the explicit fractional Brownian covariance with exponents $2h$ continued to complex $h$ near any $h_0\in(0,1)$. The mixed covariance of increments of lengths $a,b$ is bounded in absolute value by $C a^{\Re h} b^{\Re h}$. To see this, represent the powers $|x|^{2h}$ by
$$
    c(h)\int_0^\infty(1-\cos(xu))u^{-1-2h}\,du
$$
with analytic normalizer given by the reciprocal integral at $x=1$ near $h_0$. The mixed difference of cosines is bounded by $\min(2,au)\min(2,bu)$, and Cauchy–Schwarz gives the bound. The resulting integrals have endpoint majorants $C a^{k-1}b^{k-1}$, or the corresponding single factors. The expectation involving $C_h$ is analytic by its uniform exponential bound on compact substrips. Hence the identity extends to every $h$, with
$$
 V=\frac{h\Gamma(2h)\Gamma(k+1-h)}{k\Gamma(k+h)}>0
$$
by the same continuation.

## 2. Passing to stationary persistence

In (1) $C_h$ is positive, decreasing for $t>0$ and bounded by $2e^{-\delta t}$ there with $\delta=\min(h,1-h)$. Also $T(t,v)\ge t$ for $t,v\ge0$. Denote the stationary process by $Y$ and $p(L)=\Pr(\max_{[0,L]}Y\le0)$. Gaussian association gives supermultiplicativity, and $p(1)>0$ by regression on the initial value with uniformly positive regression coefficient. Thus the exponential decay rate exists and is finite. It is positive by sampling at sufficiently large fixed spacing so that every sampled covariance matrix has absolute off-diagonal row sums at most $1/4$. Comparing its density to independent normals of variance $5/4$ costs at most $(5/3)^{n/2}$ at $n$ samples.

For $T=e^L$ the original probability is at least $p(L)$ times the positive probability of meeting the wall on $[0,1]$ by association and the Gaussian small-ball property. For an upper bound discard times before $e^{\sqrt L}$. The stationary wall is then at most $\epsilon=V^{-1/2}e^{-k\sqrt L}$. Tilt by $\exp(-bZ-b^2\mathbf E Z^2/2)$ with $Z=\int_{\sqrt L}^L Y(t)dt$ and $b=C\epsilon$. For large $L$, $\mathbf E Z^2=O(L)$ and $\mathbf E Y(t)Z$ on this interval is bounded below by a positive constant. Thus a large fixed $C$ makes the probability at wall $\epsilon$ no greater than the tilted probability at zero. By Hölder with exponent $\epsilon^{-1}$ for the density this is at most $p(L-\sqrt L)^{1-\epsilon}\exp(O(L\epsilon))$, as needed.

## 3. Quantitative comparisons

Repeat [the reciprocal order comparison](../../p4h-persistence-gaps.md#3-quantitative-comparison-in-reciprocal-order) with $a=1/k$. With $x=e^{aE}\sinh^2(t/2)$ replace $D(x)$ there by
$$
     -2x\frac{d}{dx} C_h(2\operatorname{arsinh}\sqrt x)
       \asymp_h \frac{x}{(1+x)^{1+\delta}} .
$$
This follows from strict negativity of $C_h'$ on the positive axis, the Taylor coefficient $-h(1-h)/2$ at zero and the exponential asymptotic at infinity. Thus (2) there follows as before, shifting $E$ by one for the lower bound and using the multiplier bound $O_h(e^{aE})$ for the upper bound. For the long-lag repair take $S(t)=C_h(t/2)$. The original derivative is $O_h(e^{-\delta t})$ for $t\ge1$, and $S(t)-C_h(t)\gg_h e^{-\delta t/2}$ there. Hence the mixing proportion can be taken $C_h^*(u-1)e^{-\delta L/4}$, and the same orthant argument applies since the covariance at lag two is uniformly positive for bounded $a$. In the final step of that proof use $\lambda(b)\ge\Theta(\infty,h)>0$ from §2 in place of the Brownian lower bound $3/16$. The stated strict inequality follows by the symmetry $h\leftrightarrow1-h$ of (1).

## Scope

[Molchan's September 2025 preprint](https://arxiv.org/pdf/2509.10265v1#page=10), (26) and the discussion there, treats nonincrease. The strict comparison is already an explicit hypothesis on p. 4 of that version. Our argument uses the two boundary terms of the covariance integral and the earlier [spacing proof](../../p4h-persistence-gaps.md). No later revision supplies a proof ingredient. See the [literature checks](order-prior.md). We restrict the claim to varying the integration order at fixed noise index.
