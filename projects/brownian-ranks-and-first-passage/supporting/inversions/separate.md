# The reversal coefficient differs from estimate (30)

The coefficient $K(1)/4$ for the exponent of avoiding full reversal in units of $N^4/N!$ is **strictly larger** than $1/(2e^3)$, the value suggested by [Ben-Naim (2010), Eq. (30)](https://arxiv.org/pdf/1010.2563#page=7). In fact
$$
          K(1)\ge\frac1{\pi^2/2+\pi}>\frac2{e^3}.
$$

Work in the [orthant problem](../../p10d-orthant-hitting.md), where the positive orthant is forbidden and $\beta=\beta_1(N)\sim K(1)N^2 2^{-N}$. Let $P_t$ be the free stationary Ornstein–Uhlenbeck semigroup on standard Gaussian measure $\mu$, with coordinate correlation $e^{-t/2}$. Let $\nu$ be the uniform mixture of the $N$ face distributions. On face $i$, coordinate $i$ is zero and all others are independent positive half-normal variables.

Write $p_t(x,y)$ for the free transition density relative to $\mu$. Define
$$
    C_N(t)=\iint p_t(x,y)\nu(dx)\nu(dy),\qquad
    B_N=\int_0^\infty (C_N(t)-1)dt.
$$
For a smooth compactly supported test $f$ in the open complement of the closed orthant, extended by zero,
$$
                     (\mathbf E_\mu f)^2\le
                    B_N\,\frac12\int|\nabla f|^2d\mu .                 \tag{1}
$$
Indeed $h_\epsilon=P_\epsilon\nu-1$ is a centered density difference in $L^2(\mu)$ for $\epsilon>0$, with squared norm $C_N(2\epsilon)-1$ by symmetry and composition. By Cauchy–Schwarz on the nonconstant Hermite modes, whose decay rates are their degrees divided by two,
$$
  |\langle f,h_\epsilon\rangle|^2
  \le\frac12\int |\nabla f|^2d\mu\int_0^\infty
                      \langle h_\epsilon,P_t h_\epsilon\rangle dt.
$$
The last integral equals $\int_{2\epsilon}^\infty(C_N(t)-1)dt$. As $\epsilon\downarrow0$, $\int P_\epsilon f\,d\nu\to0$ since $f$ vanishes on the faces. This gives (1). Gaussian Poincaré bounds the variance by $\int|\nabla f|^2d\mu$. Adding to (1) and taking the Rayleigh infimum yields $\beta\ge1/(B_N+2)$.

Put $q(t)=1-\pi^{-1}\arccos(e^{-t/2})$. A coordinate positive at both ends contributes $2q(t)$ after normalization by the half-normal masses. A coordinate pinned at one end and positive at the other contributes one by symmetry. A coordinate pinned at both ends contributes $(1-e^{-t})^{-1/2}$ by the Gaussian density. Thus
$$
 C_N(t)=2^N\left[\frac{1-1/N}{4}q(t)^{N-2}
       +\frac{q(t)^{N-1}}{2N\sqrt{1-e^{-t}}}\right].
$$
Here $C_N(\infty)=1$. On $t\ge1$, the mean value theorem in $e^{-t/2}$ bounds $2^{-N}(C_N(t)-1)$ by $C N q(1)^{N-3}e^{-t/2}$ for $N\ge3$. On $0<t\le1$ set $t=s/N^2$. The rescaled integrand $2^{-N}(C_N(s/N^2)-1)$ is bounded by $C(1+s^{-1/2})e^{-c\sqrt s}$ and tends to
$$
                     (1/4+1/(2\sqrt s))e^{-\sqrt s/\pi}
$$
by $1-q(t)\sim\sqrt t/\pi$. Consequently
$$
            B_N\sim\frac{2^N}{N^2}
                 \int_0^\infty(1/4+1/(2\sqrt s))e^{-\sqrt s/\pi}ds
               =\frac{2^N}{N^2}(\pi^2/2+\pi).
$$
The bound on $\beta$ proves the assertion.
