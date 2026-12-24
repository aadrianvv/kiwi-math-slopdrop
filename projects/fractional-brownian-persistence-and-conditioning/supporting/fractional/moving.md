# Integer observations and moving boundaries

> **Lean:** [Exact physical-time statements](../../../../formalization/KiwiLean/P4a/MovingSurvival.lean). The last partial interval is checked even when it contains no observation. The positive leading constants use a uniform Cameron–Martin comparison with the level-one survival probability, rather than a separate finite-prefix argument.

Use [the Markov realization of fractional Brownian motion](../../p4a-one-sided-survival.md). Suppose $b:[1,\infty)\to\mathbb R$ is continuous, or given only at the positive integers for integer observations. Assume
$$
                  |b(t)|\le C t^{H-\epsilon}\qquad(t\ge1)
$$
for some $\epsilon>0$. In either of the two models there exist $c>0$ and $\delta>0$ such that
$$
 \Pr\{B_H(t)\le b(t)\text{ at all observations }1\le t\le T\}
    =c T^{-(1-H)}(1+O(T^{-\delta})).                                 \tag{1}
$$
This includes any constant barrier for integer observations, in particular zero. It also accommodates either sign of logarithmic drift. The prefactor can depend on the barrier and observation scheme.

## 1. Comparison on unit intervals

Use logarithmic time and regard $K=K_1$ as an operator on all of $L^2(\mu)$ by zero extension outside $D_-$. In block $[m,m+1]$ in log time, let $K_m^{(b)}$ be the transition with the actual tests, with no killing at unobserved endpoints. Write $q=e^{-(1-H)}$, $P=f\langle g,\cdot\rangle$ as in the main proof with $f,g$ zero extended. We claim
$$
       \|K_m^{(b)}-K\|_{2\to2}=O(e^{-c_1m})                            \tag{2}
$$
for some $c_1>0$.

The log-time thresholds are bounded by $C e^{-\epsilon m}$, and the integer grid in this block has gaps at most $C e^{-m}$, including the distances to the two endpoints. The $H/2$-Hölder seminorm of $Y$ on a unit interval has finite mean by the Gaussian increment bound and the Kolmogorov continuity estimate with a sufficiently high moment. Thus except on an event of probability $O(e^{-Hm/4})$, the modulus at that mesh is $O(e^{-Hm/4})$. Moreover for every $0\le s\le1$ the supremum of $Y$ on $[0,s]$ has probability $O(\eta)$ to lie in $[-\eta,\eta]$, uniformly in $s$. Indeed write $Y(t)=r(t)Y(0)+W(t)$ with independent residual process. The covariance $r(t)$ is strictly positive by the defining fractional Brownian covariance and bounded below on this interval. Conditional on $W$, the supremum as a function of $Y(0)$ therefore increases with slope bounded below in the difference quotient sense. Use the bounded Gaussian density of $Y(0)$.

It follows that the two events defining the kernels differ on a set of stationary path probability $O(e^{-c_2m})$. The kernel for the symmetric difference is nonnegative, has this $L^1(\mu\otimes\mu)$ bound and is dominated by the free density of §2 of the main proof. That density belongs to $L^{2+\eta}$ for some $\eta>0$. Indeed for one correlated pair with correlation $s$ the likelihood ratio has moment of order $p$ under independence
$$
          (1-s^2)^{-(p-1)/2}(1-(p-1)^2 s^2)^{-1/2}
$$
when $(p-1)s<1$, by Gaussian integration. Use the strict bound on the largest singular value and summability of their squares. Interpolation gives exponentially small Hilbert–Schmidt norm and proves (2).

## 2. Products of block operators

Write $A=q^{-1}K$ and $A_m=q^{-1}K_m^{(b)}=A+E_m$. Then $\|A^j-P\|\le C e^{-c_3j}$ for $j\ge1$, and $\|E_m\|\le C e^{-c_1 m}$. Write $U_{r,m}=A_r\cdots A_{m-1}$, with empty product the identity. Expanding at the last perturbation gives
$$
             U_{r,m}=A^{m-r}+\sum_{j=r}^{m-1} U_{r,j} E_j A^{m-1-j}.
$$
The products are uniformly bounded by the discrete Gronwall inequality, equivalently by $C\prod_{j\ge r}(1+C\|E_j\|)$. For fixed $r$ the operators converge exponentially fast to
$$
         P+\sum_{j\ge r} U_{r,j} E_j P
             = f_r\langle g,\cdot\rangle,
                   \qquad \|f_r-f\|_2=O(e^{-c_1 r}).
$$
Indeed subtract the two expansions and convolve the exponentially decaying errors. The last term, where $A^0=I$, obeys the corresponding bound with a larger constant. Positivity gives $f_r\ge0$.

In particular $\langle 1,f_0\rangle>0$. For large $r$ the function $f_r$ has nonzero positive mass on $\{Y<-1\}$ by convergence to $f$. Also $f_0=U_{0,r} f_r$. For such $r$, every strictly negative enough initial output (below $b(1)$) and every terminal output below $-1$ lie strictly below the endpoint thresholds. The surviving joint measure between these two sets has a strictly positive density there. For continuous observations this follows by the negative bump translation on $[0,r]$ in §3 of the main proof, using endpoint strictness and continuity of the transformed barrier. For the discrete model the finitely many interior tests can likewise all be forced by the bump. This proves positivity.

## 3. The final partial interval

For $\log T=m+s$, $0\le s<1$, let $v_{m,s}$ be the conditional probability of passing all actual tests in that last partial block, as a function of its initial state. Its norm is at most one. For the leading projection only initial outputs in $D_-$ matter, where
$$
                \|\mathbf1_{D_-}(v_{m,s}-K_s1)\|_2=O(e^{-c_4m})
$$
uniformly in $s$. Indeed whenever a test is present the mesh and supremum argument of §1 applies, using conditional Jensen to bound the squared norm by the stationary probability of disagreement. If no discrete test is present then $s=O(e^{-m})$, and a path from $D_-$ reaching zero must start within its modulus of zero. This also handles $s=0$, with $K_0$ the identity on $D_-$. By the adjoint eigenrelation $\langle g,K_s1\rangle=q^s\langle g,1\rangle$. Consequently the required probability equals
$$
 q^m\langle 1,U_{0,m}v_{m,s}\rangle
    =q^{m+s}\left(\langle 1,f_0\rangle\langle g,1\rangle+
                       O(e^{-c_5m})\right),
$$
proving (1).
