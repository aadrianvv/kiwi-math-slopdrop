# The fractional Brownian meander and inverse exponential penalization

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r026.md)

Let $B$ be standard fractional Brownian motion of Hurst parameter $0<H<1$, and put $\theta=1-H$. Write
$$
 X_T(t)=T^{-H}B(Tt),\quad 0\le t\le1,\qquad
 I_T=\int_0^T e^{-B(s)}\,ds .
$$
We propose the following answers to the conditioning problems in [Aurzada, Buck and Kilian (2019 preprint), equations (1)–(3)](https://arxiv.org/pdf/1907.07608#page=1).

**Theorem.** There is a common limiting law $\mathcal M_H$ on $C[0,1]$ for $X_T$ under each of the following weights, divided by its expectation.

1. The indicator of $B(s)\ge-1$ on $[0,T]$.
2. The indicator of $B(s)\ge b(s)$ from time one through $T$, observed continuously or at the integers, with $|b(s)|\le C s^{H-\epsilon}$ for some $\epsilon>0$ and $b$ continuous in the continuous model.
3. $I_T^{-p}$ for any fixed $p>0$.

Each normalization is $c T^{-\theta}(1+O(T^{-\delta}))$ with $c,\delta>0$ allowed to depend on the weight and $H$. In particular the *order* of the negative moments is independent of $p$. The limiting paths start at zero and are strictly positive everywhere else. Convergence holds in the uniform topology and in total variation on every fixed $[a,1]$, $a>0$. For weight 1 the **unscaled** initial process on each fixed interval converges in total variation as well, to a different process conditioned to stay above $-1$ forever. This gives a fractional counterpart of the second, Bessel-type limit in the source.

## 1. Why the distinction matters

For $p=1$, the law displayed in [Theorem 2.1 of arXiv:1907.07608v2](https://arxiv.org/pdf/1907.07608v2#page=3) has density proportional to $B(1)-\min_{[0,1]}B$ with respect to the original path law. It cannot be the limit in (3) of that preprint. Here is a check independent of the spectral arguments.

Let $D_T$ be the maximum oscillation over pairs at distance at most one on $[0,T]$. By covering with overlapping intervals of length two, stationary increments and the Gaussian supremum bound,
$$
 \Pr(D_T>\epsilon T^H/2)\le C(T+1)e^{-c\epsilon^2 T^{2H}}
$$
for fixed $\epsilon>0$ and large $T$. Outside that event, if $\min X_T\le-\epsilon$, then $I_T\ge e^{\epsilon T^H/2}$ by using a unit interval containing the minimizer. Also $I_T^{-1}\le\exp(\sup_{[0,1]}B)$ has bounded second moment. By Cauchy–Schwarz and [Molchan's classical equivalent](https://doi.org/10.1007/s002200050669) $\mathbf E I_T^{-1}\sim H\,\mathbf E[\sup_{[0,1]}B]\,T^{-\theta}$, the weighted probability of this negative excursion tends to zero. The proposed density gives positive mass, for example, to $B(1/2)<-2\epsilon$ and $B(1)>0$.

The issue in §3, steps 2–3 of the preprint is interchanging differentiation with expectation for a moving indicator. Almost sure local constancy at a fixed time does not dominate its difference quotients. The bound given there controls the derivative of the other factor. The same issue is visible for $\mathbf1_{\{U<t\}}$ and a uniform $U$ on $[0,1]$. Our comparison concerns the cited version. Version v1 (17 July 2019) states the same Theorem 2.1 with the same argument. The journal version ([Stochastic Process. Appl. 130(11) (2020) 6625–6637](https://doi.org/10.1016/j.spa.2020.06.004)) was not compared; its Crossref record lists no correction (checked 12 December 2026).

## 2. The terminal law

Use the [compact Markov representation](p4a-one-sided-survival.md) with sign reversed so the surviving side is positive. Write $Y(u)=e^{-Hu}B(e^u)$, $Z$ for the stationary state, $\mu$ for its law, and $K_s$ for the transition killed on leaving the positive side. Denote the two positive eigenfunctions by $f,g$ as there, extended by zero, with $\langle g,f\rangle=1$. Put $q=e^{-\theta}$ and $P=f\langle g,\cdot\rangle$. Then
$$
        \|q^{-s}K_s-P\|\le C e^{-cs},\qquad s\ge1 ,
$$
on $L^2(\mu)$. The free transition density for each fixed positive duration belongs to $L^{2+\eta}$ for some $\eta>0$ by [the block estimate](supporting/fractional/moving.md).

For $L>0$ the meander on $[e^{-L},1]$ has this description. Start the Markov process at log time $-L$ with density $g/\langle g,1\rangle$ relative to $\mu$. Condition on staying positive until log time zero and output $t^H Y(\log t)$. The survival probability is $q^L$, by the left eigenrelation. The laws are consistent as $L$ increases, by the same relation. They are supported on strictly positive paths there. Indeed the free stationary minimum has no atom at zero by regression on the first output, whose covariance with each output on this compact interval is strictly positive. Absolute continuity gives the same null event under the conditioning.

## 3. Long products

In cases 1 and 2 use the actual indicators in log time, including in case 1 the initial weight up to physical time one. For case 3 first use $e^{-x I_T}$ at a fixed $x>0$. Factor it at physical time one and on successive blocks by additivity of the integral. The initial weights induce densities $h$ relative to $\mu$ at log time zero. We have $0\le h\le1$. In case 3 also $\|h\|_2\le C_N(1+x)^{-N}$ for every $N$, by Jensen and $I_1^{-1}\le e^{\sup_{[0,1]}B}$.

Let $A_m$ be the transition with the actual weight on $[m,m+1]$ in log time divided by $q$. Write $A=q^{-1}K_1$. For the indicators $\|A_m-A\|\le C e^{-cm}$ by the moving boundary proof. In case 3 the same bound, with constants independent of $x$, holds from
$$
       m\ge m_x=\left\lceil C_H'\log(2+|\log x|)\right\rceil
$$
onwards, for a sufficiently large $C_H'$. Indeed set $d=e^{-Hm/4}$. The stationary minimum has probability $O(d)$ to lie in $[-2d,2d]$. The $H/2$-Hölder seminorm exceeds $e^{Hm/4}$ with probability $O(d)$. Off both events, if the minimum is positive then the block's contribution to $x I_T$ is at most $x e^{m+1}\exp(-2d e^{Hm})$. If negative, on an interval of length at least $e^{-m}$ the output $Y$ is below $-d$, so that contribution is at least $x\exp(d e^{Hm})$. Thus the stationary mean absolute error of the weight relative to the survival indicator is $O(d)$. Domination by the free density and interpolation give the operator estimate. The same proof applies to a fixed positive duration or uniformly to durations in $[1,L+2]$ for fixed $L$.

Write $U_{r,n}=A_r\cdots A_{n-1}$, and $m_*=0$ or $m_x$ as appropriate. By the product argument of [§2 here](supporting/fractional/moving.md), for $n\ge r\ge m_*$,
$$
 \|U_{r,n}-f_r\langle g,\cdot\rangle\|\le C e^{-c'(n-r)},
 \qquad f_r\ge0,\quad\|f_r-f\|_2\le C e^{-cr}.
$$
Indeed expand at the last perturbation, use boundedness of the powers of $A$ and sum the resulting convolution of two exponential bounds. For earlier $r$ extend $f_r$ by the product relation $f_r=U_{r,m_*} f_{m_*}$. Using $\|A_j\|\le q^{-1}$ gives the following bounds for all $0\le r\le n$ with $D=C e^{C m_*}$ after increasing $C$,
$$
 \|U_{r,n}\|\le D,\qquad
 \|U_{0,n}-f_0\langle g,\cdot\rangle\|\le D e^{-c'n}.
$$
The number $\langle h,f_0\rangle$ is strictly positive. For case 2 this is the moving boundary argument. In case 1 the initial density has positive mass on $Y(0)>0$, by the positive small-ball probability and symmetry. From there the strictly positive killed kernel gives the result by taking $r$ large. In case 3 the weights are positive almost surely and we use positivity of the free kernel.

For a functional of absolute value at most one of the terminal window of length $L$, split at the integer $n=\lfloor\log T-L\rfloor-1$. Put $s=\log T-n$. The remaining weighted conditional expectation $v$ given the state at $n$ has norm at most one. Replacing the actual weight there by survival above zero costs $O_L(D e^{-c'n})$ in $L^2$ by conditional Jensen and the stationary error bounds. For the indicators this follows also from the same grid and supremum estimate as on a unit interval since $1\le s\le L+2$. Therefore, writing $F$ for the functional of the rescaled path,
$$
 q^{-\log T}\mathbf E[\text{weight}\cdot F(X_T)]
 =q^{-s}\langle h,U_{0,n}v\rangle
 =\langle h,f_0\rangle\langle g,1\rangle\,\mathbf E_{\mathcal M_H}F
      +O_L(D^2\|h\|_2 e^{-c'n}).
$$
Here and below the exponential rates may be reduced. In case 3 integrate against $x^{p-1}dx/\Gamma(p)$, which gives the inverse power exactly. The error is integrable since $D$ grows at most polynomially in $|\log x|$. This proves the claimed normalizations and terminal total variation estimates.

## 4. Tightness at zero and the initial law

Under all three normalized laws the expectation of $\sup_{[j,j+1]}|Y|$ is uniformly bounded for integer $0\le j<\log T$, including an incomplete block. Indeed insert this factor in the relevant block, extending the last block with free evolution up to the next integer. The kernel with the factor has bounded operator norm uniformly. Its density relative to $\mu\otimes\mu$ is bounded by the free density times the free conditional expectation of the supremum given both endpoints. Its squared integral is bounded by Hölder under the free joint law, since the free density has a moment of order $1+\eta$ under that law and the supremum has moments of every order. The surrounding products are bounded after normalization as above, with an absolute additional factor for the last partial block. The initial density contributes $\|h\|_2$, so the bound remains integrable in case 3. Inserting $\sup_{[0,1]}|B|$ in the initial weight likewise gives a bounded normalized expectation by the same moment estimates.

Summing with weights $e^{H(j+1)}T^{-H}$ shows that the normalized expectation of $\sup_{t\le a}|X_T(t)|$ is $O(a^H+T^{-H})$. Together with convergence on $[a,1]$ this proves tightness and convergence on $[0,1]$, giving the continuous version of the law in §2.

For case 1 let $r\ge0$ be a fixed integer. On paths through physical time $e^r$ the limiting law is given by the following weight on the original stationary realization, normalized to integrate to one,
$$
             \mathbf1_{\{\min_{[0,e^r]}B\ge-1\}} f_r(Z(r)).
$$
Indeed the remaining normalized probability converges in $L^2(\mu)$ to $f_r\langle g,1\rangle$ by the same proof starting at $r$. This gives total variation convergence since the initial weight is bounded. The laws are consistent and define a continuous process on the half-line. The prefix and any fixed rescaled terminal window are asymptotically independent by the same rank-one product formula with a bounded prefix test inserted.

See also the [historical notes](supporting/fractional/conditioning-prior.md).

## Prior work and what is new

- **Source and setting.** The three conditionings (1)–(3) and the question are those of [Aurzada, Buck and Kilian, arXiv:1907.07608](https://arxiv.org/abs/1907.07608), published in [Stochastic Process. Appl. 130 (2020) 6625–6637](https://doi.org/10.1016/j.spa.2020.06.004). Their Theorem 2.1 states a limit for (3) with $p=1$. §1 above explains why the law printed there cannot be that limit.
- **The case $H=1/2$.** Under conditioning (1) the limit is the Brownian meander ([Durrett, Iglehart and Miller, Ann. Probab. 5 (1977) 117–129](https://doi.org/10.1214/aop/1176995895)). The unscaled limit (2) is the three-dimensional Bessel process started at $1$ and shifted by $-1$, as recalled in the source. The theorem above contains these classical facts as its case $H=1/2$.
- **Normalizations.** [Molchan (1999), Statement 1](https://doi.org/10.1007/s002200050669) gives $\mathbf E I_T^{-1}\sim H\,\mathbf E[\sup_{[0,1]}B]\,T^{-\theta}$. This is used in §1 and is restated in the source and in [Mönch, arXiv:2607.21374v2, Remark 2.3](https://arxiv.org/pdf/2607.21374v2#page=5). For case 1 the power-saving normalization is the [one-sided theorem](p4a-one-sided-survival.md), and for case 2 it is the [moving-boundary note](supporting/fractional/moving.md).
- **Method.** The Markov realization, the spectral gap of the killed operator and the block-product estimates are those of the [one-sided theorem](p4a-one-sided-survival.md) and [moving.md](supporting/fractional/moving.md). The new ingredients are the comparison of the weights $e^{-xI_T}$ with the survival indicator from block $m_x$ onwards, the integration in $x$, and the tightness estimate at time zero.
- **Related but different.** [Mönch, Theorems A and B](https://arxiv.org/pdf/2607.21374v2#page=4) constructs local laws at the maximum for $H<1/2$, including hard-wall laws obtained by conditioning on a nonpositive path near the maximizer. Those are local tangent laws, not the macroscopic meander here.
- **What is new here.** For every $0<H<1$: one limiting law $\mathcal M_H$ for the rescaled path under continuous or integer-time conditioning above $-1$ or above a slowly moving barrier, and under every inverse power $I_T^{-p}$; the normalizations $cT^{-\theta}(1+O(T^{-\delta}))$, in particular for $\mathbf E I_T^{-p}$ with $p\ne1$; total variation convergence away from time zero; strict positivity of the limit; and the unscaled limit under conditioning (1). For $p=1$ the result replaces the limit stated in the source.

## Reproducibility

The proof uses no computation, and no script is bundled.
