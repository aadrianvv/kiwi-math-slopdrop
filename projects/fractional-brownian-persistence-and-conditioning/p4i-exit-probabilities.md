# Which end of the interval is hit first?

Let $B$ be standard fractional Brownian motion of Hurst index $0<H<1$. For $0<x<1$ let $\tau_i$ be the first time $x+B$ hits $i$, for $i=0,1$. Put $\theta=1-H$ and $\phi=\theta/H$. Then for some $c_H,\delta>0$,
$$
            Q(x):=\Pr(\tau_1<\tau_0)
               =c_H x^\phi(1+O(x^\delta))\qquad(x\downarrow0).
$$
This proves the fractional Brownian case of the boundary prediction of [Majumdar, Rosso and Zoia (2009 preprint), p. 2 and Fig. 3](https://arxiv.org/pdf/0911.3815#page=2). In fact there is a nonzero finite measure $\Lambda$ on $(0,\infty)$ such that
$$
     \left\|x^{-\phi}\Pr(\tau_1\in\cdot,\ \tau_1<\tau_0)-\Lambda\right\|_{\rm TV}
                       =O(x^\delta).                                 \tag{1}
$$
Thus the successful exit time has a conditional limit in total variation. By scaling, in a box of length $L$ one uses the starting fraction $x/L$ and measures time in units $L^{1/H}$.

## Upper hits from the terminal law

Use the positive-side [meander representation, §2](p4c-meander.md#2-the-terminal-law), with log-time output $Y$, stationary state law $\mu$, killed semigroup $K_s$ and left eigenfunction $g$. Put $\nu=g\mu/\langle g,1\rangle$. Under this initial law the state after time $s$ on survival has subprobability law $e^{-\theta s}\nu$. We use strict positivity up to each tested time, which gives the same semigroup by the stationary minimum's absence of an atom at zero and absolute continuity.

For $R>0$, start from $\nu$ and let $U_R$ be the first log time $u\ge0$ at which $e^{Hu}Y(u)\ge R$, including time zero if already above. Let $\rho$ be the first zero of $Y$. Define a measure
$$
     F_R=R^\phi\Pr_\nu\{e^{U_R}/R^{1/H}\in\cdot,\ U_R<\rho\}.
$$
For $0\le s\le1$ compare the event with the experiment that requires survival to $s$ and only begins looking for upper hits then. The resulting measure is exactly $F_{R e^{-Hs}}$, since $R^\phi e^{-\theta s}=(R e^{-Hs})^\phi$ and the rescaled time is unchanged. The two experiments differ only if the upper level is reached on $[0,s]$. Consequently for $R\ge1$
$$
    \|F_R-F_{R e^{-Hs}}\|_{\rm TV}
       \le 2R^\phi\Pr_\nu\{\sup_{[0,1]} Y\ge e^{-H}R\}
       \le C e^{-cR^2}.                                               \tag{2}
$$
Use Cauchy–Schwarz with $g\in L^2(\mu)$ and the Gaussian supremum bound under stationarity. Comparing any two levels $R'\ge R\ge1$ by geometric steps of ratio $e^H$ and one fractional step makes the errors summable, bounded in total by $C'e^{-c'R^2}$. Hence $F_R$ tends in total variation to a finite measure $F_\infty$ at this rate. Its mass is positive. The experiment delaying the upper test has a smaller success event, so the masses are nondecreasing in $R$, and $F_1$ has positive mass since $g>0$ on $Y>0$.

## Starting near zero

By self-similarity the experiment in (1) is equivalent to starting $1+B$ between $0$ and $D=1/x$ and dividing its physical hit time by $D^{1/H}$. Set $R=\log D$ and $T=(D/R)^{1/H}$. Delaying the upper test until $T$ costs at most $C D^\phi e^{-cR^2}$ in the scaled total variation norm by the Gaussian maximum bound on $[0,T]$.

By [the initial translation and spectral estimate](p4a-one-sided-survival.md#4-the-exponent-and-the-prefactor), the state representing $t^{-H}(1+B(t))$ at $t=T$ on survival above zero has subprobability law
$$
       T^{-\theta}\big(C_H\nu+O_{\rm TV}(T^{-d})\big)
$$
for some $C_H,d>0$. Indeed impose survival to physical time one, translate the rate-$H$ coordinate as in that proof with signs reversed, then apply the adjoint of $K_{\log T}$ to the resulting $L^2$ density. Strict and weak survival agree by regression on compact intervals away from zero and continuity at zero. From this state the future normalized output uses the ordinary free innovations until hitting, with upper level $R$ in units $T^H$. The scaled measure for the delayed test is therefore
$$
                 C_H F_R+O_{\rm TV}(R^\phi T^{-d}),
$$
since $D^\phi T^{-\theta}=R^\phi$. Combining with (2) proves (1) with $\Lambda=C_H F_\infty$ and, for example, $\delta=d/(2H)$.

## Moments and scope

The convergence in (1) also holds when both measures are multiplied by $t^p$ for any fixed real $p$, with a possibly smaller power saving. Indeed for each $m>0$ and $U\ge2$,
$$
 \Pr(\tau_1<\tau_0,\ \tau_1\notin[1/U,U])\le C_m U^{-m}
                    \qquad(0<x\le1/2).
$$
For an early exit use the Gaussian supremum bound after scaling. A late exit requires $x+B$ to be in the box at all times $jU/k$, $1\le j\le k$, for any fixed integer $k>m/H$. The vector after scaling by $U^{-H}$ has bounded density independent of $U$ up to translation, giving $O_k(U^{-Hk})$. Nondegeneracy follows, for example, from absolute continuity of the successive state transitions in log time and the Gaussian marginal output. Thus the scaled measures have tail bounds $C_m x^{-\phi}U^{-m}$. The limit measure itself has bounds $C_n U^{-n}$ for every $n$ by using (1) at $x=U^{-b}$ with $b\delta>n$ and then choosing $m>b\phi+n$. Finally truncate at $U=x^{-\delta/(2+2|p|)}$. On the central interval use (1) times $U^{|p|}$, and sum the tail bounds on dyadic shells with $m,n$ sufficiently large.

The scope here is a fixed interval and fixed $H$. [Wiese, Eqs. (4)–(5) and §IV B](https://arxiv.org/abs/1807.08807) recalls this prediction and studies the splitting function perturbatively around $H=1/2$. We do not assert a closed form in the interior. The splitting calculations in [this thesis, §7.1](https://arxiv.org/abs/2507.19937) concern self-interacting random walks. [Hartmann, Majumdar and Rosso, §V](https://arxiv.org/abs/2608.20226) study a fractional Brownian center with diffusing endpoints numerically. A screen of citing titles for the original paper, arXiv, DataCite including dissertations, GitHub README hits and Zenodo surfaced no prior all-$H$ proof with a prefactor and power saving. The screen is not exhaustive.
