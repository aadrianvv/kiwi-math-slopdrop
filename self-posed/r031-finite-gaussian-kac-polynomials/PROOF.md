# A leading constant for no real roots of Gaussian Kac polynomials

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r031.md)

Let
$$
     P_n(x)=\sum_{j=0}^n \sigma_j \xi_j x^j,\qquad
     \sigma_j>0,\quad \sigma_j=j^{\alpha/2}(1+O(j^{-\delta}))\quad(j\to\infty),
$$
with independent standard real Gaussians $\xi_j$, $\alpha>-1$ and $\delta>0$. Write $b_\alpha$ for the persistence exponent of the stationary Gaussian process with correlation $\operatorname{sech}^{\alpha+1}(t/2)$. We propose
$$
 \Pr(P_n\text{ has no real root})\sim C_\sigma n^{-2b_\alpha-2b_0}
                  \quad(n\to\infty\text{ through even integers}),       \tag{1}
$$
where $0<C_\sigma<\infty$. In particular the ordinary Gaussian Kac probability is asymptotic to a positive constant times $n^{-3/4}$. The value $b_0=3/16$ is [known](https://arxiv.org/pdf/2107.14504#page=14). The new claim is convergence after removing the power in the **finite polynomial** problem. The [source notes](PRIOR.md) discuss [Schehr and Majumdar (2008), (51)–(56)](https://arxiv.org/pdf/0803.4396#page=10) and the earlier exponent theorems.

We prove the positive-sign version, which has half this probability by symmetry. Simultaneous nonnegativity gives the same answer since multiple roots have probability zero. The four regions abutting $+1,-1$ from inside and outside the unit interval will have independent reference noises. The actual tests close to the ends of those regions remain coupled in computing the constant.

## 1. Pairing coefficients

Put $m=\lfloor n/4\rfloor$, $R=2m+2$, $T=\log(R/2)$ and $h=2e^t$ for $0\le t\le T$. For $\epsilon=\pm1$ the four outputs are
$$
 F_\epsilon=h^{-(1+\alpha)/2}\sum_{j=0}^n\sigma_j\xi_j \epsilon^j e^{-j/h},
 \quad
 G_\epsilon=h^{-1/2}n^{-\alpha/2}
      \sum_{j=0}^n \sigma_{n-j}\xi_{n-j}\epsilon^j e^{-j/h}.
$$
The second formula uses even degree and reversal. To cover the remaining points, at the small end $h=2$ replace $e^{-1/h}$ by $x\in[0,e^{-1/2}]$ in the powers, retaining the normalization there. At $h=R$ replace the exponential by $e^{-wj/R}$ with $0\le w\le1$. These compact tests include the endpoint limits at zero and infinity.

Use four independent ordinary white noises on $[2,R]$ in the variable $y$, labeled by low or high and sign. For $0\le i<m$ take the two low noises integrated on $I_i=[2i+2,2i+4]$ and divided by $\sqrt2$, and denote the results by $U_+,U_-$. Put
$$
              \xi_{2i}=(U_++U_-)/\sqrt2,\qquad
              \xi_{2i+1}=(U_+-U_-)/\sqrt2 .
$$
Use the high noises in the same way for $\xi_{n-2i},\xi_{n-2i-1}$, leaving at most four independent middle coefficients. In particular coefficients $a,b$ of the two consecutive variables in a sum with sign $\epsilon$ implement the kernel $(a+b)/2$ on the matching noise and $(a-b)/2$ on the other, when the odd term has sign $\epsilon$ factored out.

Change to white noises in $s=\log(y/2)$ by multiplying deterministic kernels by $\sqrt y$. For the reference tests take on each matching noise
$$
             g_\beta(s-t)=(y/h)^{(1+\beta)/2} e^{-y/h},
$$
where $\beta=\alpha$ for low, zero for high. These kernels meet the conditions in [the endpoint theorem](blocks.md). The full-line normalized covariance is $\operatorname{sech}^{1+\beta}((t-t')/2)$ by the gamma integral.

## 2. Interior approximation

Use $N$ from [§1 of the endpoint theorem](blocks.md), summing across the four noises and adding the Euclidean norm for the remaining coefficients. Both the difference from the reference kernels and its $t$ derivative have $N$ at most
$$
                   C(e^{-c t}+e^{-c(T-t)})                           \tag{2}
$$
for some $c>0$. Here and below estimates on an $s$ block of length one follow from the supremum there.

Indeed on a low cell with $j=2i$ or $2i+1$ one has $y=j+O(1)$ and $\sigma_j/y^{\alpha/2}=1+O(y^{-\delta'})$ with $\delta'=\min(\delta,1)$. For $F_\epsilon$ the error on either low noise after the change of variable is at most
$$
         C(y/h)^{(1+\alpha)/2}(1+y/h)^2 e^{-y/h} y^{-\delta'} .
$$
This follows by the mean value theorem on the exponential, also after one time derivative since $h^{-1}\le(1+y/h)/y$. For $G_\epsilon$ on high cells use $\sigma_{n-j}/n^{\alpha/2}=1+O(y/n+n^{-\delta'})$, giving the same estimate with $\alpha=0$ in the power and $y^{-\delta'}$ replaced by $y^{-\delta'}+y/n$. Summation over unit blocks in $s$ gives (2), taking $c$ smaller than $\delta'$, $1/2$ and $(1+\alpha)/2$.

The opposite half contributes at most $C(1+n/h)^C e^{-n/(3h)}$ in $N$, also after differentiation. Indeed on a high cell for $F$ use $\sigma_{n-j}\ll n^{\alpha/2}$ and on a low cell for $G$ use $\sigma_j\ll y^{\alpha/2}$. After extracting the displayed bound, the remaining factors are bounded by constants times $(y/n)^{1/2}$ and $(y/n)^{(1+\alpha)/2}$ respectively, summable over blocks. The middle coefficients cost the same displayed bound times $O(n^{-1/2})$. This proves (2). Take $\eta<c$ in the comparison.

## 3. Boundary tests

Under the product conditioning $A(M)$ of [§3](blocks.md) all compact end tests have joint continuous-path limits. At the small end, with $h$ bounded, these are the original low power series for $F$, and a reversed series with unit weights for $G$, formed using the limiting prefix noises. Indeed any fixed number of coefficients converges jointly and the tails are uniformly exponentially small in conditional mean on compact end pieces by (3) there, since each normalized cell uses a bounded number of unit blocks. This includes the extra interval down to $x=0$.

At the large end use $v=y/R=e^{s-T}$ and $w=R/h$, extending $w$ down to zero, with $D(w)=\max(1,w)$. The limiting kernels on the two noises matching the sign, in the reversed log coordinate $-\log v$, are
$$
\begin{array}{c|cc}
     &\text{low}&\text{high}\\ \hline
 F & D(w)^{(1+\alpha)/2} v^{(1+\alpha)/2}e^{-wv}
   & D(w)^{(1+\alpha)/2}\sqrt v(2-v)^{\alpha/2}e^{-w(2-v)}\\
 G & D(w)^{1/2}\sqrt v(v/2)^{\alpha/2}e^{-w(2-v)}
   & D(w)^{1/2}\sqrt v(1-v/2)^{\alpha/2}e^{-wv}.
\end{array}
$$
The opposite signs give zero. In fact $n/R\to2$ and the two members of a pair have identical limits since the degree is even. The convergence of kernels is uniform away from $v=0$ on bounded $w$ intervals and holds also for their derivatives on each side of one. The tails as $v\downarrow0$ are bounded by $C_J(v^{1/2}+v^{(1+\alpha)/2})$ on any such interval, by the estimates in §2 applied to the full kernels. The middle terms vanish. This gives convergence by (3)–(4) there and endpoint convergence, first truncating in $-\log v$. The limiting paths use the same end noises for both rows.

For the small ends take a positive direction putting equal noise on the two signs of the first cell, hence increasing just the constant coefficient in the corresponding series. For the large ends take equal positive directions on all four noises in the last unit log interval. The table gives a strictly positive effect on every fixed compact piece. Thus the minima have no atoms at zero by the conditional prefix absolute continuity proved in [§2](blocks.md). These directions also work before the limit, uniformly for large $n$. Indeed equal deterministic shifts of the two signs affect only even powers in either ordering, so no target or reference test decreases anywhere. Their $N$ costs are bounded. The effects converge on the specified compact pieces by the same kernel calculation.

All three conditions of the comparison theorem are verified. The probability of positivity divided by the product of reference probabilities therefore has a strictly positive finite limit. Two reference probabilities have rate $b_\alpha$ and two have rate $b_0$, each with a leading constant. Since $T=\log n-\log4+o(1)$, this proves (1).

The same argument gives equivalents with positive finite constants on $[0,1]$, $[1,\infty)$ and $[0,\infty)$, with respective exponents $b_\alpha,b_0,b_\alpha+b_0$. Use the corresponding subset of the four constraints and condition only the matching reference noises, leaving the others free. The argument on these positive intervals works also for odd degrees as only the positive sign is used in the polynomial argument. A translation can then affect powers of either parity and still increases the tests. The middle group can have four coefficients in this case.

See the [iid extension](../r033-real-root-avoidance-with-iid-coefficients/PROOF.md) for discrete coefficients and nonzero means under a logarithmic moment assumption.

## Prior work and what is new

The exponent in (1) is known. [Dembo and Mukherjee (Ann. Probab. 2015), Theorem 1.3](https://arxiv.org/abs/1208.2382) prove $n^{-2b_\alpha-2b_0+o(1)}$ for regularly varying variances, and the same exponents $b_\alpha$, $b_0$, $b_\alpha+b_0$ on $[0,1]$, $(1,\infty)$ and $[0,\infty)$. [Dembo, Poonen, Shao and Zeitouni (J. Amer. Math. Soc. 2002), Theorem 1.1](https://arxiv.org/abs/math/0006113) identify the stationary $\operatorname{sech}(t/2)$ process for unit weights. [FitzGerald, Tribe and Zaboronski, (17)–(21) and Proposition 5](https://arxiv.org/pdf/2107.14504#page=14) give $b_0=3/16$. Their Corollary 6 at $p=1/2$ gives the leading constant for the stationary $\operatorname{sech}(t/2)$ process and for the gap of the infinite Gaussian power series. For finite polynomials they give only the logarithmic exponent. The pure power law with a constant was predicted heuristically by [Schehr and Majumdar (2008), (56)](https://arxiv.org/abs/0803.4396) and [Poplavskyi and Schehr (2018), (3)](https://arxiv.org/abs/1806.11275). The pairing of the four end regions and the reduction to stationary processes follow the logarithmic-level arguments of these papers. What this writeup adds is the convergence of $n^{2b_\alpha+2b_0}\Pr(P_n\text{ has no real root})$ to a finite positive constant for finite polynomials. It also adds the endpoint theorem of [blocks.md](blocks.md), which gives $Z_T\sim ce^{-bT}$ for positive, exponentially decaying moving-average kernels. For the $\operatorname{sech}(t/2)$ kernel that stationary constant was already known from FitzGerald–Tribe–Zaboronski. A later record, [Matuzas, Zenodo 10.5281/zenodo.25131036](https://doi.org/10.5281/zenodo.25131036) (created 2026-12-12 16:54 UTC, after this draft became public), contains a stationary equivalent for correlation $\operatorname{sech}^{d/2}(t/2)$ with $d$ near 2, Corollary 3.1 with $k=0$. For finite polynomials it states that the prefactor remains open. Further sources are in [PRIOR.md](PRIOR.md).

**Reproducibility.** The proof uses no computation, and none is bundled.
