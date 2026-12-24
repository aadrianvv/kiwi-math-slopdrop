# The large-population laggard exponent

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r014.md)

Let $N$ independent standard Brownian walkers start at distinct points of the line. A tagged walker, initially last, must never take the lead. Reflecting if necessary, take the rightmost walker as leader. Denote by $\gamma_N$ the power exponent of the probability of avoiding leadership up to time $t$, meaning this probability is $t^{-\gamma_N+o(1)}$ as $t\to\infty$ at fixed $N$.

[Ben-Avraham, Johnson, Monaco, Krapivsky and Redner (2002), §V, Eq. (11)](https://arxiv.org/pdf/cond-mat/0210501#page=6) predict
$$
 \gamma_N=\frac{\log N}{N}-\frac{\log\log N}{2N}+\cdots.
$$
Our result corrects the leading coefficient. There is an absolute constant $C$ given below with
$$
             \gamma_N\sim C\frac{\log N}{N},\qquad 1<C<\infty.       \tag{1}
$$
This concerns the one-sided avoidance of the leading rank. The event that the original leader retains the lead has a different exponent.

The [lower](supporting/laggard/laggard-lower.md) and [upper](supporting/laggard/laggard-upper.md) estimates using the two nearest rivals give $6/5\le C\le17/10$. A [twelve-rival variational estimate](supporting/laggard/trials.md) sharpens this to $1.422036\le C\le1.449329$. The [historical notes](supporting/laggard/laggard-prior.md) identify the known extremal-count functional and distinguish the prediction from a proved theorem.

## 1. The constant

Let $\{x_i\}$ be a Poisson point process on the real line with intensity $e^{-x}dx$. Give its points independent standard Brownian motions $B_i$, and let $B$ be an independent standard Brownian motion. Set
$$
 Z(s)=\exp\Big(\sup_i\{x_i+B_i(s)-s/2\}\Big),\qquad
 H(L)=\mathbf E\sup_{0\le s\le L}\frac{\exp(B(s)-s/2)}{Z(s)} .
$$
Here $Z$ is the Brown–Resnick process in unit Fréchet normalization. We will prove
$$
                  C=2\lim_{L\to\infty}\frac{H(L)}L
                   =2\inf_{L>0}\frac{H(L)}L.                         \tag{2}
$$
The supremum defining $Z$ has continuous sample paths, since on any bounded interval only finitely many paths can rise above any fixed level in logarithmic coordinates. The expected number above a level $a$ somewhere is $e^{-a}\mathbf E\sup_{s\le L}e^{B(s)-s/2}<\infty$, and a single path gives a finite lower bound on the log scale. In particular $Z$ is finite and positive. The point process at each time in log coordinates retains the original intensity by $\mathbf E e^{B(s)-s/2}=1$, with independent future Brownian increments. Thus $Z$ is stationary and $\Pr(Z(s)\le y)=e^{-1/y}$ for $y>0$. In particular $\mathbf E[1/Z(s)]=1$. The contribution from the initially top path alone gives an integrable upper bound for the ratio supremum at fixed $L$.

## 2. A stationary hitting problem

Let $X_1,\ldots,X_N$ be independent stationary Ornstein–Uhlenbeck processes with unit variance and correlation $e^{-|u|/2}$. Let
$$
 P_N(T)=\Pr\{X_1(s)\ge\max_{i\ge2}X_i(s)\text{ for some }s\in[0,T]\}.
$$
We record the comparison
$$
 1-e^{-\gamma_N T}\le P_N(T)\le1-e^{-\gamma_N T}+2\gamma_N .
 \tag{3}
$$

Here are details. On the connected open cone $D=\{x:x_1<\max_{i\ge2}x_i\}$ the killed Ornstein–Uhlenbeck semigroup is self-adjoint in standard Gaussian measure by reversibility. At any positive time it is compact since its kernel is bounded by the unrestricted Mehler kernel, which is square integrable by the Hermite expansion. It is positivity improving, since a bridge has positive probability of following any interior polygonal path with prescribed interior endpoints. This also follows by the Brownian time change and the ordinary full support of a Brownian bridge. By the compact spectral theorem the top eigenvalue at time $T$ is $e^{-\lambda T}$ with a common nonnegative unit eigenfunction $f$. Indeed the top eigenspace is simple by positivity improvement, and the commuting semigroup acts on it by a continuous multiplicative scalar. Extend $f$ by zero. The Gaussian spectral gap gives
$$
 e^{-\lambda h}\le\langle f,P_h^{\rm free} f\rangle
 \le (\mathbf E f)^2+e^{-h/2}(1-(\mathbf E f)^2).
$$
Here the first inequality uses $f\ge0$, and the second is immediate from the Hermite expansion. Send $h\downarrow0$ to get $(\mathbf E f)^2\ge1-2\lambda$. All eigenvalues at positive times are nonnegative by the semigroup property. Taking the quadratic form on $1_D$ gives (3) with $\lambda$.

The process $e^{-s/2}(x+B(e^s-1))$ in $N$ dimensions is the same Ornstein–Uhlenbeck process started at $x$. The ordering is unchanged by the common factor. Survival from any fixed interior point has exponential rate $\lambda$ in this time variable, since after one unit its killed transition density relative to Gaussian measure belongs to $L^2$ by the Mehler bound and has positive projection on the top eigenspace. Thus $\lambda=\gamma_N$. Reaching the boundary is equivalent here to taking the lead for the exponent. Simultaneous triple ties have probability zero by polarity of a point in two dimensions, and at a single tie the two independent walkers immediately exchange order, by the strong Markov property. In particular $\gamma_N$ does not depend on the interior starting configuration.

## 3. Short windows

Write $b=b_N$ for the positive solution of $N\overline\Phi(b)=1$ when $N>2$, with $\overline\Phi$ the standard normal upper tail. Then $b^2\sim2\log N$. For any fixed $L>0$ we have
$$
                       N P_N(L/b^2)\longrightarrow H(L).              \tag{4}
$$
Indeed, condition on the starting heights $G_i$, which are independent standard normals. After multiplying the processes by $e^{t/2}$ and changing time to $s=b^2(e^t-1)$, the compared heights, after centering and rescaling, are
$$
                  b(G_i-b)+B_i(s)
$$
with independent standard Brownian motions. Write $V_N(s)$ for the maximum of these paths for $i\ge2$. On every fixed bounded interval the process $V_N$ converges in law in the uniform topology to $\log Z(s)+s/2$.

For completeness, the initial point process converges on bounded intervals to intensity $e^{-x}dx$ by the independent rare-event limit and the density formula
$$
 \frac N b\varphi(b+x/b)
   =\frac{N\varphi(b)}b\exp(-x-x^2/(2b^2)),
 \qquad \frac{N\varphi(b)}b\to1.
$$
Here $\varphi$ is the standard normal density. On a bounded interval of starting heights one can condition on the count, then attach independent Brownian paths, yielding convergence for any finite maximum with a fixed lower floor. The expected number of paths starting below $-A$ that reach a fixed floor $-R$ by time $L+1$ is at most
$$
 C\int_A^\infty e^x \Pr(\sup_{s\le L+1}B(s)\ge x-R)\,dx,
$$
which tends to zero as $A\to\infty$. Initial heights above $A$ cost $O(e^{-A})$. The initially highest path stays above $-R$ with probability tending to one as $R\to\infty$ uniformly for large $N$ by tightness of the initial maximum and Brownian continuity. This proves the process limit.

Let $B$ be the tagged Brownian path. With $L_N=b^2(e^{L/b^2}-1)\to L$ and $Y_N=\sup_{s\le L_N}(B(s)-V_N(s))$, independence of the tagged initial height gives
$$
                   N P_N(L/b^2)=\mathbf E N\overline\Phi(b-Y_N/b).
$$
The function $N\overline\Phi(b-y/b)$ tends to $e^y$ locally uniformly, and is bounded by $C e^{2y_+}$ for large $N$, by the Gaussian hazard bound $\varphi(x)/\overline\Phi(x)\le b+1/b$ for $x\le b$. To verify uniform integrability, let $M_N=\max_{i\ge2} b(G_i-b)$. Then $Y_N\le-M_N+\sup_{s\le L+1}(B(s)-B_*(s))$ with $B_*$ the path of the initial maximum. All exponential moments of $(-M_N)_+$ are uniformly bounded. For $0\le y\le b^2$, integrating the lower bound $\varphi(x)/\overline\Phi(x)\ge x$ for $0\le x\le b$ gives
$$
 \Pr(M_N<-y)\le\exp(-e^{y/2}/2).
$$
For $y>b^2$ this probability is at most
$$
 2^{-(N-1)}\exp(-(N-1)(y-b^2)^2/(2b^2)),
$$
by $\overline\Phi(z)\le e^{-z^2/2}/2$ for $z\ge0$. This proves the assertion by integration and hence proves (4).

By stationarity and the union bound $P_N$ is subadditive. Thus (4) makes $H$ subadditive, and since $H$ is nondecreasing and finite the limit in (2) exists.

## 4. Separating windows

For fixed $T>0$ we show
$$
                    \lim_{N\to\infty}\frac{N P_N(T)}{b^2 T}
                    =\inf_{L>0} H(L)/L=:c_* .                     \tag{5}
$$
The upper bound follows by covering with $\lceil T b^2/L\rceil$ windows and using (4).

We use the classical Gaussian hypercontractivity theorem for the unrestricted Ornstein–Uhlenbeck semigroup: $\|P_s^{\rm free} g\|_{1+e^s(q-1)}\le\|g\|_q$ for $q>1$ in the present time convention. It yields the following estimate for two equally long windows with a gap of duration $s$. If each hitting event has probability $v$, their intersection has probability at most
$$
                  v^{2/(1+e^{-s/2})}.                               \tag{6}
$$
Indeed condition the first event on the earlier window's final state, and the second on the later window's initial state. The resulting functions in $[0,1]$ have means $v$, and the joint probability is their bilinear form through $P_s^{\rm free}$ by the Markov property. Take conjugate exponents $q=1+e^{-s/2}$ and $q'=1+e^{s/2}$ and apply Hölder.

Place windows of length $L/b^2$ with gaps $g/b^2$ inside $[0,T]$. Their number $m$ satisfies $m\sim T b^2/(L+g)$. At lag $k\ge1$ their gap is $s_k=(g+(k-1)(L+g))/b^2$. By (4), $v=P_N(L/b^2)\sim H(L)/N$. For $s\in[0,T]$ the extra exponent $2/(1+e^{-s/2})-1=\tanh(s/4)$ is at least $c_T s$ with $c_T>0$. Since $\log(1/v)\sim b^2/2$, (6) bounds the sum of pair probabilities by
$$
                mv\sum_{k\ge1}\exp(-c'_T(g+(k-1)(L+g)))
$$
for all large $N$ with $c'_T>0$ independent of fixed $L,g$. The two-term inclusion-exclusion bound proves the lower limit in (5) on choosing $g=\sqrt L$ and then taking $L\to\infty$.

In particular $P_N(T)\to0$. Formula (3) gives $\gamma_N\le -T^{-1}\log(1-P_N(T))$ and $\gamma_N\ge P_N(T)/(T+2)$. Using (5) and then taking $T\to\infty$ yields $\gamma_N N/b^2\to c_*$.

## 5. The coefficient is strictly larger than one

Write $W(s)=B(s)-s/2$ and $M=\sup_{s\le L} W(s)$. Given this path, use a maximizing time $\sigma$ for $W$ in defining $H(L)$. Since $\mathbf E(1/Z(\sigma)\mid W)=1$, this alone gives $H(L)\ge\mathbf E e^M$. By changing the drift to $+1/2$ at the hitting time of each $x>0$,
$$
 \mathbf E e^M=1+\int_0^\infty e^x\Pr(M>x)\,dx
   =1+\mathbf E\sup_{s\le L}(B(s)+s/2)\ge1+L/2 .
$$
Indeed the likelihood ratio up to the hit is $e^x$.

There is a positive improvement proportional to $L$. For integers $1\le k\le L/4$ let $\tau_k$ be the first hit of $k$ by $W$. For large $L$, $\Pr(\tau_k\le L-2)\ge e^{-k}/2$ by the same drift change and the normal law at $L-2$. After the hit, require that the next two units of the path relative to $k$ remain within $1/4$ of the line $-s$, $0\le s\le2$, and that from time two onwards the path stays below $k$. The latter requirement refers to the path in its original coordinates. The conditional probability of these requirements is at least a fixed $p>0$ by Brownian full support and the negative drift. On this event $M\in[k,k+1)$ and $\tau_k\le\sigma\le\tau_k+1$, so $\sigma+1\le L$ and $W(\sigma+1)\ge M-4$. The events for different $k$ are disjoint.

Using both $\sigma$ and $\sigma+1$ in $H(L)$ on these events improves the conditional bound there by at least $e^M\eta$, where
$$
                 \eta=\mathbf E(e^{-4}/Z(1)-1/Z(0))_+>0 .
$$
Indeed by stationarity this expression is the same at every deterministic pair of times one unit apart, and $W$ is independent of $Z$. Positivity follows by requiring one Poisson path to start above $5$ in log coordinates and fall below $0$ at time one, and all other paths to be below $0$ there. The first set has strictly positive finite intensity and is disjoint from the set above $0$ at time one, of intensity one. Therefore
$$
 H(L)\ge1+L/2+\eta p\lfloor L/4\rfloor/2 .
$$
This proves $2c_*>1$ and completes (1).

## Prior work and what is new

The problem and the coefficient-one prediction are from [ben-Avraham, Johnson, Monaco, Krapivsky and Redner (2002/2003), abstract and §V, Eqs. (7)–(11), p. 6](https://arxiv.org/pdf/cond-mat/0210501#page=6), where the authors "argue" by a moving-wall approximation with a Gaussian ansatz that $\gamma_N\sim N^{-1}\ln N$. The same leading term appears in [Ben-Naim and Krapivsky (2010), Eq. (32), p. 8](https://arxiv.org/pdf/1009.0239#page=8) from the cone approximation, and in [Krapivsky (2020), p. 3](https://arxiv.org/pdf/2009.13661#page=3). These are heuristic predictions, not theorems or posed conjectures. Rigorous large-$N$ results exist for the complementary leader problem (the initial leader stays in the lead), for example [Li and Shao (2001)](https://doi.org/10.1007/PL00008796) and [Molchan (2020)](https://arxiv.org/abs/2003.01550); they do not cover the laggard. The ingredients are classical: the [Brown–Resnick process](https://doi.org/10.1017/S0021900200105261) (1977) and its Poisson-path construction, the spectral theory of the Ornstein–Uhlenbeck semigroup, and Gaussian hypercontractivity (Nelson). The functional $H(L)$ is the expected number of extremal functions of the Brown–Resnick process on $[0,L]$, by [Oesting, Schlather and Zhou, Lemma 4.7, p. 18](https://arxiv.org/pdf/1310.1813#page=18); no closed form or numerical value of its linear growth rate was found in the literature.

What this writeup adds: the identification $\gamma_N\sim C\log N/N$ with $C=2\lim_L H(L)/L$, the proof that $C>1$ (so the predicted coefficient one is wrong), and computer-certified bounds $1.422036\le C\le1.449329$. A campaign search found no earlier proof of any of these (details and queries in the [review report](../../review/reports/r014.md)). More context is in the [historical notes](supporting/laggard/laggard-prior.md).

## Reproducibility

The theorem $\gamma_N\sim C\log N/N$ with $1<C<\infty$ (§§1–5) uses no computation. The numerical interval $1.422036\le C\le1.449329$ depends on the exact rational computation in [check.py](supporting/laggard/check.py) (role: theorem-critical for the interval only), which evaluates the variational bounds of [trials.md](supporting/laggard/trials.md) from the integer coefficient files [test.txt](supporting/laggard/test.txt) and [field.txt](supporting/laggard/field.txt). From the repository root, with Python 3.10 or later and the standard library only:

```
python3 projects/brownian-ranks-and-first-passage/supporting/laggard/check.py
```

Expected output, in about 10–15 seconds: `Outward rounded to millionths: 1422036 1449329`, exit code 0 (the script ends with an assertion that $1.422<$ lower $<$ upper $<1.450$). Do not run it with `python3 -O`, which disables the assertions; the script refuses this.

For avoiding $k=o(n)$ bottom ranks with general tag diffusivity see [the rank extension](p10b-bottom-ranks.md) and [the large-$k$ correction](supporting/laggard/crossover.md).
