# Inferring a spectral gap on a giant induced subset from Poisson observations

Research manuscript. The target is the medium-time connectivity question in [Aldous's July 2016 talk, p. 11](https://www.stat.berkeley.edu/~aldous/Talks/newton_2016.pdf#page=11) and [Aldous–Li, §4.1](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=15). They ask for an inference from a large well-connected observed set to a large well-connected set in the true graph, suggesting a restricted spectral gap and giving an indirect multicommodity-flow statement. We use the gap of the **induced** graph on both sides. The observed graph can be disconnected. Neither a bound on interaction rates nor a positive lower bound on degrees is needed.

## 1. Statement and interpretation

On $n\ge2$ fixed vertices let $a_{ij}\ge0$ be arbitrary finite deterministic weights on unordered pairs. Observe independent Poisson counting processes $N_{ij}(t)$ of these rates starting at zero. For any nonnegative weights $w$, write $L_{w[S]}$ for the positive unnormalized Laplacian of the induced graph on $S$, on counting measure. Its energy is
$$
 \sum_{\{i,j\}\subseteq S} w_{ij}(f_i-f_j)^2 .
$$
Both the edges to the outside and their diagonal contributions are discarded. Write $\lambda_2$ for the second-smallest eigenvalue, zero for a disconnected graph. For real $0\le k\le n/32$ define
$$
 \Gamma_k(w)=\max_{S:\ |V\setminus S|\le k}\lambda_2(L_{w[S]}),
 \qquad
 \gamma=\Gamma_{2k}(a),\qquad m=\lfloor 2k\rfloor+1 .
$$
The same maximum definition at $2k$ is understood; all sets involved have at least two vertices. No subset selected using the observations is presumed independent of the counts.

**Theorem.** For every prescribed $k$ in that range and every $0<\alpha<1$, with probability at least $1-\alpha$, **simultaneously for all** $t>0$,
$$
 \boxed{\displaystyle
 \Gamma_{2k}(a)\ \ge\
   \frac{\log 2}{360}\,\Gamma_k\big(N(t)/t\big)
   -\frac{\log(1/\alpha)}{2t\,m}.}
 \tag{1}
$$
In particular, for every $h>0$,
$$
 \mathbb P\left(\exists t>0:\ \Gamma_k(N(t))\ge h,\ \
       \Gamma_{2k}(a)\le \frac{\Gamma_k(N(t))}{720t}\right)
   \le \exp(-h m/1000).
 \tag{2}
$$

Set $k=\delta n$, $0<\delta\le1/32$. If no true induced graph on at least $(1-2\delta)n$ vertices has gap greater than $g/720$, the probability that at **any** $t\ge t_0>0$ an observed induced graph on at least $(1-\delta)n$ vertices has empirical gap at least $g>0$ is at most
$$
 \exp(-g t_0\,\delta n/500).
 \tag{3}
$$
Indeed use (2) with $h=g t_0$ and $m>2\delta n$. Thus at a fixed medium time, positive gap and fixed small discarded fraction, the erroneous inference probability is exponentially small in $n$. At the stopping time of first seeing count-gap at least $h$ on a permitted subset, if finite, the same inference with lower bound $h/(720t)$ has unconditional false-report probability at most the right side of (2). Neither assertion conditions on a stopping event.

The conclusion is **existence** of a large induced set in the true graph, not necessarily the observed set, and need not identify that set from the data. The empirical gap is computed from the rates $N(t)/t$, not from a normalized random-walk Laplacian. In particular (1) does not require the full observed graph to be connected. Constants are not optimized.

## 2. A deterministic certificate, independent of the sample

We construct vectors $G_i$ in a common finite-dimensional Euclidean space, depending only on $a$ and $k$, and a number $Q\ge m$, such that
$$
 \begin{aligned}
 \|G_i-G_j\|^2&\le5&&\text{for all }i,j,\\
 \sum_{i<j} a_{ij}\|G_i-G_j\|^2&\le 10\gamma Q,\\
 \sum_{i\in S}\|G_i-\overline G_S\|^2&\ge Q/36
    &&\text{for every }S\text{ with }|V\setminus S|\le k,
 \end{aligned}
 \tag{4}
$$
where $\overline G_S=|S|^{-1}\sum_{i\in S}G_i$. A single low eigenvector of the true graph might live almost entirely on vertices discarded by $S$. Successive eigenvectors on smaller induced graphs avoid that obstruction but cannot simply be extended by zero: edges to previously discarded vertices may carry arbitrarily large weight. The taper below handles those edges.

Start at $q_{i,0}=0$ for every vertex. At step $r$ take the active set $A_r=\{i:q_{i,r-1}<1\}$. If more than $2k$ vertices are inactive, stop. Otherwise take a real minimizing vector $f_r$ for the gap on the **induced** graph on $A_r$, with zero sum there and normalized by $\max_i |f_{ir}|=1/4$. Extend its entries by zero elsewhere solely to define the arrays. Then
$$
 \sum_{\{i,j\}\subseteq A_r} a_{ij}(f_{ir}-f_{jr})^2
            \le\gamma\sum_i f_{ir}^2,\qquad
 q_{i,r}=q_{i,r-1}+f_{ir}^2.
 \tag{5}
$$
A zero-sum minimizing vector exists also if the induced graph is disconnected. Choose all vectors deterministically before observing any counts.

Let $M=17/16$. Each $q_{i,r}$ stays at most $M$, because increments are at most $1/16$ and cease after reaching one. Each step increases their total by at least $1/16$, so at most $17n$ steps occur. Let $q_i$ denote the final load, and set
$$
 Q=\sum_i q_i,\qquad
 F_i=(f_{ir})_r,\qquad
 G_i=\big((1-q_{i,r-1})_+ f_{ir}\big)_r .
 \tag{6}
$$
At least $m$ vertices finish with $q_i\ge1$, hence $Q\ge m>2k$. We have $\sum_i F_i=0$, $\|F_i\|^2=q_i$ and $\|G_i\|^2\le q_i\le M$. The first part of (4) follows from $4M<5$.

### 2.1. Energy across the moving boundary

Fix $i,j$. Their common active steps form an initial segment $1,\ldots,s$. Put
$$
 D_{ij}=\sum_{r=1}^{s}(f_{ir}-f_{jr})^2 .
$$
For every $0\le u\le s$, by Cauchy–Schwarz on the two prefixes,
$$
 |q_{i,u}-q_{j,u}|
   \le 2\sqrt M\sqrt{D_{ij}} .
 \tag{7}
$$
Up to step $s$, the difference between the tapered coordinates is at most
$$
 |f_{ir}-f_{jr}|+2\sqrt M\sqrt{D_{ij}}\,|f_{jr}|,
$$
using the Lipschitz function $z\mapsto(1-z)_+$. If there are later steps, relabel the pair so that $i$ becomes inactive at $s$ or both do. All subsequent $i$-coordinates vanish, and the remaining taper of $j$ is at most
$$
 (1-q_{j,s})_+\le |q_{i,s}-q_{j,s}|\le 2\sqrt M\sqrt{D_{ij}} .
$$
Thus the preceding coordinate bound holds for **all** steps with the first term restricted to the common active prefix. Taking Euclidean norms and using $\|F_j\|\le\sqrt M$ gives
$$
 \|G_i-G_j\|\le (1+2M)\sqrt{D_{ij}} .
$$
There is no bound assumed on a weight crossing a deleted set. Since $(1+2M)^2<10$, summing against $a_{ij}$ and using exactly the induced energies in (5) gives the second part of (4).

### 2.2. Variance after any permitted trimming

The same taper still retains a definite correlation with the original centered coordinates:
$$
 \langle G_i,F_i\rangle
    =\sum_r(1-q_{i,r-1})_+ (q_{i,r}-q_{i,r-1})
    \ \ge\ \int_0^{q_i}(1-u)_+\,du
    \ \ge\ q_i/(2M).
 \tag{8}
$$
The integral comparison uses left endpoints of a decreasing nonnegative function and $q_i\le M$. Moreover $\|G_i-F_i\|\le q_i\|F_i\|\le\sqrt M q_i$.

Let $S$ omit at most $k$ vertices. Then
$$
 \left\|\sum_{i\in S}F_i\right\|\le\sqrt M k,\qquad
 \left\|\sum_{i\in S}G_i\right\|\le\sqrt M(k+Q)
$$
by centering of $F$ and the last error estimate. Therefore
$$
 \begin{aligned}
 \sum_{i\in S}\langle G_i-\overline G_S,F_i\rangle
 &\ge \frac{Q-Mk}{2M}-\frac{M k(k+Q)}{n-k}\\
 &\ge Q\left(\frac8{17}-\frac14-\frac{3M}{62}\right)
 \ \ge\ Q/6 .
 \end{aligned}
$$
We used $k/Q\le1/2$ and $k/(n-k)\le1/31$. Since $\sum_{i\in S}\|F_i\|^2\le Q$, Cauchy–Schwarz gives the last part of (4).

## 3. One scalar Poisson martingale for every observed subset and time

Put $c_{ij}=\|G_i-G_j\|^2$ and $Z_t=\sum_{i<j}c_{ij}N_{ij}(t)$. At any fixed realization and time, choose an observed maximizing $S$ for $\Gamma_k(N(t))$. Applying its induced Poincaré inequality separately to each coordinate of $G$ gives
$$
 Z_t\ \ge\ \Gamma_k(N(t))\sum_{i\in S}\|G_i-\overline G_S\|^2
      \ \ge\ \Gamma_k(N(t))Q/36 .
 \tag{9}
$$
All terms outside the induced graph are nonnegative. This is simultaneous over subsets without a union bound, since the certificate was fixed using only the deterministic true rates.

By the Poisson mgf and independent increments,
$$
 \mathcal M_t=
 \exp\left(\frac{\log2}{5}Z_t-
   t\sum_{i<j}a_{ij}(2^{c_{ij}/5}-1)\right)
$$
is a nonnegative mean-one martingale. By convexity on $[0,5]$, $2^{c/5}-1\le c/5$. Combining (4) and (9) gives
$$
 \log\mathcal M_t
    \ \ge\ Q\left(\frac{\log2}{180}\Gamma_k(N(t))-2t\gamma\right).
 \tag{10}
$$
The probability that a nonnegative mean-one martingale ever exceeds $1/\alpha$ is at most $\alpha$, by the maximal inequality on finite grids followed by right-continuity. Rearrange (10), use $Q\ge m$ and $\Gamma_k(N(t))=t\Gamma_k(N(t)/t)$ to get (1). On the event in (2), at the witnessing time the right side of (10) is at least
$$
 Q h\,\frac{\log2-1/2}{180}>m h/1000.
$$
The same maximal inequality proves (2), hence also (3).

## 4. Scope

This gives a quantitative inference for a specific version of the deliberately open-ended medium-time question: the two connectivities use the usual induced, unnormalized Laplacian gap, the exceptional fraction grows by at most a factor two, and the guaranteed gap loses only a universal constant apart from the explicit confidence term. No conclusion about the same vertex set, all notions of connectivity, or a sharp constant is made. This does not use the full-graph relative stopping rule, any Bayesian posterior convention, or an assumption that the graph has regular or bounded degrees.

## Reviewed companion from the December campaign

Full read: distinct full-network adaptive gap estimation question (Aldous 2015 slide19), not the induced giant-gap question of R558. Raw count PSD monotonicity reduces random stop to two deterministic-time Chernoff inequalities; count gap overshoot ≤2, expected tail integrable. Star single-edge alternative mixture chi-square gives dimension factor; stopped Poisson likelihood/KL gives log confidence factor. Sharp minimax order λ⁻¹ε⁻² log(n/δ). Search original slide and related Aldous–Li yielded no exact overlap. See [aldous-poisson-network-spectral-gap-stopping](supporting/aldous-poisson-network-spectral-gap-stopping.md).
