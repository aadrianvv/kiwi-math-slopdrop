# Sharp concentration at every minimizing seed law for growing random balls

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

David Aldous, [*Covering a compact space by fixed-radius or growing random balls*](https://alea.impa.br/articles/v19/19-29.pdf#page=11), ALEA **19** (2022), 755–767, asks in §7.1 whether every minimizing seed distribution gives weak concentration as the diameter of a connected compact metric space grows. His Proposition 3.1 gives a bound in terms of the worst mean time to hit a point. This need not be small compared with the mean cover time even at the optimum. We prove a sharp logarithmic bound without that condition.

## Statement

On a nonempty compact metric space $(S,d)$ use a Poisson process of seeds $(u,z)$ with intensity $du\,\mu(dz)$ on $[0,\infty)\times S$. Each seed born at $u$ covers the closed ball of radius $t-u$ about $z$ at time $t\ge u$. Let $C$ be the first time of full coverage and put $\Delta=\operatorname{diam}S$ and $T=\chi(S)=\min_\mu\mathbb E_\mu C$.

**Theorem.** For every minimizing probability law $\mu$,
$$
\frac{\operatorname{Var}_\mu C}{T^2}\le\frac{A}{\log^2(2+T)}
$$
for an absolute constant $A$. In particular, if $S$ is connected, the right side may be replaced by $A'/\log^2(2+\Delta)$. Both orders are best possible, even for finite metric trees with their edges filled in and the path metric.

Only seeds up to the first arrival plus $\Delta$ need be considered. For a finite nonempty list of seeds the cover time is
$$
\sup_{x\in S}\min_{(u,z)}(u+d(x,z)).
$$
Thus the expected cover time is weakly continuous in the seed law: condition on arrival times, use continuity in the finite list of locations, and dominate by the first arrival plus $\Delta$. Compactness of the space of laws gives a minimizer. Also $T\ge1$. On a connected space the distance from a diameter endpoint takes every value in $[0,\Delta]$, and a radius-$r$ ball projects into an interval of length at most $2r$. On $\{C\le2T\}$ for a minimizing law, $\Delta\le4T N_{2T}$, with $N_t$ the number of arrivals by $t$. Taking expectations and using Markov gives $\Delta\le16T^2$ (compare Aldous, Proposition 4.2). This proves the claimed transfer to $\Delta$.

## 1. Adding a few seeds cannot substantially improve the mean

Fix an optimizer $\mu$, write $F(t)=\mathbb P_\mu(C\le t)$, and for a list $A$ of $k\ge1$ deterministic locations let $C_A,F_A$ denote the analogous cover time and distribution function when those seeds are added at time zero. We have
$$
\int_0^\infty(F_A(s)-F(s))\,ds
 =T-\mathbb E C_A\le \delta T+k^2/\delta\qquad (0<\delta<1).
\tag{1}
$$
In fact, use a competing seed law $(1-\delta)\mu+\delta\,\mathrm{Unif}(A)$, with multiplicities. Stretch all ordinary arrival times by $1/(1-\delta)$, and add independent Poisson streams of rate $\delta/k$ at the listed positions. The last of their first arrivals occurs at a time $M$ with $\mathbb E M\le k^2/\delta$ by bounding the maximum by the sum. The competing cover time is at most $C_A/(1-\delta)+M$ pathwise by the displayed cover formula. Its expectation is at least $T$, giving (1).

In particular for all $t\ge0$, $h>0$,
$$
F_A(t)\le F(t+h)+\frac{\delta T+k^2/\delta}{h}.
\tag{2}
$$
Indeed $F_A\ge F$ and on $[t,t+h]$ the integrand in (1) is at least $F_A(t)-F(t+h)$. The function $F$ is Lipschitz: $C$ is the sum of its first arrival, an independent rate-one exponential, and the remaining time measured from that arrival, which is independent of it. Thus the density is bounded by 1. No continuity of $F_A$ is needed.

## 2. A Boolean threshold lemma

Here is the form of the global sharp-threshold bound we need. It is the nonempty, size-at-most version of the argument of Keevash, Lifshitz, Long and Minzer, [*Hypercontractivity for global functions and sharp thresholds*](https://arxiv.org/pdf/1906.05568#page=13), §5.2, Lemma 5.6 and Theorem 5.7. We include a proof with loose constants so the use of low-degree truncation and the range of probabilities are explicit.

Let $X$ be a vector of $n$ independent Bernoulli($p$) variables, $0<p\le1/2$. For an increasing Boolean function $f$ put
$$
I=\sum_i\mathbb E(f(X^{i\to1})-f(X^{i\to0}))^2 .
$$
Here a superscript forces the indicated coordinates. If $\operatorname{Var}f>0$ and for an integer $K\ge1$ we have $pI\le K\operatorname{Var}f$, then some nonempty $J$ with $|J|\le2K$ satisfies
$$
\mathbb E f(X^{J\to1})-\mathbb E f(X)\ge e^{-20K}.
\tag{3}
$$

To prove this, use the orthonormal basis $\chi_S=\prod_{i\in S}(X_i-p)/\sigma$, where $\sigma^2=p(1-p)$. For a polynomial $g=\sum c_S\chi_S$ of degree at most $d$, put $a(C)^2=\sum_{S\supseteq C}c_S^2$. If $a(C)^2\le\eta\sigma^{2|C|}$ for every $C$ including the empty set, then
$$
\mathbb E g^4\le 72^d\eta\,\mathbb E g^2 .
\tag{4}
$$
Indeed, $\chi_{\{i\}}^2=1+\lambda\chi_{\{i\}}$ with $|\lambda|\le1/\sigma$. Thus the coefficient of $\chi_R$ in $g^2$ is the sum over ordered partitions $R=A\sqcup B\sqcup C$ of
$$
\lambda^{|C|}\sum_{D\cap R=\varnothing}
 c_{A\cup C\cup D}c_{B\cup C\cup D}.
$$
By Cauchy–Schwarz the inner sum in absolute value is at most $a(A\cup C)a(B\cup C)$. Square using at most $3^{2d}$ partitions per $R$ and sum over $R$ by Parseval. For fixed $C$, summing $a(A\cup C)^2$ over $A$ disjoint from $C$ gives at most $2^d a(C)^2$. Dropping the disjointness between $A,B$ gives
$$
\mathbb E g^4
 \le 3^{2d}4^d\sum_C\sigma^{-2|C|}a(C)^4
 \le 36^d\eta\sum_C a(C)^2
 \le 72^d\eta\,\mathbb E g^2 .
$$

Write $\partial_J$ for iterating the unnormalized differences $\partial_i f=f^{i\to1}-f^{i\to0}$. In the above basis,
$$
\mathbb E(\partial_J f)^2=\sigma^{-2|J|}\sum_{S\supseteq J}\widehat f(S)^2,\qquad
\sum_S |S|\widehat f(S)^2=\sigma^2 I.
$$
Set $r=2K$, $\eta=e^{-15K}$. Suppose $\mathbb E(\partial_J f)^2\le\eta$ for every $1\le |J|\le r$. With $h_i=\partial_i f$, let $g_i$ be its projection onto degrees at most $r-1$. Then (4) applies to $g_i$: for $C$ not containing $i$ and of size at most $r-1$, its squared coefficient mass above $C$ is at most $\sigma^{2|C|}\mathbb E(\partial_{C\cup\{i\}} f)^2$, and otherwise that mass is zero. Hölder, orthogonality and $h_i\in\{0,1\}$ give
$$
\mathbb E g_i^2=\mathbb E h_i g_i
 \le(\mathbb E h_i^2)^{3/4}
       (72^{r-1}\eta\,\mathbb E g_i^2)^{1/4}.
$$
Hence the nonconstant squared Fourier mass through degree $r$ is at most
$$
\sigma^2\sum_i\mathbb E g_i^2
 \le (72^{r-1}\eta)^{1/3}\sigma^2 I
 <\tfrac12\operatorname{Var}f ,
$$
since $K(72^{2K}e^{-15K})^{1/3}<1/2$. The remaining mass is at most $\sigma^2 I/r\le\operatorname{Var}f/2$, a contradiction.

For the resulting $J$ with $\mathbb E(\partial_J f)^2>\eta$, monotonicity gives
$$
(\partial_J f)^2\le 4^{|J|}(f^{J\to1}-f^{J\to0}).
$$
Indeed, if both extremes agree the entire restriction is constant. The improvement on forcing ones is at least $(1-p)^{|J|}$ times the expected difference of the extremes, by considering the event that the original bits in $J$ are all zero. This proves (3) since $8^{-2K}e^{-15K}\ge e^{-20K}$.

## 3. Transfer to Poisson coverage

Fix $t>0$. Define
$$
D(t)=\operatorname{Cov}(\mathbf 1_{\{C\le t\}},N_t).
$$
This is the derivative at $\theta=1$ of the probability of cover by $t$ under arrival rate $\theta$, by differentiating the likelihood $e^{(1-\theta)t}\theta^{N_t}$. Exponential moments justify differentiation. Increasing the rate can only help, and stretching the faster process's times by $\theta\ge1$ yields rate one and multiplies the cover time by at most $\theta$. Hence at differentiability points of $F$,
$$
0\le D(t)\le tF'(t).
\tag{5}
$$

For each integer $K\ge1$, each $h>0$ and $0<\delta<1$, at almost every $t>0$ at least one of the following holds:
$$
\begin{aligned}
tF'(t)&\ge K F(t)(1-F(t)),\\
F(t+h)-F(t)&\ge e^{-20K}-(\delta T+4K^2/\delta)/h .
\end{aligned}
\tag{6}
$$
To justify the transfer including the possible dependence of the improving list on the approximation, suppose the first alternative fails at a differentiability point. Then $0<F(t)<1$ and $D(t)<KF(t)(1-F(t))$.

Approximate the Poisson rain through $t$ by finitely many deterministic candidate marks in $[0,t]\times S$, retained independently with common probability $p=t/n$, where $n$ is the number of candidates. Along a sequence tending to infinity, couple these processes so, with probability tending to one, the counts match and corresponding times and locations differ by at most $\alpha_n\downarrow0$. Here are details. For each successive mesh use a finite Borel partition of the product into cells of that diameter or smaller in the maximum metric. Allocate the $n$ candidates at cell representatives in counts differing from $n$ times the cell probabilities under $du\,\mu(dz)/t$ by at most one, by rounding down and distributing the deficit. Independent Poisson counts of mean $t/n$ per candidate then have total cell-mean discrepancy from the true rain at most $t$ times the number of cells divided by $n$. Couple cell totals by adding the unmatched intensities, and assign the true marks within each cell by their conditional law. The candidate Poisson counts can be coupled to Bernoulli($t/n$) bits at total error $O(t^2/n)$, by the one-variable mass functions and a union bound. Choosing $n$ sufficiently large at each mesh proves the assertion.

Let $f_n$ be the event of coverage at $t$ by the retained candidates, as a Boolean function, and $M_n$ their count. In this coupling $f_n$ converges in probability to $\mathbf1_{\{C\le t\}}$: on a successful match $C\le t-2\alpha_n$ implies $f_n=1$, and $f_n=1$ implies $C\le t+2\alpha_n$. Use continuity of $F$. The bounded second moments of $M_n$ and convergence of the counts give
$$
p(1-p) I_n=\operatorname{Cov}(f_n,M_n)\ \longrightarrow\ D(t);
$$
the equality follows by conditioning one bit at a time and using monotonicity. Thus for all large $n$, $p I_n<K\operatorname{Var} f_n$, and (3) supplies a list of at most $2K$ candidate marks whose forcing improves the probability by at least $e^{-20K}$.

Let $A_n$ be their deterministic list of locations. Forcing those bits to one is just adding the corresponding marks to the unconditioned sample. On a successful match, coverage by the forced sample implies coverage of the original space by time $t+2\alpha_n$ using the coupled true rain and the extra seeds at $A_n$ at time zero: only the ordinary marks need approximation. Therefore
$$
\mathbb E f_n+e^{-20K}
 \le F_{A_n}(t+2\alpha_n)+o(1)
 \le F(t+2\alpha_n+h)+(\delta T+4K^2/\delta)/h+o(1)
$$
by (2), uniformly in the chosen lists. Passing to the limit proves (6).

## 4. Integrating the threshold

For large $T$ choose
$$
K=\lfloor(\log T)/320\rfloor,\quad
\delta=T^{-1/2},\quad h=T^{3/4}.
$$
Then $e^{-20K}\ge T^{-1/16}$ and the error in the second alternative of (6) is $o(T^{-1/16})$. Hence the first alternative holds almost everywhere off the set
$$
E=\{t>0:F(t+h)-F(t)\ge T^{-1/16}/2\}.
$$
Its length $\ell$ is at most $2T^{13/16}$ because $\int_0^\infty (F(t+h)-F(t))\,dt\le h$.

Choose $m$ with $F(m)=1/2$, so $m\le2T$. Below $m$, off $E$, we have $F'\ge K F/(2m)$ almost everywhere; above $m$, $-(1-F)'\ge K(1-F)/(2t)$. On $E$ we retain monotonicity. Absolute continuity now gives
$$
F(t)\le\tfrac12\exp\left(-\frac{K(m-t-\ell)_+}{2m}\right)\quad(0\le t\le m),
\qquad
1-F(t)\le\tfrac12\left(\frac{m+\ell}{t}\right)^{K/2}
 \quad(t\ge m+\ell).
$$
For the second bound the greatest loss of the integral of $1/t$ over the exceptional set is obtained by deleting the earliest $\ell$ units after $m$. The inequalities can equivalently be integrated using exponential integrating factors, avoiding division by zero.

Integrate each deviation tail with weight $2u$ at distance $u$ from $m$. Up to distance $\ell$ the cost is $O(\ell^2)$. Beyond it the left tail costs at most $(2m/K)^2+2m\ell/K$, and the right at most
$$
\frac{(m+\ell)^2}{(K/2-1)(K/2-2)}
 +\frac{\ell(m+\ell)}{K/2-1}
$$
for $K>4$. Therefore $\operatorname{Var} C\le\mathbb E(C-m)^2=O(T^2/\log^2 T)$. For bounded $T$ use $\mathbb P(C>2jT)\le2^{-j}$ for integers $j\ge1$ by restarting independently on disjoint intervals of length $2T$ and ignoring earlier seeds. This gives the theorem's uniform bound.

## 5. Sharpness on connected trees

Take $N$ centers each attached to a common hub by a length-$r$ edge, with $r=2N\log N$. At each center attach $N^3$ private leaves by additional edges each of length $r$. Include the full edges with the path metric, so $\Delta=4r$. The uniform law on the centers gives
$$
T\le r+N\sum_{j=1}^N1/j\le r+N(\log N+1),
$$
because radius $r$ suffices once all the centers have received a seed.

Set $t=r+N(\log N+2)<2r$ for large $N$. For an arbitrary seed law, partition the space except the hub into $N$ groups according to the components after deleting the hub. No seed outside a group, including at the hub, can reach a leaf of that group by $t$. If a group has no seed by $t-r$, each later seed can reach at most one leaf of that group by $t$, since distinct leaves are distance $2r$ apart. Thus full coverage requires either at least $N^3$ seeds in total by $t$ or an early seed in every group. If the group probabilities are $p_i$, the early counts are independent and $\sum_i p_i\le1$. Therefore by concavity of $\log(1-e^{-x})$ (or trivially for a zero probability),
$$
\mathbb P(C\le t)
 \le t/N^3+\prod_{i=1}^{N}(1-e^{-p_i(t-r)})
 \le t/N^3+(1-e^{-2}/N)^N
 \le o(1)+\exp(-e^{-2}).
$$
Consequently $T\asymp N\log N$, and for every optimizer $t-T\ge N$ and $\operatorname{Var} C\ge N^2\mathbb P(C>t)\gtrsim N^2$. This matches both logarithmic bounds. Moreover, even hitting a specified leaf by time $r$ requires a seed on its open arm (including the leaf, not the center). Some such arm has probability at most $N^{-4}$, hence its leaf has mean hitting time at least $r(1-r/N^4)$. In particular the single-point criterion of Proposition 3.1 is not needed for this concentration.
