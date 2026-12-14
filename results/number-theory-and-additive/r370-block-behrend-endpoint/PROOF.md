# The endpoint in Tenenbaum’s block Behrend criterion

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Put $b=\log 2$ and $\beta_0=1-b$, with natural logarithms throughout. For a set $A$ of integers greater than one write $M(A)$ for its set of positive multiples. The set $A$ is called Behrend if $M(A)$ has natural density one.

**Theorem.** Let $T_j$ increase to infinity, put
$$
x_j=\log T_j,\qquad h_j=\log H_j,\qquad g_j=x_{j+1}-x_j,
$$
and suppose, for all sufficiently large $j$, that $0<h_j\le g_j$ and $x_{j+1}<2x_j$. Assume the following two-sided comparisons with fixed constants:
$$
h_j\asymp h_i,\qquad g_j\asymp g_i
\quad\text{whenever }x_i\le x_j\le 2x_i. \tag{1}
$$
If
$$
\sum_j \frac{h_j}{1+h_j}\left(\frac{1+h_j}{x_j}\right)^{\beta_0}=\infty, \tag{2}
$$
then $A=\bigcup_j (T_j,T_j H_j]\cap\mathbb Z_{>1}$ is Behrend. In fact the subset of $A$ consisting of squarefree integers is Behrend.

**Scope.** [G. Tenenbaum, *On block Behrend sequences*, Math. Proc. Cambridge Philos. Soc. 120 (1996), 355–367, Theorem 1 and discussion on pp. 3–4 of the author’s PDF](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf#page=3), proves sufficiency with $\beta>\beta_0$ and [conjectures the endpoint](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf#page=4). His condition (iv) depends on the strict gap $\beta-\beta_0$ and cannot literally be specialized at zero gap. The theorem here keeps (i)–(iii) and the block nonoverlap condition, takes (v) at $\beta_0$, and drops (iv) entirely. We prove below why the requisite lower bound on $h_j$ is automatic from the uniform comparisons.

For example, if $1<c_1\le T_{j+1}/T_j\le c_2$ and $H_j=1+j^{-b}$, the series in (2) is comparable to the harmonic series. This gives the equality case of the geometric-block example in [Erdős, *Some unconventional problems in number theory* (1979), pp. 77–78](https://www.numdam.org/item/AST_1979__61__73_0.pdf#page=6), with the two-sided ratio interpretation clarified in Tenenbaum’s Corollary 2. [Tenenbaum’s later survey, §5.2](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=16) likewise records the strict-exponent cases. The earlier Erdős–Hall–Tenenbaum result for the constant-width family $T_j=\exp(j^\lambda)$, $H_j=2$ already includes its own endpoint, as noted immediately after the conjecture in the 1996 paper. Open or half-open block ends make no difference here since the proof uses shorter interior intervals. We do **not** give a general characterization for arbitrary sequences as in [Erdős Problem 691](https://www.erdosproblems.com/691).

The [packing companion](PACKING.md) gives an exact two-sided criterion for regular short blocks and refines the geometric equality case. A [separate companion](LACUNARY.md) gives an exact criterion in the logarithmically lacunary regime.

## 1. Logarithmic scales

We can ignore a finite initial segment. First, $h_j\ge x_j^{-C}$ eventually for some fixed $C$. Starting at index $i$, let $k$ be the last index with $x_k\le 2x_i$. Then $x_{k+1}>2x_i$, but $x_{k+1}<2x_k$, so $h_{k+1}\asymp h_k\asymp h_i$ by two uses of (1). Iterate. In reaching any $x_j$ we make only $O(\log x_j)$ such comparisons, counting a final comparison within a factor two. This proves the assertion.

Take $X=2^m$ and $J=\{j:X\le x_j<2X\}$. This set is nonempty for large $m$. Let
$$
h=\tfrac13\min_{j\in J}h_j,\quad g=\min_{j\in J}g_j,\quad
B=\bigcup_{j\in J}(x_j+h,x_j+2h],\quad
U=\frac X{\max(1,h)}.
$$
Thus $3h\le g$, the starts of the intervals of $B$ are separated by at least $g$, and $h\ge X^{-C'}$ for a fixed $C'$. By (1),
$$
|J|\asymp X/g,\qquad |B|=h|J|\asymp Xh/g, \tag{3}
$$
where $|B|$ is length. For the lower bound on $|J|$, the gaps with indices in $J$ together with the preceding gap span at least $X$; that preceding gap is comparable to $g$ by applying (1) at consecutive indices. For the upper bound use separation and $g<2X$.

The portion of the series (2) on this scale is comparable to $(h/g)U^b$. Hence
$$
\sum_m w_m=\infty,\qquad w_m=\min\{1,(h/g)U^b\}. \tag{4}
$$
Fix one residue class of $m$ modulo $4$ along which the sum diverges. All subsequent scales are in this class.

## 2. Independent prime coordinates

Give each prime $p$ an independent Poisson variable of mean
$$
\lambda_p=-\log(1-1/p),
$$
and mark $p$ if the variable is positive. These marks are independent with probabilities $1/p$, exactly the law of divisibility by any finite list of primes under natural density, by the Chinese remainder theorem.

We give details of the estimates used for a single scale. For a shell $t<\log p\le et$ with $t\ge(\log X)^4$, its total intensity is
$$
\sum_{t<\log p\le et}\lambda_p=1+O(1/t).
$$
A subinterval of length at most $h$ in this shell has intensity $O(h/t)$; when $h\ge t$ the assertion follows from the total bound. Also every interval of length $l\ge h$ inside $[X/2,3X]$ has intensity $\gg l/X$. All constants are uniform for our large scales. Indeed, by the classical prime number theorem with error $O(z\exp(-c\sqrt{\log z}))$, partial summation gives
$$
\sum_{u<\log p\le v}\lambda_p
=\log(v/u)+O(\exp(-c'\sqrt{u}))\qquad(u\le v\le 6u)
$$
using $\lambda_p=1/p+O(1/p^2)$ and reducing $c'$ if necessary. At $t\ge(\log X)^4$ the error is $o(h/t)$ since $h\ge X^{-C'}$. The same bounds hold for altered end conventions.

Our objective is to exhibit, with probability bounded below independently of the scale, a collection $\mathcal D$ of nonnegative logarithms of squarefree products of marked primes with
$$
(\log X)^4\le\log p<X/2,\qquad
\max\mathcal D\le X/4,\qquad
\left|\bigcup_{s\in\mathcal D}(B-s)\right|\gg Xw_m. \tag{5}
$$
We allow the empty product. All logarithms in $\mathcal D$ will come from a single finite prime range. When $U$ is below a sufficiently large fixed $U_0$, we may simply take $\mathcal D=\{0\}$, since $h\ge X/U_0$ for large $X$.

## 3. Obtaining the critical number of prime factors

Suppose now that $U\ge U_0$. Fix a small constant $\eta>0$. Put
$$
y=\max\{h,(\log X)^4\},\quad
r=\lfloor\log(\eta X/y)\rfloor,\quad t_l=ye^l\quad(0\le l<r).
$$
Use the disjoint shells $t_l<\log p\le e t_l$, all below $\eta X$ in log coordinates. Let $Z_l$ be the total Poisson count in shell $l$, and $k=\sum_l Z_l$. Fix $1<a<1/b$. With constants $\eta$ sufficiently small, $D$ sufficiently large and $U_0$ sufficiently large, the simultaneous conditions
$$
k\ge\log U,\qquad
\sum_{l=0}^i Z_l\le a(i+1)+D\quad(0\le i<r),\qquad
\sum_{l=0}^{r-1} e t_l Z_l\le X/4 \tag{6}
$$
have probability bounded below by an absolute positive constant for all sufficiently large $X$.

Here are the details. The mean of $k$ is $r+O(1/y)$. When $y=h$ we have $r=\log U+O_\eta(1)$. Otherwise $r=\log X-4\log\log X+O_\eta(1)$ and $\log U$ lies between $\log X-4\log\log X$ and $\log X$. Thus by the Poisson central limit theorem the first event has probability at least $1/3$ for large $U_0$ and $X$. This uses the fact that a loss $O(\log\log X)$ is smaller than the standard deviation in the second case. For the prefix bounds, their Poisson means are $i+1+O(1/y)$. For fixed small $s>0$ with $e^s-1<as$, the sum of the failure probabilities is
$$
\ll e^{-sD}\sum_{i\ge0}\exp(-(as-e^s+1)(i+1)).
$$
The expectation of the final sum in (6) is $O(\eta X)$ by the geometric series. Hence for small fixed $\eta$ and large $D$ the two failure probabilities total less than $1/6$, as claimed.

Condition only on counts satisfying (6). Label the $k$ points in order of increasing shell, using the independent sampling order *within* each shell, not their order by size. Given the counts, the prime labels within a shell are independent samples with replacement from weights proportional to $\lambda_p$ there, and shells are independent. This is the elementary conditional law of independent Poisson variables. Write $v_i$ for the log prime of point $i$ and $s_i$ for its shell's lower endpoint, $1\le i\le k$. The prefix condition implies
$$
\sum_{i=1}^k 2^{i-1}/s_i
\le \frac1y\sum_{l\ge0} 2^{a(l+1)+D} e^{-l}
\ll 1/y \tag{7}
$$
because $ab<1$. The last condition in (6) bounds $\sum_i v_i$ by $X/4$ regardless of the labels.

## 4. A conditional collision bound

For $S\subseteq\{1,\ldots,k\}$ let $v_S=\sum_{i\in S}v_i$, and put $K=2^k$. For distinct $S,T$ choose $i=\max(S\mathbin{\triangle}T)$. With all labels other than $i$ fixed, $v_S-v_T$ is a fixed offset plus $\pm v_i$. Uniformly for every offset,
$$
\mathbb E\big[|(B-v_S)\cap(B-v_T)|\mid (Z_l)_l\big]
\ll |B| h(1/g+1/s_i). \tag{8}
$$
Indeed, translate the intersection so one set is $B$ and integrate over $z\in B$. For the shifted point to belong to $B$, the label $v_i$ must lie in a translate or reflection of $B$, restricted to its shell. At most $O(1+s_i/g)$ of the intervals of length $h$ meet this shell, since their starts are $g$-separated and $h\le g$. Each has conditional probability $O(h/s_i)$ by Section 2 and the lower bound on total shell intensity. This proves (8) even with arbitrary multiplicities in the shell counts and even if some sampled primes are repeated.

Put $F(z)=\sum_S 1_{B-v_S}(z)$. For each $S$ there are $2^{i-1}$ choices of $T$ with this largest differing index. Including the diagonal, (7) and $y\ge h$ give
$$
\mathbb E\left[\int F^2\ \middle|\ (Z_l)_l\right]
\ll K|B|\left(1+Kh/g+h/y\right)
\ll K|B|(1+Kh/g).
$$
With conditional probability at least $1/2$ the actual integral is at most twice this upper bound. Since $\int F=K|B|$, Cauchy–Schwarz then gives
$$
|\{F>0\}|
\gg \frac{K|B|}{1+Kh/g}
\gg X\min(1,Kh/g)\ge X w_m
$$
up to a fixed multiplicative constant, using $K\ge U^b$ and (3).

Finally, the **unconditional** probability that any prime in the shells was counted more than once is
$$
\le \tfrac12\sum_{p>\exp y}\lambda_p^2=o(1).
$$
We may subtract this error from the joint success probability for (6) and the collision estimate, rather than asserting independence after a distinctness conditioning. On the remaining outcomes every $v_S$ is the logarithm of a valid squarefree product. This proves (5) with uniform positive probability.

## 5. From a single scale to density one

Define $G_m$ to be the event that the union in (5), using **all** squarefree products of marked primes in the low range $[(\log X)^4,X/2)$ of log primes with log product at most $X/4$, has length at least $cXw_m$, for a fixed sufficiently small $c>0$. We have shown $\Pr(G_m)\ge c_0>0$ uniformly. Let $\mathcal F_m$ reveal the Poisson coordinates with $\log p<X/2$. This event is $\mathcal F_m$-measurable.

Let $E_m$ mean that some product in this union, times a single marked prime with log in $[X/2,3X]$, has logarithm in $B$. Each component of the union of translates lies in $[X/2,3X]$ and has length at least $h$. By Section 2 the sum of the intensities of the primes with logarithms in this union is at least $c_1 w_m$ on $G_m$. The high prime coordinates are independent of $\mathcal F_m$, and the low product and the high prime have no prime in common. Therefore
$$
p_m:=\Pr(E_m\mid\mathcal F_m)\ \ge\ c_2 w_m\,1_{G_m}. \tag{9}
$$
Here we used $1-e^{-c_1w}\ge (1-e^{-c_1})w$ for $0\le w\le1$.

No independence of the $G_m$ is needed. With positive probability $\sum_m w_m1_{G_m}=\infty$: otherwise the partial weighted sums divided by $\sum_{m\le M} w_m$ would tend to zero almost surely by (4), contradicting bounded convergence since their expectations are at least $c_0$.

For the chosen residue class of scales, $E_m$ is measurable at the next reveal, $\mathcal F_{m+4}$, because $3X<16X/2$. The conditional Borel–Cantelli argument gives infinitely many $E_m$ almost surely on $\sum_m p_m=\infty$. To see this directly, from any fixed starting scale the successive products of $e^{p_m}1_{E_m^c}$ have expectations at most one by conditioning, since $e^{p_m}(1-p_m)\le1$. Fatou's lemma rules out an infinite sum of $p_m$ with no successes after that start; take the countable union over starts.

Consequently $E_m$ occurs infinitely often with positive probability. This is a tail event for the independent prime marks, since every prime used satisfies $\log p\ge(\log X)^4\to\infty$. By Kolmogorov’s zero-one law the probability is one. Finite unions of the $E_m$ thus have probabilities approaching one. By the Chinese remainder theorem these are the natural densities of the corresponding finite divisibility conditions, all implying divisibility by a squarefree member of $A$. This proves the theorem.
