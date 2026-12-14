# Long blocks of pairwise-coprime consecutive divisors

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Fix an integer $r\ge2$. For $1=d_1<\cdots<d_{\tau(n)}=n$, write
$$
f_r(n)=\#\{1\le j\le \tau(n)-r+1:\ (d_i,d_\ell)=1
\ \text{whenever } j\le i<\ell<j+r\},\qquad
M_r(x)=\max_{n\le x} f_r(n).
$$

**Theorem.** For each fixed $r\ge3$,
$$
\boxed{\displaystyle
\log M_r(x)\asymp_r \frac{\log x}{\log\log x}.
}
$$
Even squarefree integers suffice for the lower bound. For $r=2$ we also obtain
$$
\liminf_{x\to\infty}\frac{\log M_2(x)\log\log x}{\log x}>0.0729.
$$
No exact leading constant is asserted.

[Erdős and Tenenbaum, *Sur les fonctions arithmétiques liées aux diviseurs consécutifs*, J. Number Theory 31 (1989), pp. 289–290, Theorem 6, (1.15)](https://tenenb.perso.math.cnrs.fr/PPP/div-consec.pdf#page=6) give for $r\ge3$ the lower bound
$\exp((1/2+o(1))(\log\log x)^2/\log\log\log x)$, noting the difficulty of obtaining large values beyond pairs. The theorem here determines the order of **the logarithm**. It is not a solution of the separate fixed-$\omega$ extremal problem for pairs.

**Method and prior work.** This proof builds on [S. Korsky, *Many Coprime Consecutive Divisors*, 30 July 2026, Theorem 1.1 and §2](https://drive.google.com/file/d/1clw994cV_6cjhnAQAreycHaGdpEafKlu/view), which treats $r=2$ with lower constant $0.03648\ldots$. See also [M. M. Ross's work on coprime adjacent divisors](https://doi.org/10.5281/zenodo.21790847). We use Korsky's polynomial-sized prime pool, fine bins and integer-spacing estimate. For $r\ge3$, simply canceling the common part of several close products need not leave pairwise disjoint supports. Instead we telescope the collision probabilities in the subset size to eliminate all repeated labels. To control an intervening divisor, we divide into two regimes according to its overlap with the union of the endpoint blocks. For large outside support a single extra product estimate is used **conditionally on the whole cluster**. This also improves the pair constant.

## 1. Parameters

Use natural logs. Define
$$
h(u)=-u\log u-(1-u)\log(1-u),\qquad
G_r(u)=-ru\log u-(1-ru)\log(1-ru).
$$
Take $0<\beta<1/r$, $A>r$, $\lambda>0$ satisfying
$$
(1-1/A)\lambda>h(\beta),\qquad
(1-r/A)\lambda>r\beta h(1/r),\qquad
(r-1)\lambda<G_r(\beta).
\tag{1}
$$
We prove the lower bound
$$
\liminf_{x\to\infty}\frac{\log M_r(x)\log\log x}{\log x}
\ \ge\ \frac{G_r(\beta)-(r-1)\lambda}{A}.
\tag{2}
$$
Such parameters exist for every fixed $r$: as $\beta\downarrow0$, $h(\beta)\sim\beta\log(1/\beta)$, $G_r(\beta)\sim r\beta\log(1/\beta)$, and $r\beta h(1/r)=O_r(\beta)$. Choose $\beta$ small, then $\lambda$ strictly between $\max(h(\beta),r\beta h(1/r))$ and $G_r(\beta)/(r-1)$, then $A$ large.

## 2. Simultaneous collisions with distinct labels

Let $k\to\infty$, $Y=k^A$, and let $\mathcal P$ be the pool of primes in $(Y,2Y]$, of size $P=k^{A+o(1)}$ by the prime number theorem. Assign to each of $k$ positions a prime independently and uniformly from $\mathcal P$, **with** replacement for now. Let $X_S=\sum_{i\in S}\log p_i$. Use the same partition of the real line into half-open intervals of length $\Delta=e^{-\lambda k}$ throughout.

Write $b_j$ for the probability that $r$ independent sums, each of $j$ independent log-primes, lie in the same bin. Thus $b_j=\sum_I p_j(I)^r$ for their common one-sum bin probabilities $p_j(I)$. For $1\le j\le k$ at most $2+k\log 2/\Delta$ bins are needed, giving
$$
1\ge b_j\ge \exp(-(r-1)\lambda k-O_r(\log k)).
\tag{3}
$$
For some integer $s=\beta k+O(k/\sqrt{\log k})$,
$$
b_{s-2}\le k^{o(1)} b_s .
\tag{4}
$$
Indeed telescope $\log b_{s-2}-\log b_s$ over consecutive **even** $s$ between $\beta k-k/\sqrt{\log k}$ and $\beta k+k/\sqrt{\log k}$. By (3) the sum is at most $O_r(k)$ with the parameters fixed, hence some difference is $O(\sqrt{\log k})$ or smaller. In particular $rs<k$ for large $k$.

Fix pairwise disjoint sets of positions $S_1,\ldots,S_r$ of size $s$ each. Let $\mathcal B$ be the event that all $X_{S_i}$ are in the same bin, and $\mathcal D$ the event that all $k$ assigned primes are distinct. Then
$$
\Pr(\mathcal B\cap\mathcal D)=(1-o(1)) b_s.
\tag{5}
$$
For any two fixed positions the chance of equal primes is $1/P$. Conditionally on equality, expose their common prime and enough additional positions in the $S_i$ to leave exactly $s-2$ unexposed independent positions in each. This is possible even if both specified positions are in the same set or some are outside all sets. The resulting sums are independent copies of the $(s-2)$-term law with arbitrary fixed shifts. For each shift the bin-probability vector has $\ell^r$ norm at most $2 b_{s-2}^{1/r}$, since each shifted bin is covered by two consecutive original bins and each original bin occurs at most twice in this comparison. By Hölder the conditional probability of a common bin is at most $2^r b_{s-2}$. The union bound, (4) and $A>2$ now give
$\Pr(\mathcal B\setminus\mathcal D)\ll_r k^2 b_{s-2}/P=o(b_s)$.

## 3. A product estimate

Take $K=100(r+1)!$ and
$$
t=\left\lfloor\frac{\lambda k-\log K}{\log(2Y)}\right\rfloor
=\left(\frac\lambda A+o(1)\right)\frac{k}{\log k}.
$$
Then $t=o(k)$ and $(2Y)^t\Delta\le1/K$. For $t$ positions their log-product lies in any fixed interval of length at most $K\Delta/2$ with probability at most
$$
Q_t=\frac{t!}{P^t}
=\exp\left(-(1-1/A)\lambda k+o(k)\right).
\tag{6}
$$
Indeed two distinct integers up to $(2Y)^t$ have log distance at least $(2Y)^{-t}$. For the one possible product there are at most $t!$ prime lists by unique factorization. This holds without imposing $\mathcal D$, and independently on disjoint position groups when their allowed intervals are fixed.

## 4. Removing obstructions

Fix the same $S_i$ and let $S=\bigcup_i S_i$. Under $\mathcal B\cap\mathcal D$, the products are distinct and pairwise coprime. To prevent them from forming a run there must be a set $U\subseteq[k]$, different from each $S_i$, with $X_U$ strictly between the extreme values among the $X_{S_i}$. In particular it is in the common bin. Comparison of $|U|\log Y\le X_U\le |U|\log(2Y)$ with the analogous inequalities for the $S_i$ gives
$$
|U|=s+O(k/\log k).
\tag{7}
$$

**At least $t$ positions outside $S$.** By (7) and Stirling there are at most $\exp(h(\beta)k+o(k))$ choices of $U$. For each one, condition on all positions except $t$ fixed positions of $U\setminus S$. The event $\mathcal B$ is already decided; if it holds, the remaining log-product must be in a prescribed interval of length $\Delta$. By (6) the joint probability is at most $b_s Q_t$ after averaging. Thus by the first inequality of (1) the whole contribution is $o(b_s)$.

**Fewer than $t$ positions outside $S$.** There are at most
$$
\exp\big(r\beta h(1/r)k+o(k)\big)
\tag{8}
$$
possible sets $U$, since there are $\exp(o(k))$ choices for the outside part and the inside part has size $s+o(k)$ in a set of size $rs$.

For any viable $U$ in this case, some $i$ has $|U\cap S_i|\ge t$ since $|U\cap S|=s+o(k)$. For this $i$, also $|S_i\setminus U|\ge t$. Otherwise, canceling common factors of the products on $S_i$ and $U$ gives a quotient $a/b$ of distinct positive integers with $a\le(2Y)^t$ and $|\log(a/b)|\le\Delta$. But
$$
|\log(a/b)|\ge\log(1+1/a)\ge 1/(2a)>\Delta,
$$
a contradiction. Distinctness of the products here uses $\mathcal D$.

Consider the $r+1$ sums $(X_{S_1},\ldots,X_{S_r},X_U)$. In the split set $S_i$, select a group of $t$ positions from each of $S_i\cap U$ and $S_i\setminus U$. In every other $S_j$ select $t$ positions with the same membership status in $U$, possible since $s>2t$. Each group contributes its scalar log-product times a fixed column. In standard basis notation the columns are
$$
e_i+e_{r+1},\quad e_i,\quad
e_j+\epsilon_j e_{r+1}\quad(j\ne i),\qquad \epsilon_j\in\{0,1\}.
$$
They span $\mathbb R^{r+1}$. Subtract the last sum from each of the first $r$, a map of rank $r$, and take $r$ group columns with independent images. Fix all labels outside these $r$ groups. The $r$ differences must lie in $[-\Delta,\Delta]^r$, so each remaining group's log-product is restricted to an interval of length at most $2r!\Delta$: the matrix has entries in $\{-1,0,1\}$ and nonzero integer determinant, so the inverse has row sums in absolute value at most $r!$ by cofactors. Consequently the joint probability is at most $Q_t^r$ by (6). We have used distinctness only to rule out impossible patterns and can drop it in this last upper bound.

Multiplying by (8), this contributes at most
$$
\exp\!\left(\big[r\beta h(1/r)-r(1-1/A)\lambda\big]k+o(k)\right)=o(b_s)
$$
by the second inequality of (1) and (3). The two regimes together prove that the chance of $\mathcal B\cap\mathcal D$ and no obstruction is at least $(1-o(1))b_s$.

## 5. Counting and the pair constant

The number of unordered families of $r$ disjoint $s$-sets is
$$
\frac{k!}{r!\,(s!)^r(k-rs)!}
=\exp(G_r(\beta)k+o(k)).
$$
On $\mathcal D$ an unobstructed family determines $r$ consecutive pairwise-coprime divisors of $n=\prod_i p_i$, and different families give different blocks by unique factorization. Taking expectations, with the random count set to zero off $\mathcal D$, gives some squarefree $n\le(2k^A)^k$ with
$$
f_r(n)\ge \exp\big((G_r(\beta)-(r-1)\lambda)k+o(k)\big).
$$
Taking the largest $k$ with $(2k^A)^k\le x$ proves (2), since $k\sim\log x/(A\log\log x)$. For the upper order one has $f_r(n)\le\tau(n)$, and $\log\tau(n)\ll\log x/\log\log x$ uniformly for $n\le x$: primes through $\sqrt{\log x}$ cost at most $O(\sqrt{\log x}\log\log x)$ in this logarithm, and larger primes together have multiplicity at most $2\log x/\log\log x$.

For $r=2$ take $\beta=0.237$, $A=3.74$, $\lambda=0.7475$. For example
$$
0.54759<h(\beta)<0.54760,\qquad
1.02034<G_2(\beta)<1.02035,\qquad
0.32855<2\beta h(1/2)<0.32856.
$$
These inequalities follow by the first 40 terms of
$\log u=2\sum_{j\ge0} z^{2j+1}/(2j+1)$, $z=(u-1)/(u+1)$, with absolute tail at most $2|z|^{81}/(81(1-z^2))$. Thus (1) holds and (2) exceeds $0.0729$.
