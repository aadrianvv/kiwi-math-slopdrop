# The deletion threshold at the other end of the prime-support problem

In [the prime-support notation](p16a-prime-supports.md), how large a deficit $g=n-k$ is needed for $f(n-g,n)$ to diverge? This question was raised in [Woett's October 2025 post, last paragraph](https://www.erdosproblems.com/forum/thread/983#post-936), see also the [archive](https://github.com/erichou1/erdos-open-problems/blob/4b4ec96f1c81492af02f814c65825a5106e0af60/forum_threads/983.html).

For a fixed integer $r\ge2$ let $g_r(n)$ be the minimum number of deletions from $[n]$ leaving at most $r$ integers supported on **each** set of $r$ primes. Put $L=\log n$, $J=\log L$. Then
$$
 \boxed{\displaystyle g_r(n)\sim
 \left(2^{-r}+\sum_{p\ \mathrm{prime}}\frac{p^{-r}}{p-1}\right)
 \frac{n J^{r-2}}{(r-2)!\,L}.}
$$
This equivalent holds also if we require the analogous property for every smaller support size simultaneously. In particular for $g=o(n)$ the necessary and sufficient condition for $f(n-g,n)\to\infty$ is
$$
          \frac{gL}{nJ^A}\longrightarrow\infty
          \qquad\text{for every fixed }A>0 .
$$
Indeed, boundedness of this ratio along a subsequence allows us to choose a fixed $r>A+2$ forcing a witness. In the converse direction we can make further arbitrary deletions after the simultaneous construction. The separate one-prime deletion threshold is $1+\sum_{h\ge2}\pi(n^{1/h})\sim\pi(\sqrt n)$, by keeping one power of each prime and deleting 1. Keeping 1 instead forces deletion of every prime power.

## Necessary deletions

Fix $B\ge2$ and call primes above $B$ large. Set $S=nJ^{r-2}/((r-2)!L)$. For every squarefree product $y\le n$ of $r-1$ large primes consider the block consisting of $y$ and all
$$
 y p^h,\qquad p\le B,\qquad 1\le h\le d_p(y)=\lfloor\log(n/y)/\log p\rfloor .
$$
The blocks are disjoint by factorization. For each $p$ its column and the common entry $y$ are supported on just $r$ primes. The minimum cost of meeting these constraints is
$$
 \min\left\{\sum_{p\le B}(d_p-r+1)_+,\ 1+\sum_{p\le B}(d_p-r)_+\right\}
 =\mathbf1_{y\le n/2^r}+\sum_{p\le B}\sum_{h\ge r+1}\mathbf1_{y\le n/p^h}.
$$
Indeed the two choices retain or discard the common entry.

By Landau's fixed prime-factor count, for fixed $a>0$ the number of such $y\le an$ is asymptotic to $aS$. Here one can use the classical squarefree form of Landau's theorem. Forbidding finitely many primes affects only a lower order term by the same count with one fewer factor (or at most finitely many values when $r=2$). For $p^h\le\sqrt n$ the count is $O_r(S/p^h)$ uniformly, and larger powers contribute $O_B(\sqrt n)$ in total by geometric summation. Thus the sum of the block costs divided by $S$ tends to
$$
 2^{-r}+\sum_{p\le B}\frac{p^{-r}}{p-1}.
$$

## Sufficiency

Only numbers supported on at most $r$ primes matter. Discard those with fewer than $r-1$ large primes, at cost $o_B(S)$. Indeed write each as a product of a number $v$ supported on primes up to $B$ and a number with at most $r-2$ distinct prime divisors. For $r\ge3$ and $v\le\sqrt n$ use the fixed-order Landau upper bound $O_r(nJ^{r-3}/(vL))$ on the second factor and sum using $\sum_v 1/v<\infty$. For $v>\sqrt n$ use the trivial bound $O_B(\sqrt n(1+L)^{\pi(B)})$, which also suffices for the case $r=2$ over all $v$ by counting smooth numbers alone.

Also discard numbers having a repeated large prime, at cost $O_r(S/B)+o(S)$. Remove the full prime power $p^h$ with $h\ge2$. The remaining factor has at most $r-1$ distinct prime factors. For $p^h\le\sqrt n$ sum the uniform bound $O_r(S/p^h)$. For $p^h>\sqrt n$ sum $n/p^h$, which is $O(n^{7/8})$ since $\sum_{p,h\ge2}p^{-3h/4}<\infty$.

Carry out the minimizing deletion in each block. Also discard all standalone $y$ having no prime above $\sqrt n$, at cost $o(S)$. For $r=2$ this follows immediately. Otherwise such $y>n^{3/4}$ must contain at least two primes exceeding $n^{1/(4(r-1))}$. Sum over one of these by the prime number theorem, giving $O_r(n/L)$ divided by the product of the other factors. The reciprocal sum for the second large factor is bounded by Mertens' estimate, and for the other $r-3$ factors is $O_r(J^{r-3})$.

An $r$-set with $r-1$ large primes now meets just its own block, and one with fewer meets nothing. On $r$ large primes the only possibilities are their full product and the $r$ products omitting a single prime. If the full product is at most $n$, at most one factor exceeds $\sqrt n$, so at least one of the shorter products has been discarded. This gives at most $r$ integers in every case. A set of $r-1$ primes supports at most one integer, and no smaller set supports any. Sending $B$ to infinity proves the assertion.

The [upper endpoint argument](supporting/support/upper-end.md) gives a quantitative estimate in terms of an arithmetic quantile in the divergent regime. Indeed, under the displayed divergence criterion the $k$th largest $\omega$ must tend to infinity by Landau’s count at each fixed level.
