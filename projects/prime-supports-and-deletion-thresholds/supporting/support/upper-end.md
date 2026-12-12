# The upper endpoint of the dense range

Use the notation of [the dense quantile proof](quantile.md), and suppose $k/n\to1$. Let $r$ be the $(k-\pi(n))$th largest value of $\omega$ there and let $r_*$ be the $k$th largest, in both cases counting multiplicity. Suppose $r\to\infty$. Then
$$
 r-1\le r_*\le f(k,n)\le r+1+\lceil\log_2(4r)\rceil .
$$
In fact the upper bound also holds with $r_*$ in place of $r$. Thus the estimate gives $f(k,n)\sim r_*$ even if $r_*=o(J)$ diverges arbitrarily slowly.

Normal order shows $r\le(1+o(1))J$. We give the spacing estimate
$$
 \frac{L}{n}\#\{u\le n:\omega(u)=r-1\}\longrightarrow\infty.                 \tag{1}
$$
This gives $r_*\ge r-1$ since $\pi(n)\sim n/L$. As in [*A Sharp Hall Obstruction*, Eq. (11)](https://www.overleaf.com/read/txdtmxbdctvr#0deab3), choosing $k$ integers with $\omega\ge r_*$ proves $f(k,n)\ge r_*$. In proving the upper bound write $m$ for either $r$ or $r_*$, so
$$
             n-k\le\#\{u\le n:\omega(u)\le m\}.                     \tag{2}
$$
We can pass to subsequences on which $r/J$ has a limit.

## Positive limiting ratio

If $r/J\to c\in(0,1]$, the prime construction from the quantile proof gives for $j=r-1,r,r+1$
$$
 \#\{u\le n:\omega(u)=j\}
 \ge \frac nL\exp\{(c(1-\log c)+o(1))J\}.
$$
Indeed the reciprocal sum in the construction is $J-o(J)$ and Stirling's formula applies. This proves (1). For $m=r$ the dense quantile proof applies with $s=\lceil cJ/100\rceil$ as the cutoff on the number of distinct small primes. That proof needs only $m\asymp J$, a polynomial-in-$L$ spacing bound at $m+1$, and the fact that the number with $\omega>m+1$ is at most $k-\pi(n)-n/L^D$ for some fixed $D$. For $m=r_*$ the same last condition holds since there are fewer than $k$ numbers with $\omega>m$ and the level $m+1$ has size much larger than $\pi(n)$. This proves both upper bounds in this case.

## Vanishing limiting ratio

For $m\to\infty$, $m=o(J)$, we first show
$$
     \#\{u\le n:\omega(u)\le m\}
          \ll \frac nL\frac{J^{m-1}}{(m-1)!}.                        \tag{3}
$$
For each $1\le j\le m$, weight integers with $\omega(u)=j$ by $\log u$. Decomposing $\log u$ over exact prime powers, and then dropping the coprimality restriction, gives
$$
 \sum_{\substack{u\le n\\\omega(u)=j}}\log u
 \le\sum_{\substack{y\le n\\\omega(y)=j-1}}
                 \sum_{p^h\le n/y,\ h\ge1} h\log p
 \ll n\frac{(J+O(1))^{j-1}}{(j-1)!}.
$$
Here $\sum_{p^h\le x}h\log p\ll x$ follows from the Chebyshev bound on primes, with all higher powers contributing $O(\sqrt x\log^2(2x))$. The harmonic sum over $y$ follows by expanding the $(j-1)$st power of $\sum_{p\le n}1/(p-1)=J+O(1)$. Integers below $\sqrt n$ contribute negligibly to (3), and on the rest $\log u\ge L/2$. The sum over $j$ is dominated by its last term, proving (3).

For $j\in\{r-1,r,r+1\}$, put $X=\exp(J^4)$. We claim
$$
 \#\{u\le n:\ u\text{ squarefree},\ \omega(u)=j,\quad
                      \#\{p>X:p\mid u\}\ge j/2\}
               \gg \frac nL\frac{J^{j-1}}{(j-1)!}.                  \tag{4}
$$
Draw $j-1$ independent primes $p\le n$ with probabilities $1/(p S)$, where $S=\sum_{p\le n}1/p=J+O(1)$. A repeat has probability $O(j^2/J^2)=o(1)$. The expected number drawn below or at $X$ is $O(j\log J/J)=o(j)$ by Mertens' estimate. The expected logarithm of their product $v$ is $O(jL/J)=o(L)$ by partial summation. Thus with probability $1-o(1)$ all primes are distinct, fewer than $j/2$ are small, and $v\le n^{1/4}$. The reciprocal sum of the resulting products is $(1-o(1))S^{j-1}/(j-1)!$. Complete each product by one prime in $(n/(2v),n/v]$. There are $\gg n/(vL)$ choices uniformly by the prime number theorem, and the added prime is the unique largest one. This proves (4).

Equation (4) at $j=r-1$ proves (1). At $j=m+1$ its lower bound exceeds (3) by a factor tending to infinity since $J/m\to\infty$. Thus by (2) any input family contains $\gg n/L$ members of (4) at $j=m+1$. Every such member has at least $d=\lceil\log_2(4m)\rceil$ large prime factors eventually. Apply the full $d$-coordinate box argument from the quantile proof directly to these members. The resulting $2^d$ distinct integers use at most $m+1+d$ primes, and $2^d>m+1+d$. Padding the support to that size proves the desired bound. $\square$
