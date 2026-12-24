# The transition at square-root logarithmic deficit

Use [the uniform estimate's notation](moderate.md). Write $W=\sqrt{LJ}$. If $U=L-T\sim cW$ for any fixed $0<c<\infty$, then
$$
 f(\pi(n)+t,n)=L^{\max(1/2,c^2/4)+o(1)}.
$$

## Upper bound

Fix $\gamma>\max(1/2,c^2/4)$, set $b=\gamma J$. We refine the uniform thinning proof. Discard integers with more than $4U$ distinct prime factors. There are $o(t)$ such since $\sum_{a\le n}2^{\omega(a)}\le\sum_{a\le n}\tau(a)\ll nL$. Pairing at primes above $\sqrt n$ still gives $\gg t$ disjoint labels of prime product at most $n$, now each of size at most $8U$.

Take the same profile of two largest positions as in uniform thinning, with natural logs $a_i$, rounded bounds $A_1,A_2$, and $m\gg e^T/L^2$ labels. Write $F=\sum_{i\ge3}(a_i-b)$, where positions are restricted to primes above $e^b$. Uniformly for some fixed $\kappa>0$,
$$
 (A_1+A_2)/2+F\le T-\kappa(W+A_1),\qquad F\le L-A_1+1.            \tag{1}
$$
Indeed if there are $r\ge3$ positions, the left side is at most
$$
 1+L-L/r-(r-2)b\le L-2\sqrt\gamma W+2b+1.
$$
It is also at most $1+L-a_1/2$, giving the claimed margin once $A_1$ exceeds a sufficiently large multiple of $W$. At most two positions give immediate slack since $A_1\le L/2+1$.

Use the reservoir with probabilities $\min(1,e^b/p)$, and thin by independent coins to the common success probability $p_0=\exp(-\max F)$ over these labels. The Harris argument gives expected disjoint pair count
$$
 \gg m p_0 \min(1,m p_0 e^{-A_1})\gg
 e^{A_2}\exp(\kappa(W+A_1)/2),
$$
since $mp_0\gg L^{-2}\exp((A_1+A_2)/2+\kappa(W+A_1))$. The middle minimum is at least $\exp(-U-O(J))$ by the second inequality of (1). By Mertens' estimate the mean reservoir size is $O(e^b J)$. **Conditional on success of any one label**, at most $8U=o(e^b)$ primes are forced and the remaining Bernoulli laws are unchanged. Hence the expected number of survivors on outcomes of reservoir size above $C e^b J$ is $\le m p_0\exp(-\Omega(e^b J))$ by Chernoff with large fixed $C$. This is negligible even relative to the pair count.

Thus some graph on $O(e^{A_2})$ vertices has the indicated edge count and reservoir cost. The entropy proof of the bicycle bound in [the main proof](../../p16a-prime-supports.md) gives bicycles of **bounded** size here. Its length parameter need only satisfy $(1+2u/v)^l>3v$, and $\log(1+2u/v)\gg_{\kappa} A_2$, even after deleting half the edges. Consequently $O(e^b J)$ edges suffice for $\lceil e^b\rceil+|\mathrm{reservoir}|$ units of excess. Lift as before. Repeat with unused labels until passing $R=\lceil e^b J^4\rceil$ integers. There are $\gg J^3$ steps, so surplus exceeds the $O(e^b J)$ overshoot. This yields exactly $R$ supporting primes and proves the upper bound upon letting $\gamma$ decrease.

## Lower bounds

First take $r=\lfloor(c/2)\sqrt{L/J}\rfloor$, with $N$ pool primes up to $e^{L/r}$. There are enough distinct $r$-subsets to take $N+t$ products, since $\log\binom Nr\ge L-r(J+O(1))>T+1$ by the prime number theorem. Include singleton primes outside the pool. Any positive-excess family must include at least one product, proving the exponent $1/2$.

For $c>\sqrt2$, put instead $r=\lfloor2L/U\rfloor$, $\mu=L/r$, $D=\lfloor\mu/J\rfloor$. Use pool primes in the disjoint intervals
$$
 (e^{\mu+j-1},e^{\mu+j}],\qquad -D\le j\le D,\quad j\in\mathbb Z .
$$
Let $N$ be their total count, so $\log N\le\mu+D$. There are at least
$$
 M\ge \frac{\exp(L-o(W))}{r!}
$$
distinct products of $r$ distinct pool primes at most $n$. Indeed, there are at least $(2D+1)^r/(2rD+1)$ ordered tuples of interval indices summing to zero. Their count at zero is maximal by symmetric unimodality, preserved by convolution with an interval indicator by taking successive differences. Each tuple contributes at least $e^L(C\mu)^{-r}$ ordered choices by the prime number theorem, excluding previously used primes at each step. Divide by $r!$ and use $r\log J=o(W)$. Since $\log r!\sim W/c$, this exceeds $m=N+t\sim t$.

Choose $m$ of these products uniformly without replacement, and include singleton primes outside the pool. For fixed $1/2<\gamma<c^2/4$ and $s\le L^\gamma$, the probability some $s$ pool vertices support at least $s+1$ chosen products is at most
$$
 \binom Ns\binom m{s+1}\left(\frac{s^r}{r!M}\right)^{s+1}
 \le \left(\frac{Nm s^r}{r!M}\right)^{s+1}.
$$
The base has logarithm at most
$$
 \mu+D-U+r\gamma J+o(W)
 =(-c/2+2\gamma/c+o(1))W,
$$
uniformly negative by a fixed multiple of $W$. Summing finishes the proof.

## Below the transition

If $k=o(n)$ and $U=o(W)$, then
$$
 \log f(\pi(n)+t,n)\sim\log(U+J).
$$
This completes the logarithmic estimates down to the dense end of the question.

Indeed, with $V=U+J$, take $b=\max(1,4U^2/L)$ and discard integers with more than $8V$ distinct prime factors before pairing. The same divisor bound makes this negligible. Run the critical upper proof with this cutoff. The margin in (1) now has $W$ replaced by $U+\sqrt L$, since $2\sqrt{Lb}=2\max(\sqrt L,2U)$ and $b=o(J)$. In particular the loss of $L^2$ in the two-position pigeonhole remains harmless. Take $H=\lceil C(V+e^b J)\rceil$ for a sufficiently large absolute constant $C$. Conditional on one successful label at most $16V$ primes are forced. The probability of reservoir size over $H$ is therefore at most $e^{-H/2}$ by the exponential moment bound for independent indicators, increasing $C$ as needed. This is negligible relative to $\exp(-U-O(J))$. The bounded-length bicycle argument produces surplus at least $H$ with at most $C_1 H$ integers, by requesting $2H$ units of graph excess. For an exact size use $R=\lceil 2C_1^2 H\rceil$ and repeat up to the first overshoot, which is dominated by the accumulated surplus. Thus $f\ll H$, with $\log H\sim\log V$.

For a lower bound, Hardy–Ramanujan's normal order theorem supplies more than $k$ integers with at least $J/2$ distinct prime factors. Also, take a primorial $Q$ of $\lfloor U/(4\log U)\rfloor$ primes, so $Q\le e^{U/2}$ by the prime number theorem for large $U$. From the $\lfloor n/Q\rfloor$ multiples of $Q$, take $t+\pi(n/Q)$ distinct ones, possible since $U\to\infty$ and $n/Q\gg t e^{U/2}$. All their factors lie in the pool of primes up to $n/Q$. Add singleton primes outside it. A positive-excess family must include at least one multiple of $Q$, proving $f\gg\max(J,U/\log U)$. This gives the matching logarithmic lower bound.

## Combined formula

Together with [the uniform estimate](moderate.md), for **any** sequence $\pi(n)<k=o(n)$,
$$
 \boxed{\displaystyle
 \log f(k,n)\sim\max\{L B(T/L),\ \log(U+J)\}.}
$$
To see this take subsequences so that $U/W$ has an extended limit. At zero, $d(T)=O(U^2/L)=o(J)$ and also $d(T)=o(\log(U+J))$, by splitting at $U=L^{1/3}$. For finite positive limits, $d(T)\sim U^2/(4L)$ and $\log(U+J)\sim J/2$. At infinity $LB(T/L)\gg U^2/L\gg J$ with $J=o(U^2/L)$, using the explicit piecewise formula if $U/L$ is bounded away from zero and the rounded maximum otherwise. Thus the relevant estimate applies in each case.
