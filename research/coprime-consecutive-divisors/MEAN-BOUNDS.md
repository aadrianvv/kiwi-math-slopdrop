# Mean bounds for the number of coprime consecutive divisors

**Research draft. Proposed proof, pending independent review.** Write $1=d_1<\cdots<d_{\tau(n)}=n$ for the positive divisors, and put
$$
F(n)=\#\{1\le i<\tau(n):(d_i,d_{i+1})=1\},\qquad
\varphi=\tfrac{1+\sqrt5}{2}.
$$

**Theorem.** As $N\to\infty$,
$$
\boxed{\displaystyle N(\log N)^{1/2}\ll
\sum_{n\le N}F(n)\ll N(\log N)^{\varphi-1}.}
$$
The lower bound holds even restricted to squarefree $n$. All constants are absolute and the logarithms are natural.

[Erdős and Tenenbaum, *Sur les fonctions arithmétiques liées aux diviseurs consécutifs*, J. Number Theory 31 (1989), (1.7) and (1.11), pp. 287–288](https://tenenb.perso.math.cnrs.fr/PPP/div-consec.pdf#page=3) give the exponents $0.88988\ldots$ above and $\log 3-1+o(1)$ below, suggesting that integers with unusually many prime factors should raise the mean beyond the latter exponent. The result here leaves the precise mean order open. It concerns neither the maximum at fixed $\omega(n)$ nor the normal exponent on a density-one set.

## 1. Divisibility and two forward gaps

For a parameter $M\ge1$ and any integer $r\ge1$ let $g_r(x)$ for $x\mid r$ be the logarithm of the ratio of the next divisor of $r$ to $x$, taking $g_r(r)=2M$. Write $h_r(x,y)=\min(g_r(x),g_r(y))$.

Suppose $d<e$ are consecutive divisors of $n$, $(d,e)=1$, and
$$
M\le\log(de)<2M.
$$
Remove a prime $p$ dividing $d$ exactly once in $n$, and optionally a prime $q$ dividing $e$ exactly once in $n$ (take $q=1$ for no removal there). Set $m=n/(pq)$, and let $r$ be the part of $m$ with all prime factors $\le e^{2M}$. Then
$$
d=px,\qquad e=qr/y,\qquad x\mid y\mid r,\qquad
0<\log(e/d)\le h_r(x,y).
\tag{1}
$$
Indeed $x=d/p$ and $e/q$ are coprime divisors of $r$. A divisor $z$ of $r$ just above $x$ would give the intermediate divisor $pz$ if $\log(z/x)<\log(e/d)$. The same argument for a divisor just above $y$ uses $qr/z$. The last divisor convention suffices because $\log(e/d)<2M$.

For all $r$, write $\Gamma(r)$ for the Euclidean operator norm of the matrix $[1_{x\mid y}]_{x,y\mid r}$. By tensor factorization, $\Gamma$ is multiplicative; $\Gamma(p)=\varphi$ by the singular values of the two-by-two triangular matrix of ones on and above the diagonal, and $\Gamma(p^a)\le a+1$ by the Frobenius norm. Hence
$$
\sum_{x\mid y\mid r}h_r(x,y)
\le \sum_{x\mid y\mid r}\sqrt{g_r(x)g_r(y)}
\le \Gamma(r)(\log r+2M).
\tag{2}
$$
These two forward gap tests, not merely the closeness of the original endpoints, will be used when averaging.

Put $X=\log N$ and let $1\le M\le X$. We will use
$$
\frac1M\sum_{m\le N}\frac1m
\sum_{x\mid y\mid r}\big(h_r(x,y)+M^{-5}\big)
\ll X M^{\varphi-1},
\tag{3}
$$
where $r$ is the same small-prime part of $m$. To prove this, summing reciprocals of the remaining part of $m$ with primes in $(e^{2M},N]$ costs at most $O(X/M)$ by Mertens' product theorem. Over unrestricted $r$ supported on primes through $e^{2M}$, Euler products give
$$
\sum_r\frac{\Gamma(r)}r\ll M^\varphi,\qquad
\sum_r\frac{\Gamma(r)\log r}r\ll M^{\varphi+1},\qquad
\sum_r\frac1r\sum_{x\mid y\mid r}1\ll M^3.
$$
Indeed the linear local coefficients are $\varphi$ and $3$ in the first and third products, with higher coefficients of polynomial growth, and the log weight costs $O(\sum_{p\le e^{2M}}(\log p)/p)=O(M)$. This proves (3) by (2).

## 2. Pair scales and weighted prime counts

We give negligible cases for both the arithmetic and harmonic averages, writing
$$
H_N=\sum_{n\le N}\frac{F(n)}n,\qquad M_0=(\log X)^3.
$$
The pairs with $\log(de)<M_0$ contribute $\ll NM_0^2$ to the arithmetic sum and $\ll XM_0^2$ to $H_N$: sum over $j=de\le e^{M_0}$ using $j\mid n$, at most $\tau(j)$ choices of the pair and $\sum_{j\le z}\tau(j)/j\ll(1+\log z)^2$. Pairs with $\log d<\frac12\log e$ number $O(1+\log X)$ per integer, since in order of occurrence the successive positive $\log e$ more than double. This costs $\ll N(1+\log X)$ and $\ll X(1+\log X)$ respectively.

Group the remaining pairs by $M\le\log(de)<2M$ with $M=2^j M_0$, $j\ge0$ and $M\le X$. Both $\log d,\log e$ are at least $M/3$. Write
$$
P=\exp((\log M)^4),\qquad
B_M(n)=\sum_{\substack{p^a\parallel n\\p\le P\ \mathrm{or}\ a\ge2}}a\log p.
$$
Integers with $B_M(n)>M/10$ may be discarded at negligible cost even summed over these scales. In fact with $\lambda=1/\log P$,
$$
\sum_{n\le N}\frac{\tau(n)}n e^{\lambda B_M(n)}
\ll X^2.
$$
For the Euler product upper bound, the linear terms of its logarithm are at most $2\sum_{p\le N}1/p+O(1)$ since $\sum_{p\le P}(p^\lambda-1)/p\ll\lambda\log P$; the higher terms are uniformly summable for $\lambda\le1/4$. Thus the exceptional harmonic cost per scale is $\ll X^2 e^{-M/(10\log P)}$, and the arithmetic cost at most $N$ times this. Since $M\ge M_0$, this is sufficient. On the remaining pairs we have
$$
\sum_{\substack{p\mid d,\ p\parallel n\\p>P}}\log p\ \gg M,
\qquad
\sum_{\substack{q\mid e,\ q\parallel n\\q>P}}\log q\ \gg M.
\tag{4}
$$

For any interval $I$ of length $h\ge0$ and $Z>0$ we use
$$
\begin{aligned}
\sum_{\substack{p>P\\\log p\in I}}\frac{\log p}{p}
&\ll h+M^{-5},\\
\sum_{\substack{p,q>P,\ pq\le Z\\\log(q/p)\in I}}
(\log p)(\log q)&\ll Z(h+M^{-5}).
\end{aligned}
\tag{5}
$$
Partition the log axis above $\log P$ into intervals $[v,v+\Delta)$ of length $\Delta=M^{-5}$. The classical prime number theorem with remainder $O(e^v e^{-c\sqrt v})$ for the prime log sum at $e^v$ bounds its mass per interval by $O(\Delta e^v)$ uniformly for $v\ge(\log M)^4$. This proves the first estimate. For the second, cover by product cells meeting the region; the sum is bounded by a constant times the integral of $e^{u+v}\,du\,dv$ over $u+v\le\log Z+2\Delta$, $v-u\in I+[-2\Delta,2\Delta]$. Changing to sum and difference proves (5).

## 3. Upper bound

First we claim $H_N\ll X^\varphi$. For a remaining scale $M$, majorize 1 per pair by a constant times the first sum in (4) divided by $M$. For each selected $p$, remove $p$ alone in (1). Given $m=n/p$ and $x\mid y\mid r$, the constraint (1) puts $\log p$ in an interval of length $h_r(x,y)$; the endpoints are recovered from $m,x,y,p$. Summing $\log p/p$ there by (5), then applying (3), costs $O(X M^{\varphi-1})$ at this scale. A geometric sum and the discarded cases prove the claim.

For the arithmetic sum we may omit $n\le\sqrt N$ at cost $O(\sqrt N X)$ using $\tau(n)$. For every remaining pair split
$$
\log n=\log(de)+\log(n/de).
$$
The latter weights contribute at most
$$
\sum_{m\le N} F(m)\sum_{p^j\le N/m,\ j\ge1}\log p
\ll N H_N\ll N X^\varphi.
$$
Indeed removing $p^j\mid n/(de)$ leaves both endpoints and cannot introduce an intermediate divisor, and the inner estimate is Chebyshev's bound.

For the first weights on the retained pairs, (4) bounds $\log(de)$ by a constant times the product of the two sums there divided by $M$. Remove both selected primes in (1); for each $m,x,y$ we now have
$$
pq\le N/m,\qquad
\log(q/p)\in \log(xy/r)+(0,h_r(x,y)].
$$
The second estimate of (5) with (3) bounds the cost by $O(N X M^{\varphi-1})$ for this scale. Summing gives $O(N X^\varphi)$. Divide by $\log n\ge X/2$ and include the initially discarded cases of Section 2 to obtain the asserted upper bound.

## 4. A positive proportion under the tilted weight

For squarefree $m$ with $k=\omega(m)$, call a coprime ordered pair of divisors $(d,e)$ separated at scale $h$ if neither endpoint has a **different** divisor of $m$ at absolute log distance at most $2h$. The order of $d,e$ is arbitrary. There are $3^k$ coprime ordered pairs before this restriction. We claim that for some absolute $\delta>0$ and
$$
h=h_m=\delta X/2^k
$$
we have
$$
\sum_m \frac{(3/2)^k}{m}\,
\frac{\#\{(d,e)\text{ separated at scale }h_m\}}{3^k}
\gg X^{3/2}.
\tag{6}
$$
Here it suffices to use squarefree $m\le N^{1/20}$ with $h_m=o(1)$ uniformly and $h_m\ge X^{-1}$.

To see this, choose a small constant $c_0>0$, put $t=\log X$ and $J=\lfloor\log(c_0 X)\rfloor$, and use the shells
$$
e^j<\log p\le e^{j+1},\qquad j_0\le j<J
$$
for a sufficiently large **fixed** $j_0$. Sample independent Poisson multiplicities of means $3/(2p)$ in these shells, taking $m$ to be the product of all labels. Assign each label independently and uniformly to $d,e$ or neither. The event of no repeat gives squarefree $m$ and, given such $m$, uniform coprime ordered pairs. Its individual mass at any such $m$ is
$$
\exp\left(-\sum_{p\text{ in shells}}3/(2p)\right)\frac{(3/2)^k}m,
$$
where the exponential prefactor is $\asymp X^{-3/2}$ by Mertens. It remains to show a positive probability of the required events.

Write $K_{\le j}$ for the number of labels through shell $j$, $K_{\ge j}$ for the number from $j$ to $J-1$, and $k$ temporarily for the total label count. Take $a=1.47$ so $1/\log2<a<3/2$. With probability at least $9/10$ we have
$$
K_{\le j}\le 2(j-j_0+1)+C,\qquad
K_{\ge j}\ge a(J-j)-C\qquad(j_0\le j<J)
\tag{7}
$$
for a fixed sufficiently large $C$, uniformly for sufficiently large $j_0$. Indeed shell means approach $3/2$, and the Poisson exponential bounds for each failure are $\ll e^{-c(C+l)}$ with $l$ the length of the corresponding prefix or suffix. On (7), $k\le2t+O(1)$ and $k\ge a t-O(1)$, which imply the stated uniform bounds on $h_m$ for any fixed $\delta>0$ and all sufficiently large $N$. The probability of a repeat is at most $O(\sum_{p>\exp(e^{j_0})}p^{-2})$, and $\mathbb E\log m=O(c_0 X)$ by the prime number theorem. Thus repeats and $\log m>X/20$ together cost at most $1/10$ for suitable $c_0,j_0$.

Condition on any counts satisfying (7) and any endpoint assignments. Still sample labels independently, in sampling order within their shells, with probabilities proportional to $1/p$, before imposing the no-repeat event. An alternative divisor differs from the chosen endpoint in a nonempty set of labels. Classify by the shell $j$ of the last changed label. At most $2^{K_{\le j}}$ choices are possible, and for each, conditioning on all but that last label, a displacement of magnitude at most $2h_m$ forces its logarithm into an interval of length $4h_m$ because its coefficient is $\pm1$. The prime number theorem with classical remainder and partial summation bound the conditional probability by
$$
O\left(h_m e^{-j}+\exp(-c_1 e^{j/2})\right)
$$
uniformly in the interval. The second term summed with multiplicities $2^{K_{\le j}}$ is arbitrarily small for $j_0$ large by the prefix bound. For the first term, using $K_{\le j}=k-K_{\ge j+1}$ with $K_{\ge J}=0$, the total is
$$
\ll \delta X\sum_{j_0\le j<J} 2^{C-a(J-j-1)}e^{-j}
\ll_{C,c_0}\delta
$$
since $a\log 2>1$. Taking $j_0$ large, then $\delta$ small and fixed, the union bound for both endpoints costs less than $1/4$. All these estimates are before rejecting repeats or large products. Consequently the joint success event has probability bounded below by an absolute positive constant, proving (6) with no loss in its exponent.

## 5. Inserting two large primes and recovering the data

Fix $m,d,e$ counted in (6) and set
$$
P_*=\sqrt{\frac{Ne}{md}},\qquad Q_*=\sqrt{\frac{Nd}{me}}.
$$
Choose a prime $p\in[P_*/2,2P_*/3]$, then a prime
$$
q\in\big[(pd/e)\exp(h_m),(pd/e)\exp(2h_m)\big].
$$
We have $P_*,Q_*\ge\sqrt N/m\ge N^{9/20}$. Uniformly there are
$$
\gg \frac{P_*}{X}\cdot\frac{h_m Q_*}{X}
=\frac{h_m N}{m X^2}
$$
choices by the prime number theorem with classical remainder, since $h_m\ge X^{-1}$. The primes are larger than $m^2$ and distinct: $p=q$ would require $e/d$ to be strictly greater than one but within the forbidden separation. Also $mpq\le (4/9)e^{2h_m}N\le N$ for large $N$.

Now $pd<qe$ are coprime divisors of the squarefree integer $n=mpq$. Every divisor of $n$ with neither large prime is at most $m<pd$ and every divisor with both is at least $pq>qe$. A divisor strictly between the endpoints containing $p$ alone would contradict the separation of $d$ on $m$, and one containing $q$ alone contradicts that of $e$. Thus this is a globally consecutive pair.

The output consisting of $n$ and the ordered adjacent pair uniquely recovers $p,q$ as the two largest prime factors oriented by the left and right endpoints. Division recovers $m,d,e$. We may therefore sum all these counts without overcounting the contribution to $\sum F(n)$. Substituting $h_m=\delta X/2^k$ and applying (6) gives
$$
\sum_{\substack{n\le N\\n\ {\rm squarefree}}}F(n)
\gg \frac{N}{X}\sum_m\frac{(3/2)^k}{m}
\frac{\#\{(d,e)\text{ separated}\}}{3^k}
\gg N X^{1/2}.
$$
This proves the lower bound.

