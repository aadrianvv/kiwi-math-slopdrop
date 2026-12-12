# The centre constant with a restricted reservoir

Use the notation of [the critical-window estimate](alteration.md) and suppose
$$
 U=2M+o(H\log J),\qquad M=\sqrt{LJ/2},\qquad H=L/M .
$$
For an integer $m$ and a set of primes $T$ write $\omega_T(m)$ for the number of its distinct prime divisors outside $T$. A witness on $s$ primes consists of $s+1$ integers supported on these primes.

Consider the extra requirement that some $T$ of size at most $6H$ satisfy $\omega_T(m)\le J^3$ for each of the $s+1$ integers. The least common $s$ guaranteed to admit such a witness satisfies
$$
 s\sim 2M/\log J .
$$
Indeed, the upper proof in [the critical window](alteration.md) gives this. In the repeated-pair case put both cofactor supports into $T$. In the rectangle case take the prime divisors of $C$, leaving at most $a+b=O(J^2)$ further factors in any product. The lower bound below works even allowing $HJ^{o(1)}$ primes in $T$ and an average of $o(H)$ factors outside it among the products remaining after removal of singleton primes.

This is a restricted result. The ordinary prime-support problem has no such requirement. In particular any improvement in the constant on the upper side must sometimes obtain witnesses outside this class.

## The distribution of factors in a short witness

Fix $0\le\alpha,\beta\le1$, and choose a positive $\epsilon$ less than
$$
 c_{\alpha,\beta}=\frac1{1/2+\alpha+(1-\alpha)\beta}.
$$
For all sufficiently large $n$ there is a family of $\pi(n)+t$ integers as follows. In every witness on $s\le(c_{\alpha,\beta}-\epsilon)M/\log J$ primes, remove the singleton primes of the family. For the remaining integers (a nonempty collection), **every** $T$ of size at most $HJ^{\alpha+o(1)}$ leaves on average more than $\beta H$ prime divisors outside $T$. This statement permits any fixed sequence of $o(1)$ errors in the exponent. The same proof permits an $o(H)$ increase in the outside allowance.

Use exactly the interval pool and sample of $2t$ products in [the alteration proof](alteration.md), with $r=\lfloor H\rfloor$. For a pool subset of size $u\le(c_{\alpha,\beta}-\epsilon)M/\log J$, it suffices to avoid $u+1$ selected products with the indicated small average. Indeed, after removing the singletons from a witness, take $u$ to be the size of the union of the remaining supports. There are at least $u+1$ remaining integers, because each removed singleton costs its own prime outside the pool. Retain the $u+1$ with smallest $\omega_T$. We can intersect $T$ with the $u$ primes.

There are at most $2^u$ choices of that intersection. Given $j$ factors outside it, the number of candidate products is bounded by
$$
 \binom{|T|}{r-j}\binom uj
 \le \exp\left((\alpha(r-j)+j)\log J+o(H\log J)\right)
$$
uniformly in $0\le j\le r$. This follows from $\binom vm\le(ev/m)^m$ and $m\log(H/m)=O(H)$ for $0\le m\le H$, since $u=O(HJ)$. The number of lists of outside counts is at most $(r+1)^{u+1}$. Across the $u+1$ products the average log count per product is therefore at most
$$
 (\alpha+(1-\alpha)\beta+o(1))H\log J.
$$
Write $D$ for the number of pool products and $N$ for the pool size. Equations (3) and (4) of the alteration proof give
$$
 \log N\le M+O(H),\qquad
 \log(2t/D)\le -U+M+\tfrac12H\log J+O(H).
$$
A prescribed ordered list of $u+1$ distinct products is sampled with probability at most $(2t/D)^{u+1}$. Summing over pool subsets, intersections and lists as above, the expected number of forbidden configurations at size $u$ is bounded by
$$
 \exp\left((u+1)(1/2+\alpha+(1-\alpha)\beta+o(1))H\log J\right)
 \le \exp((1-\eta)L)
$$
for some $\eta>0$. Thus the total expected number is $o(t)$. Delete one product per such configuration, and complete the family as in the alteration proof. Taking $\alpha=\beta=0$ proves the claimed restricted constant.

## A separate limitation of graph extraction

In [the tilted proof](tilted.md), the typical graph step has $\log v\asymp U$, $\log(E/v)\asymp h=L/U$, and must finance a reserve of order $B=e^d/d$, where $d\sim U^2/(4L)$. A bound depending only on those graph sizes cannot improve the order $Bd$ in that step.

For example take $v=\lceil e^U\rceil$, $E=\lceil v e^h\rceil$ and a uniformly chosen simple graph with these sizes. Put $b=\lceil B\rceil$. For $1\le s\le c b U/h$, the probability some $s$ vertices carry at least $s+b$ edges is at most
$$
 \binom vs \binom{\binom s2}{s+b}
 \left(\frac E{\binom v2}\right)^{s+b}
 \le \exp\left(-b\log(v/s)+(s+b)(h+O(1))\right).
$$
Since $\log s\le d+O(1)=o(U)$ and $h=o(U)$, this is at most $\exp(-bU/2)$ for small fixed $c$. The sum tends to zero. Thus some graphs require order at least $bU/h\asymp Bd$ vertices for excess $b$. This observation leaves open improvements exploiting the choice of reserve or the simultaneous structure of many graphs.
