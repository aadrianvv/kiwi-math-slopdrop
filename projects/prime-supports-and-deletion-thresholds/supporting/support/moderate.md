# A uniform estimate up to powers of the logarithm

Using the notation and graph facts of [the main proof](../../p16a-prime-supports.md), for **every** $1\le t<n-\pi(n)$ we have
$$
 \log f(\pi(n)+t,n)=L B(T/L)+O(J),\qquad
 L=\log n,\quad T=\log t,\quad J=\log L.                        \tag{1}
$$
The implied constant is absolute. The exclusion of $k=n$ avoids a trivial zero-prime witness if zero is allowed. In particular with $U=\log(n/t)$,
$$
 \boxed{\log f(\pi(n)+t,n)\sim U^2/(4\log n)}
 \qquad \sqrt{\log n\log\log n}=o(U),\quad U=o(\log n).
$$
Indeed, put
$$
 d(T)=L D(T/L)=\sup_{r\ge3}\frac{L-T-L/r}{r-2},
$$
where $r$ runs through integers. For a positive numerator and $U=o(L)$ one has $r>L/U$, so $r-2\sim r$ uniformly. Maximizing $U/r-L/r^2$ gives $U^2/(4L)$, asymptotically attained by rounding $2L/U$ to the nearest integer. The error in (1) is then negligible.

## Uniform thinning

Here is a version of the thinning lemma whose constants are uniform even when the number of prime factors grows. Assume $L/3\le T\le L$, $40J\le b\le T-10J$. Consider $\gg e^T$ labels (sets of primes, repetitions between labels permitted), each prime at most $e^T/L^{10}$. In a label write $a_1\ge a_2\ge\dots$ for the natural logarithms of primes strictly exceeding $e^b$, padding the first two positions by $b$ when necessary. Suppose always
$$
 (a_1+a_2)/2 + \sum_{i\ge3}(a_i-b)\le T-10J.                         \tag{2}
$$
Then some $O(e^b L^2)$ labels have excess at least $e^b$ over their union of primes.

Truncate to $\asymp e^T$ labels first. Round just the first two entries up to integers $A_1,A_2$ and fix a common pair by pigeonholing. There are $m\gg e^T/L^2$ labels left. As in the original lemma use dummy first and second endpoints for missing entries. Form a reservoir with the dummies, all primes up to $e^b$, and independently each prime $e^b<p\le n$ with probability $e^b/p$. Its mean size is $O(e^b L)$ by the harmonic sum, and its size is $O(e^b L)$ except with probability $\exp(-\Omega(e^b L))$. Require only primes at positions three and later to be selected. By (2) the success probability for every label is at least
$$
 p_0=\exp((A_1+A_2)/2-T+10J-1).
$$
Thin further by independent label-specific coins to equalize all success probabilities to $p_0$. They still give increasing events in one product space.

At least half the labels have degree at their first endpoint $\gg m e^{-A_1}\gg L^8$. The same Harris estimate as in the main proof gives at least
$$
 \gg m p_0\min(1,m p_0 e^{-A_1})\gg e^{A_2}L^8
$$
expected disjoint pairs at common first endpoints, since $m p_0\gg e^{(A_1+A_2)/2}L^8$. The exceptional reservoir event costs $o(1)$ pairs in expectation. Hence a graph on $O(e^{A_2})$ second endpoints with this many edges and the required reservoir size exists. Extract $\lceil e^b\rceil+|\mathrm{reservoir}|$ units of excess using the graph facts. This is possible since $e^b L^2=o(e^{A_2}L^8)$. Lifting costs at most one first endpoint per edge for two labels as before.

If each label has prime product at most $n$, then (2) holds for $b=d(T)+40J$ provided $b\le T-10J$. For $r\ge3$ entries above $b$ its left side is at most
$$
 L-L/r-(r-2)b\le T-40(r-2)J
$$
by averaging, while at most two entries give the result immediately from the maximum-prime assumption.

## Upper bound

Throughout, write $F(T)=L B(T/L)$. This is continuous, nonincreasing and Lipschitz with constant $9/4$, by the formulas in the main proof.

### Large excess, $T\ge L/2+20J$

Pair integers disjointly at each prime above $\sqrt n$, retaining the remaining supports of the pairs as labels and retaining individual labels for integers having no such prime. As in the main proof this gives at least $t/2$ labels of prime product at most $n$, and the reduction loses no excess upon lifting. All primes in these labels are at most $\sqrt n\le e^T/L^{10}$. Apply uniform thinning with $b=d(T)+40J$, which satisfies $b\le T-10J$ for large $n$. Each application produces $O(e^b L^2)$ integers with surplus at least $e^b$.

For an exact prime count take $R=\lceil e^b L^8\rceil$. Repeat on unused labels until the number of corresponding original integers first exceeds $R$. There are always enough labels since $R=o(t)$ and they represent disjoint sets of integers. There are $\gg L^6$ applications, so the aggregate surplus is $\gg e^b L^6$, exceeding the possible overshoot $O(e^b L^2)$. The union of supports therefore uses at most $R$ primes and can be padded to exactly $R$.

### Intermediate excess, $L/3+100J\le T\le L/2$

Use the graph reduction of the main proof, now with cutoff for large primes $X=e^T/L^{10}$ and
$$
 q=L-2T+20J,\qquad
 b_0=d(T)+40J,\qquad
 b_1=(3L-5T)/4+40J.
$$
Here $X^3>n$, $40J\le b_0,b_1\le T-10J$, $b_1>q+10J$, and both $b_i\ge L/8$. If at least $t/2$ integers have no large prime, the direct product case of uniform thinning gives $O(e^{b_0} L^2)$ integers with surplus at least $e^{b_0}$.

Otherwise the ordinary graph on large primes with terminals has excess at least $t/2$. If the ordinary positive excess is at least $t/4$, extract $2\lceil e^{b_1}\rceil=o(t)$ bicycles using the reverse deletion argument in the main proof. Each costs $O((\sqrt n/t)L)$ edges, since huge vertices are independent as before. The surplus remains at least $e^{b_1}$ after including primes up to $e^q$.

In the remaining case we have $\gg t$ edge-disjoint terminal paths or terminal-to-cycle objects, each of length $O(\sqrt n/t)$, by the same forest argument. Apart from primes up to $e^q$, each label is a union of at most two terminal supports, each of prime product at most $e^{L-T+10J}$. We check (2) with $b=b_1$. For $r\ge4$ positions above the cutoff the bound is
$$
 2(L-T+10J)(1-1/r)-(r-2)b_1.
$$
This decreases for $r\ge4$ and at four equals $T-65J$. For three positions, the two smallest have sum at most $L-T+10J$, since some two lie in one support. Thus (2)'s left side is at most
$$
 (T-10J)/2+3(L-T+10J)/4-b_1=T-37.5J.
$$
For fewer positions (2) is automatic. The resulting objects lift to $O(e^{b_1} L^2\sqrt n/t)$ integers with surplus at least $e^{b_1}-e^q$.

In all three cases we have $O(e^{F(T)}L^{42})$ integers with surplus at least $n^{1/10}$. Set $R=\lceil e^{F(T)}L^{50}\rceil$. Include all primes up to $n^{1/20}$, and pad to exactly $R$ using occurring primes above $n^{19/20}$, if at least $R$ such primes occur. Each new prime unlocks a new integer because its cofactor is already supported. Otherwise only $o(n/L)$ distinct primes above $\sqrt n$ occur, so the large-excess pairing procedure gives $\gg n/L$ disjoint labels. Repeat uniform thinning on these with parameter $T'=0.9L$ and $b'=d(T')+40J$ until passing $R$ integers. Since $d(T')\le0.1L$ and $F(T)\ge L/6$, the surplus $\gg R/L^2$ beats the overshoot $O(e^{b'}L^2)$, giving the prescribed prime count.

Below $L/3+100J$ the classical bound is within the stated logarithmic error. In the gap $L/2<T<L/2+20J$, apply monotonicity at $t'=\lfloor\sqrt n\rfloor$ and Lipschitz continuity of $F$.

## Lower bound

For $T\ge7L/15$ we need $F(T)=d(T)$. We may assume $d(T)>100J$, since otherwise $f\ge1$ suffices. Choose an integer $r\ge3$ realizing $d(T)$, possible since the terms tend to zero. Then $r-2\le L/(100J)$, so $L/r\ge 50J$ for all sufficiently large $n$. Take all $N$ primes up to $e^{L/r}$ as pool, so $\log N\ge L/r-2J$ by the prime number theorem. We can choose $m=N+t$ distinct $r$-subsets, since $\log m\le T+1$ and
$$
 \log\binom Nr\ge r\log(N/r)\ge L-3rJ>T+1
$$
by $L-T=L/r+(r-2)d(T)$. As in the main proof, sample uniformly without replacement, take the products, and include all singleton primes outside the pool. For $s\le\exp(d(T)-20J)$ the probability of some $s$ pool vertices supporting $s+1$ sampled products is bounded by
$$
 \left( e^2 m s^{r-2}/N^{r-1} \right)^{s+1}.
$$
The constant here is uniform by $\binom Ns\le(eN/s)^s$ and the analogous bound for $\binom m{s+1}$. The base has logarithm at most
$$
 3+T+(r-2)(d(T)-20J)-(r-1)(L/r-2J)
 =3-(18r-38)J\le -10J.
$$
Summing gives $o(1)$. This proves the claimed lower bound.

For $L/3+100J\le T\le7L/15$, apply the chain construction of the main proof with $P=CtL$, $N\asymp\sqrt{n/P}/L$, and $m=N+t\asymp t$, using absolute constants. There are enough distinct quadruples since $4\log N=2(L-T)+O(J)>T+1$, enough private end primes in $(P/2,P]$ for sufficiently large $C$, and $P=o(\sqrt n)$. The pool is disjoint from the private primes. Each chain gets $\asymp\sqrt n/(mL)$ internal vertices, tending to infinity. The lower bound thus has logarithm at least
$$
 \tfrac12(3\log N-\log m)+L/2-\log m-J-O(1)
 = (5L-9T)/4+O(J)=F(T)+O(J).
$$
Finally, below $L/3+100J$, use monotonicity at $t'=\lceil n^{1/3}L^{100}\rceil$ and the fact that $F(T)=L/2$ up to $L/3$. This finishes (1).
