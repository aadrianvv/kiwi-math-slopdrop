# A uniform law at the Erdős–Tenenbaum critical width

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $\mu(A)$ denote the density of multiples of a finite set of positive integers. For $n\ge3$ write
$$
B_\lambda(n)=\bigcup_{d\mid n}\bigl(d,d(1+(\log n)^{-\lambda})\bigr]\cap\mathbb Z,\qquad
\lambda_*=\log4-1 .
$$
[Erdős and Tenenbaum, *Ensembles de multiples de suites finies*, Discrete Math. 200 (1999), 181–203, p. 3, immediately after (5)](https://tenenb.perso.math.cnrs.fr/PPP/Suites_finies.pdf#page=3) suggest that $\mu(B_{\lambda_*}(n))$ tends to one on a density-one set, as it does below the threshold. The strict sides are due to Raouj; see [Tenenbaum's later survey, p. 5](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=5) and Raouj, *Sur la densité de certains ensembles de multiples*, [I](https://doi.org/10.4064/aa-69-2-121-152), [II](https://doi.org/10.4064/aa-69-2-171-188). The assertion at equality is **false**.

**Theorem.** Write $\omega(n)$ for the number of distinct prime factors and $\Phi$ for the standard normal distribution function. Then
$$
\mu(B_{\lambda_*}(n))=
\Phi\left(\frac{\omega(n)-\log\log n}{\sqrt{\log\log n}}\right)+o(1) \tag{1}
$$
in natural density. In particular, as $n$ is sampled uniformly up to $N$, the left side converges in law to the **uniform distribution on $[0,1]$**.

Here is a joint version. For $r=2,3$ put
$$
d=r-1,\qquad b=\log2,\qquad \lambda_r=\frac{rb}{d}-1>0 .
$$
For each fixed $n$ and fixed $z\in\mathbb R$, let $P_{r,z}(n)$ be the limiting proportion of independent integers $n_2,\ldots,n_r$ for which there exist divisors $a_1\mid n$, $a_j\mid n_j$ with
$$
0<\log(a_j/a_1)\le h(n)\quad(2\le j\le r),\qquad
h(n)=\log\left(1+(\log n)^{-\lambda_r} e^{z\sqrt{\log\log n}}\right).
$$
The inner natural density is taken for fixed $n$; all choices of the divisors are then in a bounded range and the event is periodic in each auxiliary integer. For this version,
$$
P_{r,z}(n)=
\Phi\left(\frac{\omega(n)-\log\log n+(d z/b)\sqrt{\log\log n}}{\sqrt{d\log\log n}}\right)+o(1) \tag{2}
$$
in natural density. Formula (1) is $r=2,z=0$. For the related simultaneous tuple problem see [Raouj and Stef, *Sur la proximité des diviseurs des entiers* (1999)](https://doi.org/10.1006/jnth.1998.2355). We use the iterated density just defined and do not assert uniformity for auxiliary integers sampled from finite ranges growing jointly with $n$.

## 1. A count threshold

Let $n$ be uniform on $1,\ldots,N$, and set
$$
X=\log N,\qquad t=\log X,\qquad h=X^{-\lambda_r} e^{z\sqrt t},\qquad m_+=\lceil t\rceil+1.
$$
We may restrict to $n\ge\sqrt N$ with probability $1-o(1)$. There $h(n)$ is between fixed positive multiples of $h$. It suffices to treat the event of existence of the indicated divisors at width $h$, since all arguments below hold unchanged for any fixed positive multiple, with the **same** threshold.

For $j=2,\ldots,r$, use independent prime exponents $V_{jp}$ with $\Pr(V_{jp}\ge a)=p^{-a}$ for integers $a\ge0$. Availability of a divisor means its exponents are bounded by these exponents. This exactly realizes the inner densities by CRT. For each prime realize $1_{\{V_{jp}\ge1\}}$ by the positivity of a Poisson count of mean $\nu_p=-\log(1-1/p)$ and complete the exponent conditionally, independently across types and primes. Use shells
$$
e^\ell<\log p\le e^{\ell+1},\qquad \ell\ge0.
$$
The prime two is separate. Let $K_j(m)$ count the Poisson points of type $j$ in the first $m$ shells, and put $W_j=K_j(m_+)$. These variables $W_j$ are independent of $n$ and of one another with laws $\operatorname{Pois}(t+O(1))$. For type one put $K_1(m)=\#\{p\mid n:\log p\le e^m\}$ and $W_1=\omega(n)=K_1(m_+)$.

Write $E$ for the hit event at width $h$. We shall prove
$$
\Pr\big(E\ \triangle\ \{B>0\}\big)=o(1),\qquad
B=b\sum_{j=1}^r W_j-rbt+d z\sqrt t. \tag{3}
$$
The band $|B|\le t^{1/4}$ has probability $o(1)$, by the maximum point probability $O(1/\sqrt t)$ of $W_2$. Thus we need a nonexistence argument below this band and an existence argument above it. The main identity for the cutoff is
$$
\exp(B)=2^{\sum_j W_j}(h/X)^d. \tag{4}
$$

## 2. Sampling estimates

The prime number theorem with the classical de la Vallée Poussin remainder gives
$$
\sum_{\log p\le u}\nu_p=\log u+c_0+O(e^{-c\sqrt u}),\qquad u\ge2 ,
$$
by partial summation. Hence the independent shell counts have means $1+O(e^{-c e^{\ell/2}})$ for large $\ell$. Given the counts, point labels are independent, sampled with probabilities proportional to $\nu_p$ within their shells; keep sampling order, not magnitude order. For a log label in a shell with large lower endpoint $s$ the conditional probability of any interval of length $v$ is
$$
\ll \min\left(v/s+e^{-c\sqrt s},\ v+e^{-s}\right). \tag{5}
$$
The second bound uses all integers. Both are uniform conditional on every other label. We will also use the lower bound $\gg_H h/S$ for the intensity of any interval of length $h$ inside $[S,HS]$ with $S\asymp X$, $H>1$ fixed, by the same prime number theorem. In fact $h=\exp(-\lambda_r t+O(\sqrt t))$.

For transferring small-prime estimates to the first type, fix any large constant $K$ and set
$$
m_-=\lfloor t-\log K\rfloor,\qquad Y=\exp(e^{m_-}).
$$
Thus $N^{1/(eK)}<Y\le N^{1/K}$. For any event of the exponents of $n$ at primes $\le Y$ and any independent auxiliary variables,
$$
\Pr(\text{event})\ll\Pr_{\rm geom}(\text{event})+1/K, \tag{6}
$$
where only the first type is replaced by the independent geometric model, with absolute implied constant for $K\ge10$ and sufficiently large $N$ depending on $K$.

Indeed the expected log of the part of $n$ on primes $\le Y$ is at most $\sum_{p\le Y}(\log p)/(p-1)=\log Y+O(1)$, giving probability $O(1/K)$ of exceeding $\sqrt N$ in size. For any fixed such part $a\le\sqrt N$, the remaining factor is $\le Z=N/a$ with no prime divisor $\le Y$, so there are $O(Z/\log Y)$ choices by the elementary upper-bound sieve. This suffices by Mertens' product theorem since the corresponding geometric probability is $\prod_{p\le Y}(1-1/p)/a$. For clarity, the sieve bound follows on taking $D=\sqrt Y$, $G=\sum_{k\le D}\mu_{\rm Mob}(k)^2/\varphi(k)\gg\log D$, with $\mu_{\rm Mob}$ the Möbius function. Put $u_k=\mu_{\rm Mob}(k)/(G\varphi(k))$ and $c_f=f\sum_{f\mid k,\,k\le D}\mu_{\rm Mob}(k/f)u_k$. Then $c_1=1,\ |c_f|\le f$ and $\sum_{k\mid f,\,f\le D}c_f/f=u_k$. Summing $(\sum_{f\mid m,\,f\le D}c_f)^2$ over $m\le Z$ majorizes the sifted count and equals $Z/G+O(Y^2)$ by expansion and the divisor identity for the gcd. Already the squarefree harmonic sum gives the indicated lower bound on $G$ by the union bound over square divisors. This proves (6), with the extra independent variables included by averaging.

## 3. Below the threshold

Set $a=0.995$. The following bounds hold jointly with probability $1-o(1)$:
$$
W_j\le 2t,\qquad K_j(\lceil 7\log t\rceil)=O(\log t),\qquad
K_j(l)\le W_j-a(m_+-l)+O(\log t)\quad(0\le l\le m_+). \tag{7}
$$
For the Poisson types the first two follow by concentration and the last follows because the reverse counts have mean $m_+-l+O(1)$ uniformly. Exponential Markov gives a failure probability at reverse length $v$ of $O(\exp(-c_1 v-c_2 D\log t))$ for an allowance $D\log t$, using $1-e^{-s}>as$ for $s>0$ sufficiently small. For type one use (6) to $m_-$, then note that there are at most $eK$ prime factors above $Y$ and $m_+-m_-=O_K(1)$. In the geometric model the total difference between mark counts and Poisson counts is bounded in probability over all shells, since $\sum_p\nu_p^2<\infty$. Thus for each fixed $K$ the transferred estimates, with fixed slack in the constants independent of $K$, fail with limiting upper probability $O(1/K)$; send $K$ to infinity. One uses e.g. $1.5t$ before transfer for the first bound.

In addition we may allow an arbitrarily small fixed exceptional probability and require the following. The sum of excess exponents $\sum_{p\mid n}(v_p(n)-1)$ is bounded by a fixed constant, by its bounded expectation. Thus the number of divisors of $n$ supported in the range of $K_1(l)$ is $\ll 2^{K_1(l)}$. In each auxiliary type, any available integer can be written as
$$
c\prod_{i\in I}p_i
$$
using a subset of its Poisson labels and a positive integer $c$ below a fixed bound. Indeed there are almost surely only finitely many primes with exponent at least two by summability of $p^{-2}$, and the prime two can be absorbed into $c$. We take a union over **all** integers $c$ up to the fixed bound. We need no conditioning on the values of the individual prime exponents or on absence of repeated labels.

Condition on $n$ and the auxiliary shell counts. Small potential hits with $\log a_1<t^6$ contribute $o(1)$ in probability. Indeed since $a_j>a_1$ are integers we need $a_1\ge1/(e^h-1)$, so $\log a_1\gg t$ for large $N$. By (7) the possible choices of $a_1$, offsets and subsets in these initial shells are polynomially many in $t$. In at least one auxiliary type (in fact each), a selected label must have log at least a constant times $t/\log t$; choose a label of largest shell without looking at its value. For fixed other labels its admissible interval has length $h$, so the second estimate of (5) beats every power of $t$.

For the remaining choices partition by $e^{l-1}<\log a_1\le e^l$, and write $S=e^l$. We have $S\ge t^6$ and $l+1\le m_+$, and all the labels used belong to the range through $l+1$. In each auxiliary type the largest selected shell must have lower endpoint $\gg S/t$ by the total count bound in (7), or the selection is impossible. Thus by (5) the conditional probability for specified choices is $O((ht/S)^d)$, testing one such independent label per auxiliary type. Here $S/t\ge t^5$, so the prime number theorem error is negligible. The number of choices is $O(2^{\sum_j K_j(l+1)})$. The resulting bound per scale, by (4) and (7), is
$$
t^{O(1)}\exp\big(B-(rab-d)(m_+-l)\big).
$$
Since $rab>d$ for both $r=2,3$, the sum is $o(1)$ when $B<-t^{1/4}$. Letting the fixed exceptional probability go to zero proves $\Pr(E,\ B<-t^{1/4})=o(1)$.

## 4. A collision bound above the threshold

Work temporarily with all $r$ types in the independent prime model. Fix a small constant $\xi>0$. Use labels in shells
$$
l_0=\lceil4\log t\rceil\le\ell<m,\qquad S=e^m,
$$
where $m=t+O(1)$ with a fixed offset and $m\le m_-$. Denote their total count over all types by $k$ and put $M=2^k$. For each type require at least $a v-D$ labels in its last $v$ shells, $1\le v\le m-l_0$. Require also that the sum over all labels of the upper log endpoints of their shells is at most $CS$. These requirements hold with probability at least $1-\xi$ for $D,C$ sufficiently large depending only on $\xi$: use the same exponential reverse-count bound as in (7) with fixed allowance $D$, summing a geometric series, and Markov's inequality for the log endpoint sum, of expectation $O(S)$. All constants here may be taken independent of the fixed offset, for sufficiently large $t$ depending on it.

Give type one direction $v_1=(-1,\ldots,-1)$ in $\mathbb R^d$, and type $j\ge2$ direction $v_j$ the $(j-1)$st coordinate vector. Each of the $M$ subsets of labels has a vector $u_I$ obtained by adding their log values times these directions. Consider the multiplicity function
$$
F(x)=\sum_I 1_{(0,h]^d-u_I}(x).
$$
On any qualifying count profile,
$$
\int F=M h^d,\qquad
\mathbb E\left[\int F^2\,\middle|\,\text{counts}\right]
\ll_\xi M h^d\left(1+M(h/S)^d\right). \tag{8}
$$
We prove the second bound. Take two independent uniform subsets and for each type $j$ let $R_j$ be the depth of its highest shell on which they differ, with depth $p=m-1-\ell$ in shell $\ell$. If there is no difference in that type set $R_j=\infty$. With $L=m-l_0$ and $\gamma=ab$, the $R_j$ are conditionally independent and
$$
\Pr(R_j\ge p\mid\text{counts})\le 2^D e^{-\gamma p}\qquad(0\le p\le L).
$$
This uses the chance $1/2$ of agreement on each label in the preceding $p$ shells. Given the assignments, a chosen differing label of depth $p$ has log density in the interval sense of (5). For a one-dimensional constraint of width $2h$ on it the probability is $O((h/S)e^p)$, as the lower log endpoint is at least $t^4$. All $R_j=\infty$ has probability $1/M$.

For $r=2$ a single differing label suffices. Testing one at the smallest finite depth gives total nondiagonal collision probability
$$
\ll_\xi (h/S)\sum_{p<L}e^{(1-2\gamma)p}\ll_\xi h/S.
$$
Here a collision means two boxes intersect. For $r=3$ any two distinct types are linearly independent with determinant of absolute value one. When at least two types differ, take the two smallest depths $p\le q<L$. Given the other labels, a collision restricts the two selected logs to intervals of length $O(h)$ by inversion of the corresponding two direction vectors. The total contribution is
$$
\ll_\xi (h/S)^2\sum_{p\le q<L} e^{(1-\gamma)p+(1-2\gamma)q}
\ll_\xi(h/S)^2,
$$
because $3\gamma>2$. The depth factor used here is $O_\xi(e^{-\gamma(p+2q)})$, allowing the finitely many orders of the types.

There remains for $r=3$ the case of just one differing type. Its contribution is
$$
\ll_\xi(h/S)\sum_{p<L}e^{(1-\gamma)p-2\gamma L}
\ll_\xi (h/S)e^{(1-3\gamma)L}
=o((h/S)^2).
$$
Indeed $L=t-O(\log t)$, $\log(S/h)=\tfrac32 b t+O(\sqrt t+1)$ and $(3a-\tfrac32)b>1$. This check is needed because a single differing type supplies only one independent interval. Multiplying the combined collision bound by $M^2h^d$ proves (8).

## 5. Fresh labels and repeated attempts

Say a scale is ready if the count conditions above hold, its labels are distinct within types, and the realized square integral satisfies (8) with the expectation removed and a sufficiently large fixed implied constant. Each scale is ready except with probability at most $3\xi$ for large $N$, by Markov and the negligible probability of Poisson repeats at these prime sizes. If also $M(h/S)^d\ge1$, Cauchy–Schwarz gives
$$
|\{x:F(x)>0\}|\gg_\xi S^d.
$$
The union lies in $[-(C+1)S,(C+1)S]^d$. From its equal-size boxes greedily select disjoint ones whose total volume is still $\gg_\xi S^d$, since tripling those chosen covers all the others.

Reveal the points through log size $S$. On the two indicated conditions we can complete a hit with conditional probability at least $\rho_\xi>0$ using fresh points with logs in $(S,HS]$ for a fixed $H=2C+6$. Indeed seek exactly one point of each type there, an event of probability bounded below. Require the first point's log $y_1$ to lie in $[(C+3)S,(C+4)S]$, which has positive conditional probability bounded below as well. Then require $(y_2-y_1,\ldots,y_r-y_1)$ to belong to one of the selected boxes. For each, conditional independence and the prime intensity lower bound in Section 2 give probability $\gg_\xi(h/S)^d$, since all translated intervals are within $[2S,HS]$. Sum over the disjoint boxes. Adding these points to the corresponding selected subsets gives available divisors in all types with log differences in $(0,h]^d$. There is no requirement of coprimality between types.

Take an integer $J$ with $e^J>H$ and use $R$ scales $m=m_--jJ$, $1\le j\le R$, in increasing order of $m$. Here $R$ is fixed, to be chosen large. All labels lie below the cutoff $Y$ for the first type and each trial is settled by the next reveal. Except with probability at most $6\xi$ at least half the scales are ready, by Markov applied to the number not ready. Write $q_j$ for the conditional probability of a successful completion at each attempt, given its low reveal. Successive conditioning gives
$$
\mathbb E\prod_{j=1}^R e^{q_j}1_{\{\text{attempt }j\text{ fails}\}}\le1.
$$
Consequently the probability of no success with at least half the scales ready and $M(h/S)^d\ge1$ at every scale is at most $\exp(-\rho_\xi R/2)$. No independence of readiness at different scales is assumed.

Return to the setting of Section 1. For transfer define
$$
B'=b\left(K_1(m_-)+\sum_{j=2}^r W_j\right)-rbt+d z\sqrt t.
$$
This uses only the prime marks up to $Y$ for type one, and in the independent comparison model $K_1(m_-)$ still counts **distinct** marked primes up to $Y$. In the actual integer model $B-B'\le b eK$, so $B>t^{1/4}$ implies $B'>t^{1/4}/2$ for large $N$. In the independent model at all the fixed trial scales, the number $k$ in (8) is at least $K_1(m_-)+\sum_{j=2}^r W_j-O_{K,R,J}(\log t)$ with probability $1-o(1)$. Indeed the omitted initial shells have $O(\log t)$ points and the omitted final bounded number of shells have bounded expected count. The prime two costs at most one in $K_1$. Hence $B'>t^{1/4}/2$ ensures $M(h/S)^d\ge1$ at every trial off a set of probability $o(1)$, by (4).

The event $B'>t^{1/4}/2$ with no hit using only primes $\le Y$ for type one is measurable for the comparison (6); the Poisson construction of trial labels is needed only to bound this event **in the independent model**. Its probability there is at most $6\xi+\exp(-\rho_\xi R/2)+o(1)$. Apply (6); since $K$ may be taken arbitrarily large, $\xi$ arbitrarily small and $R$ sufficiently large after $\xi$, this proves $\Pr(E^c,\ B>t^{1/4})=o(1)$. This finishes (3).

## 6. Conditioning on the first integer

Given $n$, the sum $\sum_{j=2}^r W_j$ is Poisson of mean $d t+O(1)$. Its centered and normalized distribution function tends uniformly to $\Phi$, so by (3) and taking conditional expectations,
$$
P_{r,z}(n)=\Phi\left(\frac{\omega(n)-t+(d z/b)\sqrt t}{\sqrt{d t}}\right)+o(1)
$$
in mean absolute error for uniform $n\le N$. The preceding argument applies to the actual width $h(n)$ by sandwiching between fixed multiples of $h$ for $n\ge\sqrt N$: both bounding events agree with $\{B>0\}$ up to probability $o(1)$. Replacing $t$ by $\log\log n=t+O(1)$ on this range changes the right side by $o(1)$ in probability, e.g. by (7). This proves (2). Finally the Erdős–Kac theorem and the probability integral transform give the uniform law in (1).
