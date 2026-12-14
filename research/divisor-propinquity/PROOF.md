1:# A tight normal scale for the propinquity of divisors
30:The [exceptional-set companion](EXCEPTIONAL.md) determines the logarithmic exponent for integers having no two divisors within a fixed multiplicative ratio.

## 1. Two covering facts
48:## 2. From integers to independent small-prime exponents
65:## 3. Shells, labels and cost estimates
103:## 4. A simultaneous upper estimate on the small-prime part
125:## 5. A simultaneous lower estimate by repeated opportunities
185:## 6. The macroscopic factors and the second independent coordinate
# A tight normal scale for the propinquity of divisors

Research draft. Proposed proof, not externally reviewed.

Write $\omega(n)$ for the number of distinct prime factors. For $n>1$ put
$$
E(n)=\min_{d<d',\, d\mid n,\,d'\mid n}\log(d'/d),\quad
A(n)=\frac{3^{\omega(n)}}{\log n}.
$$
For $t\ge0$ consider ordered pairs of positive integers and write
$$
r_-(n,t)=\sum_{\substack{dd'\mid n,\ (d,d')=1\\|\log(d'/d)|\le t}}1,\qquad
r_+(n,t)=1+\sum_{\substack{dd'\mid n\\0<|\log(d'/d)|\le t}}1 .
$$
In particular the condition here is $dd'\mid n$, not just that the two numbers divide $n$ separately. We always have $r_-\le r_+$. The threshold for either count to exceed one is $E(n)$, since a pair of divisors can first be divided by its gcd.

**Theorem.** For each $\varepsilon>0$ there are $0<c_\varepsilon<1<C_\varepsilon$ such that for all sufficiently large $N$, all but at most $\varepsilon N$ of the integers $2\le n\le N$ satisfy **simultaneously**
$$
c_\varepsilon(1+t A(n))\le r_-(n,t)\le r_+(n,t)\le 1+C_\varepsilon t A(n)
\qquad(0\le t\le\log n). \tag{1}
$$
In particular $A(n)E(n)$ and its reciprocal are tight for a uniformly sampled integer. Equivalently, for every function $F(n)\to\infty$,
$$
\frac{\log n}{F(n)3^{\omega(n)}}\le E(n)\le F(n)\frac{\log n}{3^{\omega(n)}}
$$
on a set of asymptotic density one.

This is a statement with constants depending on the allowed exceptional proportion, **not** fixed constants on a density-one set, a limiting distribution for $A(n)E(n)$, or a quantitative exceptional-set bound. The [mixed-Poisson companion](POISSON.md) uses a separate factorial-moment argument to obtain the limiting microscopic process. For the classical problem and the sharp logarithmic exponent see [Erdős and Hall, *The propinquity of divisors*](https://www.renyi.hu/~p_erdos/1979-26.pdf) and the discussion of the Maier–Tenenbaum theorem in [Tenenbaum's survey, p. 4](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=4). Direct comparators are [Raouj, Stef and Tenenbaum, *Mesures quadratiques de la proximité des diviseurs*, Math. Proc. Cambridge Philos. Soc. 150 (2011), 73–96, (1.2), Corollaries 1.4–1.5](https://tenenb.perso.math.cnrs.fr/PPP/RST.pdf#page=3). Their quantitative results give bounds on $E$ with powers $-5$ and $10$ of $\log\log n$ and a uniform estimate on $r_\pm$ with growing factors. We remove the growing losses in the sense of (1); we do not assert bounds on each individual $\omega$-level.

The key point is to retain the constant scale when summing over signed prime assignments. The factor $3$ strictly exceeds $e$, so a **reverse** bound on counts in the last few shells makes the important collision costs summable. Two elementary covering arguments then give control over all radii simultaneously.

## 1. Two covering facts

For a finite multiset of $M$ real points $\mathcal U$ and $L>0$, the set of $z$ for which
$$
\#\bigl(\mathcal U\cap[z-t,z+t]\bigr)>Lt\quad\text{for some }t>0
$$
is covered by at most $M$ intervals of total length at most $12M/L$. Indeed for each possible nonempty consecutive block of $r$ points in sorted order of diameter less than $2r/L$, form the interval about its first point of radius $2r/L$. These intervals cover the bad set, and each contains the indicated block. Greedily take disjoint intervals in decreasing size order, discarding any that meet a chosen one. The triples of the chosen intervals cover, while the sum of their original block sizes is at most $M$.

For the other direction, let nonnegative integer weights $w_j$ on integer cells be supported in $|j|\le C M+1$ with
$$
\sum w_j=M,\qquad \sum w_j^2\le C M
$$
for some $C\ge1$. Then $\gg_C M$ occupied cells $j$ satisfy
$$
\sum_{|i-j|\le r}w_i\ge \eta_C(2r+1)\qquad(0\le r\le M,\ r\text{ integral}) \tag{2}
$$
for some $\eta_C>0$. Indeed take one violating interval for each bad occupied cell. These intervals have a subcollection covering the bad cells with overlap at most two: in a minimal cover none contains another, and among three intervals sharing a point the middle is covered by the other two. The total weight of the bad cells is therefore $O(C\eta_C M)$ by the support and radius restrictions. Take $\eta_C$ small enough for this to be at most $M/2$, and use Cauchy–Schwarz.

## 2. From integers to independent small-prime exponents

Put $X=\log N$. For a fixed large $K\ge10$ write
$$
T=\lfloor\log(X/K)\rfloor,\qquad Y=\exp(e^T),\qquad N^{1/(eK)}<Y\le N^{1/K}.
$$
Take independent geometric exponents $V_p$ for $p\le Y$ with $\Pr(V_p\ge a)=p^{-a}$ for integers $a\ge0$. We need only a one-sided form of the classical Kubilius comparison. For any event $\mathcal B$ of these coordinates and uniform $n\le N$,
$$
\Pr_n\big((v_p(n))_{p\le Y}\in\mathcal B\big)
\ll \Pr\big((V_p)_{p\le Y}\in\mathcal B\big)+1/K, \tag{3}
$$
with absolute constant for $N$ sufficiently large depending on $K$.

Here is a proof. The expected log of $n_{\le Y}=\prod_{p\le Y}p^{v_p(n)}$ is at most $\sum_{p\le Y}\log p/(p-1)=\log Y+O(1)$ by Mertens' estimate. In particular $\log n_{\le Y}>X/4$ has probability $O(1/K)$. For a fixed small-prime part $d\le\sqrt N$, the remaining factor is $\le Z=N/d$ with no prime divisor $\le Y$, so there are $O(Z/\log Y)$ choices. This suffices since the independent probability of $d$ is $d^{-1}\prod_{p\le Y}(1-1/p)\asymp1/(d\log Y)$.

For completeness the rough-factor bound follows from elementary Selberg weights. Put $D=\sqrt Y$, $G=\sum_{k\le D}\mu^2(k)/\varphi(k)\gg\log D$ (already the squarefree harmonic sum has this order by the union bound over square divisors $a^2$, $a\ge2$). Set $y_k=\mu(k)/(G\varphi(k))$ for $k\le D$ and $\lambda_d=d\sum_{d\mid k,\,k\le D}\mu(k/d)y_k$ for $d\le D$. Then $\lambda_1=1$, $|\lambda_d|\le d$, and $\sum_{k\mid d,\,d\le D}\lambda_d/d=y_k$. Summing $(\sum_{d\mid m,\,d\le D}\lambda_d)^2$ over $m\le Z$ majorizes the desired count. Expansion and $\gcd(d,f)=\sum_{k\mid d,\,k\mid f}\varphi(k)$ give $Z\sum_k\varphi(k)y_k^2+O(D^4)=Z/G+O(Y^2)$, as required.

## 3. Shells, labels and cost estimates

Fix an arbitrarily small error allowance $\xi>0$. Choose an integer $m_0$ large, put $P=\exp(e^{m_0})$, and impose a fixed bound $B$ on the part supported on primes $\le P$. This bound fails with probability at most $\xi$ in the independent model for $B$ sufficiently large. Realize the remaining marks $1_{\{V_p\ge1\}}$ by independent Poisson counts $N_p$ of means $\nu_p=-\log(1-1/p)$, marking if $N_p\ge1$, then sampling the remaining exponent at each marked prime from its conditional law. By taking $m_0$ large we may ensure that the probability any $p>P$ under consideration has $N_p\ge2$ or $V_p\ge2$ is at most $\xi$, by summing $O(p^{-2})$. We do **not** condition the label sampling on absence of repeats.

Use shells $e^\ell<\log p\le e^{\ell+1}$, $\ell\ge m_0$, with point counts $Z_\ell$. The classical prime number theorem with the de la Vallée Poussin remainder gives by partial summation
$$
\sum_{p\le \exp v}\nu_p=\log v+C_0+O(\exp(-c\sqrt v))\qquad(v\ge2). \tag{4}
$$
Thus the $Z_\ell$ are independent Poisson of means $1+O(\exp(-c e^{\ell/2}))$. Given the counts in the shells being used, the labels are independent, sampled proportionally to $\nu_p$ within each shell. Index them in shell order and in sampling order within a shell. If $v_i$ is the log of label $i$ and $s_i$ the lower log endpoint of its shell, then for any interval $I$,
$$
\Pr(v_i\in I\mid\text{counts})\ll
\min\left(\frac{|I|}{s_i}+\exp(-c\sqrt{s_i}),\ |I|+\exp(-s_i)\right). \tag{5}
$$
The first estimate follows from (4) by intersecting with the shell, the second by summing reciprocals of all integers. Both apply also conditional on all other labels.

For any large integer $m\le T$, use shells $m_0\le\ell<m$ and put
$$
S=e^m,\qquad k=k_m=\sum_{m_0\le\ell<m}Z_\ell,\qquad M=3^k,\qquad A=M/S.
$$
The following profile conditions hold together with probability at least $1-\xi$ for every sufficiently large $m$, with constants depending on $\xi$ but not on $m$:
$$
0.99m\le k\le1.01m,\quad
\#\{i:s_i<m^3\}\le C\log m,\qquad \sum_{i\le k} e s_i\le C S, \tag{6}
$$
$$
k_m-k_{m-r}\ge a r-D\qquad(1\le r\le m-m_0), \tag{7}
$$
where $1/\log 3<a<1$ is fixed. The first two count assertions follow by Poisson concentration, and the log-sum bound by expectation and Markov. For (7) the left side has Poisson mean $r+O(1)$ uniformly. For fixed sufficiently small $s>0$, the failure probability at $r$ is $\ll \exp(-sD-(1-e^{-s}-as)r)$ by exponential Markov. Sum over $r$ and take $D$ large.

On this profile $A\ge e^{0.07m}$ for large $m$ and
$$
\sum_{i\le k}\left(\frac{3^i}{s_i}\right)^\beta\ll_\xi A^\beta
\qquad(\beta=1,\ 1/2). \tag{8}
$$
Indeed within shell $\ell$ sum a geometric progression ending at $i=k_{\ell+1}$; by (7) the ratio $3^{k_{\ell+1}} e^{-\ell}/A$ is bounded by a constant times $\exp(-(a\log 3-1)(m-\ell-1))$. This strict decay is the source of the constant scale.

We call labels with $s_i<\sqrt m$ small, those with $\sqrt m\le s_i<m^3$ intermediate and the others large, within this calculation. The sum of the log values of all small labels is at most $e C\sqrt m\log m=o(m)$. When labels are distinct, two different signed assignments on just these labels have log sums separated by at least $\exp(-o(m))$: the difference is the log of a nonunit rational with numerator and denominator at most $\exp(2e C\sqrt m\log m)$. The same spacing from zero holds for any nonzero such signed sum plus a log ratio of integers bounded by $B$. These estimates use only unique factorization and $|\log(u/v)|\ge1/\max(u,v)$ for distinct positive integers.

## 4. A simultaneous upper estimate on the small-prime part

We claim that except for probability $O(\xi)$ in the independent model, with $m=T$, the number of ordered pairs $dd'\mid\prod_{p\le Y}p^{V_p}$ with
$$
0<|\log(d'/d)|\le t
$$
is $O_\xi(tA)$ for **all** $t>0$. Work on the bounded small-prime part and count profile of Section 3, handling repetitions by the stated exceptional probability. Each pair gives one of $O_B(1)$ offsets $\alpha=\log(b'/b)$ with $b,b'\le B$, and an assignment of coefficients in $\{-1,0,1\}$ to the $k$ labels. For a fixed pair $b,b'$ and assignment there is at most one pair of divisors when the primes above $P$ have exponent at most one. Assignments supported on small labels alone contribute nothing for $t<e^{-0.03m}$ by the spacing estimate; for larger $t$ even their total number $O_B(3^{C\log m})$ is $o(tA)$.

For all other assignments group by the largest index $i$ with nonzero coefficient and its sign. Conditional on counts and all other labels, the test is membership of $v_i$ within distance $t$ of a multiset of at most $3^{i-1}$ targets, one per assignment of earlier signs. For a parameter $L\ge1$ define
$$
U_i=(A\,3^i/s_i)^{1/2}.
$$
The first covering fact bounds the event that their count exceeds $L U_i t$ for some $t>0$ by a union of $O(3^i)$ intervals of total length $O(3^i/(L U_i))$. Thus for a large label its conditional probability is
$$
\ll L^{-1}\sqrt{3^i/(s_i A)}+3^i e^{-c m^{3/2}},
$$
by (5). For intermediate labels use instead
$$
\ll L^{-1}\sqrt{s_i3^i/A}+3^i e^{-\sqrt m}.
$$
The intermediate sum is $o(1)$ since there $i\le C\log m$. The large-label sum is $O_\xi(1/L)+o(1)$ by (8) and $k\le1.01m$. These bounds on bad events do not require conditioning on distinctness. Union over the finitely many offsets and both signs; then take $L$ sufficiently large depending on $\xi,B$. Since $\sum U_i\ll_\xi A$ by (8), the claim follows.

## 5. A simultaneous lower estimate by repeated opportunities

First work at just one $m$, using its count profile. Write $\Delta=S/M=1/A$, and place all $M$ signed sums
$$
u_\sigma=\sum_{i\le k}\sigma_i v_i,\qquad \sigma\in\{-1,0,1\}^k,
$$
in cells $[j\Delta,(j+1)\Delta)$ with occupancies $w_j$. Let $\mathcal D$ be the event of distinct labels here. Uniformly over the profiles,
$$
\mathbb E\left[1_{\mathcal D}\sum_j w_j^2\,\middle|\,\text{counts}\right]\ll_\xi M. \tag{9}
$$
Indeed for each $\sigma$ there are $2\cdot3^{i-1}$ assignments whose largest differing index is $i$. For small $i$ in the sense $s_i<\sqrt m$, the two sums cannot be in the same cell on $\mathcal D$ by spacing. Otherwise, given all other labels, having difference below $\Delta$ in absolute value constrains $v_i$ to an interval of length at most $2\Delta$, since its coefficient in the difference has magnitude one or two. Drop $1_{\mathcal D}$ for these terms. By (5) the intermediate contribution per $\sigma$ is
$$
\ll \sum_{\sqrt m\le s_i<m^3}3^i(\Delta+e^{-\sqrt m})=o(1).
$$
The large-label contribution is at most a constant times
$$
\sum_{s_i\ge m^3}3^i(\Delta/s_i+e^{-c m^{3/2}})\ll_\xi1
$$
by (8). The diagonal contributes one, proving (9).

Consequently for every sufficiently large $m$, except for probability at most $3\xi$, the profile holds, the labels are distinct and $\sum w_j^2\le C' M$ for a fixed $C'$ by Markov. Call this a ready scale. Increase $C'$ to cover the support in (6), so $|j|\le C'M+1$. By (2), the union $G$ of the good cells has length $\gg_\xi S$ and lies within $[-(C'+1)S,(C'+1)S]$. For every $z\in G$ we have simultaneously
$$
\#\{\sigma:|u_\sigma-z|\le t\}\gg_\xi t M/S\qquad(\Delta\le t\le S). \tag{10}
$$
Use (2) with $r=\lfloor t/\Delta\rfloor-1$, since distances to the corresponding cells are at most $(r+1)\Delta$.

Reveal primes with $\log p\le S$ first. There is a fixed $H=2C'+6$ such that, provided $HS\le\log Y$, on a ready scale the conditional probability is $\gg_\xi1$ of finding distinct marked primes $p,q$ with
$$
S<\log p,\log q\le HS,\qquad \log p-\log q\in G. \tag{11}
$$
To see this, split all Poisson processes independently into red and blue halves. First seek a red $q$ with $\log q\in[(C'+3)S,(C'+4)S]$, an event of probability bounded below by (4); select one if present. Independently seek a blue $p\ne q$ with $\log p\in\log q+G$. Each translated good cell lies in $[2S,HS]$ and has intensity $\gg_\xi \Delta/S$ by (4), since $\Delta\ge\exp(-O(m))$ and the error is $O(\exp(-c\sqrt S))$. Summing gives intensity bounded below even after removing $q$, whose contribution is $o(1)$. This proves (11).

For such $p,q$, each assignment gives the pair
$$
d=p\prod_{\sigma_i=-1}p_i,\qquad d'=q\prod_{\sigma_i=1}p_i
$$
where $p_i$ is the prime of label $i$. These pairs are distinct, coprime and their products divide the independent small-prime part. Their log ratios are $u_\sigma-(\log p-\log q)$. Thus the independent count $r_-$ is $\gg_\xi 1+t M/S$ for $0\le t\le S$, by (10) and the pair $(1,1)$.

To make success highly probable, choose a fixed integer $J$ with $e^J>H$ and use $R$ scales
$$
m=T-jJ\qquad(1\le j\le R)
$$
in increasing order of $m$. Each pivot range fits before the next reveal. With probability at least $1-6\xi$ at least half the scales are ready, by the expectation of the number not ready and Markov's inequality. If $q_i$ denotes the conditional probability of success at the $i$th attempt given all primes through its low cutoff, then
$$
\mathbb E\prod_{i=1}^R e^{q_i}1_{\{\text{attempt }i\text{ fails}\}}\le1
$$
by successive conditioning. Thus the probability of no success with at least $R/2$ scales ready is at most $\exp(-c_\xi R/2)$. Take $R$ sufficiently large depending only on the fixed constants and $\xi$. No independence of ready scales is needed.

With an additional exceptional probability $\le\xi$ the number of labels in the last $RJ$ shells can be bounded by a constant depending on $\xi,J,R$, by the Poisson means. The bounded part on primes $\le P$ contributes at most a fixed number of distinct primes. Thus at any successful scale, writing $d_Y=\prod_{p\le Y}p^{V_p}$, we have
$$
\omega(d_Y)=k_m+O_\xi(1),\qquad S\asymp_{\xi,K} X
$$
outside the stated exceptions, since all its low labels are distinct. The count is monotone in $t$, so its lower estimate at $t=S$ suffices up to a changed constant also for $S<t\le X$. Together with Section 4, where $S=e^T\asymp_K X$ and $k_T\le\omega(d_Y)$ on distinctness, we have proved off a set of probability $O(\xi)$ that
$$
r_-(d_Y,t)\gg_{\xi,K}1+\frac{t3^{\omega(d_Y)}}{X},\qquad
r_+(d_Y,t)-1\ll_{\xi,K}\frac{t3^{\omega(d_Y)}}{X}
\qquad(0\le t\le X). \tag{12}
$$
The counts have the same definitions for $d_Y=1$. Also outside probability $O(\xi)$ the part on primes $\le P$ is bounded by $B$, each prime above $P$ occurs to exponent at most one, and $\omega(d_Y)\le1.1\log X$, by the same estimates.

## 6. The macroscopic factors and the second independent coordinate

Transfer the exponent conclusions of (12) and the following sentence to $d_Y=n_{\le Y}$ by (3); they depend only on the exponents, not on any auxiliary labels. We may also impose
$$
\log n>0.9 X,\qquad \log n_{\le Y}\le X/4,\qquad
v_p(n)\le1\text{ for }p>Y.
$$
The total probability excluded so far is $O(\xi+1/K)+o(1)$ with absolute constants, by (3), the expectation in Section 2 and $\sum_{p>Y}p^{-2}=o(1)$. There are at most $eK$ factors above $Y$, so $\omega(n)\le2\log X$ for large $N$, and the lower bound in (1) follows from (12). For the upper bound, note first that for every divisor $b\mid n$ the total number of ordered pairs $dd'\mid b$ is
$$
\prod_{p^a\parallel b}\binom{a+2}{2}\ll_B3^{\omega(b)}. \tag{13}
$$
Only the primes dividing the bounded part can have exponents greater than one. This suffices for $t\ge X/4$. For $0<t<X/4$ the pairs using no primes above $Y$ are controlled by (12). Give each prime above $Y$ coefficient $1,-1,0$ according as it occurs in $d'$, in $d$, or neither. If these coefficients are all the same and nonzero, their log contribution in absolute value is at least $0.65X$, while the remaining contribution is at most $X/4$, so no such pair occurs. It remains to handle terms with two of the coefficients different.

We give the required uniform counting bound. Fix distinct $\sigma,\tau\in\{-1,0,1\}$. For any real interval $I$ and any $Z\le N$,
$$
\#\{p,q>Y:\ pq\le Z,\ \sigma\log p+\tau\log q\in I\}
\ll_K Z\left(\frac{|I|}{X^2}+\exp(-c_K\sqrt X)\right), \tag{14}
$$
where $p,q$ are primes. For $|I|\le1$ partition by $j\le\log(pq)<j+1$. We can assume $\tau\ne0$ by interchanging variables. The two linear forms have determinant $\tau-\sigma\ne0$, so $\log p$ lies in an interval of bounded length. For fixed $p$, the admissible $\log q$ lie in an interval of length at most $|I|$ with upper endpoint at most $j+1-\log p$. The prime number theorem with remainder bounds the number of $q$ by
$$
\ll_K \frac{e^j}{p}\left(|I|/X+\exp(-c_K\sqrt X)\right)
$$
since $\log q>\log Y>X/(eK)$. The sum of $1/p$ over the indicated range is $O_K(1/X)$ by (4). Summing the geometric progression in $e^j$ proves (14). For longer $I$ split into pieces of length at most one and absorb the accumulated errors in the first term.

Fix $b$ with $n=bpq$ possible under our restrictions. Thus (13) holds for $b$, and $\omega(b)\le2\log X$. For the fixed pair of signs, form the multiset of targets
$$
\mathcal U_b=\{-\log(f'/f):ff'\mid b\}.
$$
It has at most $C_B3^{\omega(b)}\ll_B X^3$ terms. For $L\ge1$, the first covering fact shows that the values $z$ for which
$$
\#(\mathcal U_b\cap[z-t,z+t])>L t\,3^{\omega(b)}/X
\quad\text{for some }t>0
$$
are covered by $O_B(X^3)$ intervals of total length $O_B(X/L)$. Apply (14) to these intervals with $z=\sigma\log p+\tau\log q$ and $Z=N/b$. Sum over $b\le N$ and over the finitely many sign choices. The number of exceptional integers is at most
$$
\ll_{K,B} \sum_{b\le N}\frac{N}{b}
 \left(\frac1{LX}+X^3\exp(-c_K\sqrt X)\right)
\ll_{K,B} N/L+o(N). \tag{15}
$$
Off this set, for every choice of the two prime factors and coefficients the contribution is bounded by $L t\,3^{\omega(n)}/X$ at all radii. There are only $O_K(1)$ choices and overcounting is harmless. This proves the desired upper estimate after choosing $K$ large, $\xi$ small, $B$ as above and finally $L$ large to make the total exceptional proportion less than $\varepsilon$. The radius zero is immediate.

Taking $t=E(n)$ in the upper bound gives $E(n)\gg_\varepsilon 1/A(n)$, and taking $t=2/(c_\varepsilon A(n))$ in the lower bound gives the opposite inequality (if this exceeds $\log n$, use $E(n)\le\log n$). This proves the conclusions.
