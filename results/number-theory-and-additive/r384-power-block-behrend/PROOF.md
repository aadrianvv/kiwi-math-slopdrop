# Power blocks in Tenenbaum's Behrend conjecture, including equality

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. Result and background

A sequence of integers exceeding one is Behrend if its set of multiples has natural density one. In [G. Tenenbaum, *Uniform distribution on divisors and Behrend sequences*, L'Enseignement Mathématique 42 (1996), 153–197, author PDF p. 18, Corollary 6 and the conjecture after (3.4)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=18), put
$$
\mathcal B_\beta(\delta)=
\bigcup_{j\ge2}
\left(j^\beta,\ j^\beta\left(1+\frac1{j(\log j)^\delta}\right)\right]
\cap\mathbb Z_{>1},\qquad \beta>0,\quad 1/\beta\notin\mathbb Z.
$$
The cited corollary gives sufficiency for $\delta<\tfrac12\log(12/11)$; the following paragraph proposes $\delta<\log 2$ with optimal exponent. For $\beta>1$ the non-Behrend side $\delta>\log2$ already follows from Hall–Tenenbaum's necessary condition, as given in [Tenenbaum, *On block Behrend sequences*, Theorem A, (1.2)](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf#page=2): the blocks are eventually of length at least a fixed positive power of their starting point, and the sum there converges by taking the sawn-block parameter just below $1-\log2$. The sufficient criterion in Theorem 1 of that paper imposes a lower relative length (iv) not met here.

**Theorem.** For every $\beta$ as above and every real $\delta$,
$$
\boxed{\mathcal B_\beta(\delta)\ \text{is Behrend}\quad\Longleftrightarrow\quad
\delta\le \log2 .}
$$
The squarefree members already suffice on the positive side. The result holds for the open-left integer sets, with either upper-endpoint convention, including when $\beta<1$ and individual intervals may have length less than one. In §6 we give a more general boundary test for arbitrary interval targets at nonintegral powers. The power-block theorem does not depend on §6.

Write $\alpha=1/\beta$, $b=\log2$. For $\delta>0$ the condition for large $d$ is precisely
$$
j<d^\alpha\le j+U_j,\qquad
U_j=j\left[\left(1+\frac1{j(\log j)^\delta}\right)^\alpha-1\right]
\sim\frac{\alpha}{(\log j)^\delta}.
$$
Here $U_j<1$ eventually, so $j=\lfloor d^\alpha\rfloor$. Thus the tail is sandwiched between fractional-part targets
$0<\{d^\alpha\}\le c(\log d)^{-\delta}$ with two positive constants $c$, regardless of whether the upper endpoint of the original power interval is included. In particular exact integer powers do not supply any hit in that tail.

For a more flexible statement let $\lambda\ne0$ be real, and $\alpha>0$ nonintegral. For each sufficiently large integer $t$, choose any interval $I_t$ on the unit circle of length $0<h_t\le1$, and form
$$
\mathcal A=\left\{d>1:\quad t\le\log\log d<t+1,\quad
 \{\lambda d^\alpha\}\in I_t\ \text{for some such }t\right\}.
\tag{1}
$$
Either endpoint convention is allowed. We prove Behrend for $h_t\gg e^{-bt}$ and non-Behrend for $h_t\ll e^{-\delta t}$ with $\delta>b$. This proves the theorem by the sandwich above; for $\delta\le0$ use containment of the tail with exponent $b$.

## 2. Probability model and two exponential estimates

Let $V_p$ be independent nonnegative integers with $\Pr(V_p\ge j)=p^{-j}$. Say $d$ is present when $v_p(d)\le V_p$ for all primes. By the Davenport–Erdős theorem on multiples (e.g. [the same block paper, p. 1](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf#page=1)), the lower density of the multiples equals the probability that some member is present: finite sets have the prescribed probabilities by the Chinese remainder theorem and one passes to increasing finite sets. Infinitely many hits almost surely therefore suffice. If almost surely only finitely many members are present, the probability of a tail hit tends to zero. Avoid the finite initial part by conditioning the valuations at its prime factors to be zero, a positive-probability event which cannot increase the chance of a tail hit. This gives non-Behrend and also shows why finite changes among integers exceeding one do not affect the decision.

We give details of the analytic input. Write $e(u)=e^{2\pi i u}$.

**Integer power-phase sums.** Given fixed $0<a<B$, uniformly for
$P^a\le |u|P^\alpha\le P^B$ and subintervals of $[P,2P]$,
$$
\sum_{n\ \text{in the subinterval}}e(u n^\alpha)
\ll P^{1-\kappa}
\tag{2}
$$
for some $\kappa=\kappa(a,B,\alpha)>0$. To see this write $|u|P^\alpha=P^\theta$. For $\theta<3/2$ the second derivative test gives
$\ll P(P^{(\theta-2)/2}+P^{-\theta/2})$. For $\theta\ge3/2$ put $r=\lfloor\theta-1/2\rfloor\ge1$. Difference $r$ times with positive shifts at most $P^{1/(4r)}$. The second derivative of the differenced phase has size comparable to
$$
P^{-2}P^{\theta-r}\prod_{i=1}^r h_i
$$
by integrating the derivative of order $r+2$ over the shift box. Its coefficient does not vanish since $\alpha$ is nonintegral. The factor after $P^{-2}$ lies between $P^{1/2}$ and $P^{7/4}$. Thus each final sum is $\ll P^{1-1/8}$ by the second derivative test. The van der Corput differencing inequality, normalized by $P$, bounds each preceding squared normalized modulus by $O(P^{-1/(4r)})$ plus a constant times the largest next normalized modulus. This yields (2) since $r$ is bounded. The argument applies to arbitrary subintervals, extending summands by zero as necessary.

**Two prime variables.** Put $X=e^t$ and take two dyadic prime ranges $[P,2P),[Q,2Q)$ inside $[\exp(0.6X),\exp(0.8X)]$. Choose primes $p,q$ independently with masses proportional to $1/p,1/q$ in the respective ranges. For any fixed $C>0$ and $D>0$,
$$
|\mathbb E e(u(pq)^\alpha)|\ll_{C,D,\alpha} X^{-D}
\qquad(1\le |u|\le e^{CX}).
\tag{3}
$$
Each atom is $O(X/P)$ or $O(X/Q)$ by the prime number theorem. Cauchy–Schwarz and enlargement of a nonnegative sum to all integers in the first range give, with $q'$ an independent copy of $q$,
$$
|\mathbb E e(u(pq)^\alpha)|^2
\ll \frac{X}{P}
\mathbb E_{q,q'}
\left|\sum_{P\le n<2P} e(u(q^\alpha-q'^\alpha)n^\alpha)\right|.
$$
For fixed large $M$, the event $|q-q'|\le Q X^{-M}$ costs $O(X^{1-M}+X/Q)$. Otherwise $|q^\alpha-q'^\alpha|\gg_\alpha Q^\alpha X^{-M}$ and (2) applies with, for example, $a=\alpha/2$ and a sufficiently large fixed $B$. Taking $M>2D+4$ proves (3). No distribution theorem about primes in power phases is being assumed.

## 3. A successful trial at a prescribed scale

Use two prime ranges:
$$
\mathcal P_t=[\exp(t^4),\exp(X/t^2)],\qquad
\mathcal Q_t=[\exp(0.6X),\exp(0.8X)]
$$
and keep only complete dyadic blocks in the second. In each range prime presence is independent Bernoulli with means $1/p$. Replacing these by independent Poisson counts of means $1/p$ costs $O(\sum_{p\ge\exp(t^4)}p^{-2})$, summable over $t$. Conditional on a total count in either range the Poisson labels are independent reciprocal-weight draws. The respective total means are $t-6\log t+O(1)$ and $\log(4/3)+o(1)$ by Mertens.

Let $K$ be the number of present primes in $\mathcal P_t$ and write $M_S$ for products from subsets $S$ of these $K$ labels. With a summable exceptional probability, whenever $K\le 2t$ the labels are distinct and
$$
|\lambda(hM_S^\alpha+h'M_{S'}^\alpha)|\ge1
\tag{4}
$$
simultaneously for all distinct subsets $S,S'$ and integer $0<|h|,|h'|\le X^8$. Here is the verification. In the Poisson model, fix the two subsets and condition on all except a label $r$ private to one of them. Failure requires $|A r^\alpha+B|<1$ with $|A|\ge|\lambda|$. In each dyadic interval $[R,2R)$ for $r$, the possible labels lie in length $O_{\alpha,\lambda}(R^{1-\alpha})$, hence have reciprocal sum $O_{\alpha,\lambda}(R^{-\alpha}+R^{-1})$. Summing geometrically gives $O(e^{-c_\alpha t^4})$. There are only $X^{O(1)}$ tests because $K\le2t$. Repeats and the Poisson replacement have summable cost as well. Single nonempty subsets satisfy $|\lambda h M_S^\alpha|\ge1$ automatically at large $t$.

Call the prefix good if the distinct-label condition and (4) hold, and require
$$
t/2\le K\le 2t,\qquad
K\ge b^{-1}\log(1/h_t)+t^{1/5}.
\tag{5}
$$
On every such prefix the fresh range $\mathcal Q_t$ has probability bounded below by a fixed positive constant of giving a squarefree hit in (1). In fact require exactly two labels $p,q$ there. This event has probability bounded below in the Poisson model. Conditional on their dyadic blocks these are the independent variables of (3). Every candidate
$$
d=pq M_S,\qquad S\ne\varnothing,
$$
lies in the desired band, since $1.2X\le\log d\le1.6X+2X/t<eX$. Its Fourier tests and all joint two-subset tests have coefficients bounded above in modulus by $\exp(C_{\lambda,\alpha}X)$, since $M_S\le \exp(2X/t)$. Tests with nonzero harmonics through $X^8$ thus satisfy (3), by (4) and the single-subset bound.

For clarity, center a periodic tent of radius $w=h_t/4$ inside $I_t$, of height one, zero outside its support. Its mean is $w$, its Fourier coefficients have absolute sum one, and the tail past $X^8$ has absolute sum $O(1/(w X^8))$ by the squared-sinc formula. Here $w\ge X^{-2}$ by (5). Writing $F_S$ for its value at $\lambda d^\alpha$, (3) gives uniformly
$$
\mathbb E F_S=w+O(X^{-6}),\qquad
\mathbb E F_S F_{S'}=w^2+O(X^{-6})\quad(S\ne S').
$$
Since $F_S^2\le F_S$, the relative variance of $\sum_{S\ne\varnothing}F_S$ is
$O((2^K w)^{-1}+X^{-6}/w^2)=o(1)$ by (5). Hence a hit occurs with conditional probability tending to one given the two draws. The cost of repeats and Poisson replacement in this fresh range is $o(1)$, independently of the fixed prefix. The resulting hit is squarefree.

For $h_t\gg e^{-bt}$ the prefix conditions have probability bounded below, even at equality: the Poisson central limit theorem gives probability bounded below for $t+\sqrt t\le K\le2t$, and exceptional costs tend to zero. Choose any sufficiently fast increasing subsequence of integers $t$ so that each new $\mathcal P_t$ begins above the previous $\mathcal Q_t$. These trials are independent. By Borel–Cantelli there are infinitely many squarefree hits almost surely. This proves sufficiency including equality.

## 4. A weighted dyadic estimate for the converse

Uniformly over intervals $I$ on the circle of length $h$, there exist constants $\kappa_1>0,C_1>0$ such that for all large $D$,
$$
\sum_{\substack{D\le d<2D\\\{\lambda d^\alpha\}\in I}}
2^{-\Omega(d)}
\ll_{\lambda,\alpha}
D(h+D^{-\kappa_1})
\frac{(\log\log D)^{C_1}}{\sqrt{\log D}}.
\tag{6}
$$
Here $\Omega$ counts prime factors with multiplicity. First, for $r\le D^{1/10}$ the count of hits among multiples of $r$ is
$$
\frac{hD}{r}+O\left(\frac{D^{1-\kappa_2}}{r}\right)
$$
for some fixed $\kappa_2>0$. Apply Erdős–Turán up to $\lfloor D\rfloor$ and (2) with $P=D/r$ and $u=\lambda l r^\alpha$, $1\le l\le D$. The size parameter is $|\lambda|lD^\alpha$, in a fixed range of powers of $P$ bounded away from exponent zero. The floor and harmonic-sum losses are absorbed by decreasing $\kappa_2$.

Put $J=2\lceil 50\log\log D\rceil$ and $z=D^{1/(10J)}$. Majorize $2^{-\Omega(d)}$ by
$\prod_{p\le z}(1-\tfrac12 1_{p\mid d})$ expanded through the even order $J$ by Bonferroni (independently retain each eligible prime with probability $1/2$). All squarefree moduli involved are $\le D^{1/10}$. The density sum, replacing divisibility by $r$ with $1/r$, is at most
$$
\prod_{p\le z}(1-1/(2p))+
\frac{(\tfrac12\sum_{p\le z}1/p)^{J+1}}{(J+1)!}
\ll \sqrt{\frac{\log\log D}{\log D}}
$$
by Mertens and Stirling. The absolute total error from the preceding multiple counts is $\ll D^{1-\kappa_2}\sum_{r\le D^{1/10}}1/r$. This proves (6) after decreasing the saving exponent.

## 5. Exclusion above the threshold

Let $B_t=\sum_{p\le\exp(e^{t+1})} V_p$. Almost surely $B_t/t\to1$. Indeed $\sum_p(V_p-1_{V_p>0})$ has finite expectation, and the remaining Bernoulli counts have mean $t+O(1)$ and exponential fixed-relative-deviation bounds, so apply Borel–Cantelli.

For any real $k$, the probability of a hit in (1) at time $t$ with $B_t\le k$ is at most
$$
2^k\mathbb E[2^{-B_t}]
\sum_{\substack{X\le\log d<eX\\\{\lambda d^\alpha\}\in I_t}}
\frac{2^{-\Omega(d)}}d .
\tag{7}
$$
Indeed presence of $d$ costs $1/d$, and by the memoryless property of the geometric laws the conditional $B_t$ has distribution $\Omega(d)+B_t'$ for a copy $B_t'$. This covers arbitrary prime powers. Also
$$
\mathbb E[2^{-B_t}]
=\prod_{p\le\exp(e^{t+1})}\frac{1-1/p}{1-1/(2p)}
\ll X^{-1/2}.
$$
There are $O(X)$ dyadic intervals intersecting the band. Using (6) on each, (7) is
$$
\ll 2^k t^{C_1}(h_t+e^{-cX})
\tag{8}
$$
for some constant $c>0$. If $h_t\ll e^{-\delta t}$ with $\delta>b$, choose $\epsilon>0$ with $b(1+\epsilon)<\delta$ and take $k=(1+\epsilon)t$. The bound is summable. Almost surely the count threshold holds eventually, so only finitely many hits occur. This proves necessity and completes the power-block theorem.

## 6. Optional extension: a packing test for arbitrary moving targets

This section uses only the probabilistic boundary lemma, §1 of the companion [*A packing criterion for regular short blocks of divisors*](../r370-block-behrend-endpoint/PACKING.md). The earlier argument for $\mathcal B_\beta$ is independent of it. Return to (1) with arbitrary prescribed intervals and lengths $0<h_t\le1$. Set
$$
a_t=b^{-1}\log(1/h_t),\qquad z_t=\max\{1,(a_t-t)/\sqrt t\}.
$$
Within each integer range $2^m\le t<2^{m+1}$ discard $z_t>t^{1/12}$. Repeatedly retain an index with least remaining $z_t$ (smallest index breaks ties), removing it and all remaining $j$ with $|\log j-\log t|\le z_t^{-2}$. Write $J_m$ for the retained indices.

**Moving-target criterion.** The set (1) is Behrend if and only if
$$
\sum_m\sum_{t\in J_m}\frac{e^{-z_t^2/2}}{z_t}=\infty .
\tag{9}
$$
Again squarefree members suffice for the positive direction.

By the cited lemma, for a rate-one Poisson process $S$ the probability that $S(t)\ge a_t$ infinitely often is one in the divergent case and zero in the convergent case. The same answer holds with $a_t$ replaced by $a_t\pm t^{1/4}$, with the series for the original boundary. To apply it, couple all prime presence indicators with independent Poisson counts of means $1/p$. The discrepancies are almost surely finite by summability of $O(p^{-2})$. These Poisson counts can be realized as the increments of $S$ over consecutive intervals of lengths $1/p$ in prime order. Mertens gives time $t+O(1)$ up to $\exp(e^{t+1})$, time $t-2\log t+O(1)$ up to the top of $\mathcal P_t$, and time $4\log t+O(1)$ at its bottom. Poisson tails and Borel–Cantelli imply almost surely
$$
B_t=S(t)+O((\log t)^2),\qquad K_t=S(t)+O((\log t)^2),
$$
where $K_t$ is the prefix count in §3; repeated prime powers have a finite total excess almost surely as in §5. Also $K_t/t\to1$.

If (9) converges, eventually $B_t\le k_t=\min(2t,a_t-t^{1/5})$ almost surely. Estimate (8) at $k_t$ is summable, proving the negative result.

If (9) diverges, (5) holds infinitely often almost surely, and by (4) the good-prefix condition fails on such times only finitely often almost surely. Expose primes in increasing order. Each opportunity is determined before exposing $\mathcal Q_t$, and these fresh ranges are disjoint and ordered. Conditional on all preceding information the chance of success at an opportunity is bounded below by the same fixed positive constant from §3. This is enough even though future prefixes may use earlier trials: from any deterministic starting time, the probability that there are at least $j$ opportunities and their first $j$ all fail is at most $(1-c_0)^j$, by conditioning before the $j$th fresh range and inducting, where $c_0>0$ is the uniform success bound. Thus almost surely there are successes after every starting time. This proves (9).
