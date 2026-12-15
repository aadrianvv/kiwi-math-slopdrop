# A universal Behrend threshold for irrational rotations

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## 1. The question and the distinction from normal order

In [G. Tenenbaum, *Uniform distribution on divisors and Behrend sequences*, L'Enseignement Mathématique 42 (1996), 153–197, p. 22 of the author PDF, Corollary 9 and following paragraph](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=22), the set in the question is
$$
\mathcal W(\theta,\rho)=
\{d\ge2:\{\theta d\}\le(\log d)^{-\rho}\},
$$
where braces denote the **fractional part**. The paper proposes that the supremal common Behrend exponent $\rho^*(\gamma)$ on its Diophantine class $E(\gamma)$ equals $\log2$ once $\gamma$ is sufficiently large. The paper already gives the upper obstruction for $\theta\in E(2)$, and [Kerner–Tenenbaum 2004, Theorems 1.1, 2.1 and Corollary 1.2](https://tenenb.perso.math.cnrs.fr/PPP/min%7C%7Ctheta_d%7C%7C.pdf#page=3) gives related normal-order and Behrend results for the two-sided distance with restrictions on approximation.

**Theorem.** For every irrational $\theta$ and every real $\rho$,
$$
\boxed{\quad\mathcal W(\theta,\rho)\text{ is Behrend }
\ \Longleftrightarrow\ \rho\le b:=\log2.\quad}
$$
Thus $\rho^*(\gamma)=b$ for every $\gamma>0$, and it is attained. The same statement holds replacing the fractional part by distance to the nearest integer, or multiplying the threshold by any positive constant. Squarefree members suffice in every positive case.

There is no restriction on the speed of growth of the convergents. In contrast to a normal order along all initial intervals of integers, the Behrend property can be established using only a sparse sequence of favorable scales. In §4 we use a longer stretch of such scales for a further upper-class refinement.

As usual, in the model of independent geometric valuations $\Pr(V_p\ge a)=p^{-a}$, call $d$ present if all $v_p(d)\le V_p$. By Davenport–Erdős (e.g. [Tenenbaum, *On block Behrend sequences*, p. 1](https://tenenb.perso.math.cnrs.fr/PPP/BlockBehrend.pdf#page=1)), a set of integers exceeding one is Behrend exactly when almost surely some member is present, by finite approximation and the Chinese remainder theorem. Equivalently infinitely many are present almost surely: if there is a positive probability of only finitely many, some tail can be avoided with positive probability. Forcing the finitely many primes of the omitted initial segment to have valuation zero can only increase this avoidance probability by independence and monotonicity, so the whole set is not Behrend.

## 2. Favorable scales

Use integer times $t$ and put $X=e^t$. Consider a one-sided interval $(0,h_t]$, $0<h_t\le1/4$, for the fractional part of $\theta d$ on $X\le\log d<eX$. A time is favorable if the last convergent denominator $q$ of $\theta$ up to $\exp(X/t^6)$ satisfies $q>X^{100}$. For every sufficiently large convergent denominator $Q$, **all** integer times in
$$
2\log\log Q\le t\le\sqrt{\log Q}
\tag{1}
$$
are favorable: $X/t^6\ge\log Q$ and $100t<\log Q$ there. Thus every irrational has arbitrarily large favorable times.

Use a prefix of primes in $[\exp(t^3),\exp(X/t^8)]$ and keep the full dyadic blocks in the pivot range $[\exp(1.1X),\exp(1.2X)]$. Their reciprocal prime masses are $t-11\log t+O(1)$ and $\log(1.2/1.1)+o(1)$. At a given time the independent Bernoulli prime presence indicators can be replaced by independent Poisson counts of means $1/p$ at cost $O(\sum_{p\ge\exp(t^3)}p^{-2})$, summable over $t$. Conditional on counts, labels in a range are independent reciprocal-weight samples. Write $K$ for the prefix count and use
$$
t/2\le K\le2t,\qquad
K\ge b^{-1}\log(1/h_t)+t^{1/5}.
\tag{2}
$$
Conditional on such a count and exactly one pivot $P$, form $d=P M_S$ for all nonempty products $M_S$ of subsets of the prefix labels. They are all in the desired band because $\log M_S\le2X/t^7$. In the original model these products are squarefree.

For completeness we explain the precise application of the large-denominator estimate (7) in §4 of the [criterion companion](../r315-kerner-tenenbaum-criterion/PROOF.md). That estimate holds with this single prefix range and the larger pivot blocks as well: the product of any $k\le K$ labels has atoms at most $k!(t-11\log t+O(1))^{-k}/m\le X^3/m$ at $m$. Every nonempty private product is at least $\exp(t^3)$, all products are at most $\exp(2X/t^7)$, and in any pivot block $[W,2W)$ each pivot prime has mass $O(X/W)$ while $q/W$ is smaller than every fixed negative power of $X$. These are exactly the bounds used in (7)–(8) there. Thus
$$
\big|\mathbb E e(\theta P L)\big|\ll X^{-15},\quad e(u)=\exp(2\pi i u),
$$
for $L=jM_S$ or $jM_S+j'M_{S'}$ with distinct nonempty subsets and all indicated harmonics nonzero and bounded by $X^8$. The expectation is over **both** prefix labels and pivot given the counts, not for every fixed prefix.

Apply the tent of radius $w=h_t/4$ centered at $h_t/2$. Its Fourier coefficients have absolute sum one and tail $O(1/(wX^8))$ past $X^8$. Since $w\ge X^{-2}$ by (2), its expectation at a single product is $w+O(X^{-6})$ and the expectation for two distinct products is $w^2+O(X^{-6})$ for the product of the two tents. The square of each tent is bounded by the tent. Thus the relative variance of the sum and hence the failure probability is
$$
O((2^K w)^{-1}+X^{-6}/w^2)
\ll 2^{-t^{1/5}}+X^{-2}.
\tag{3}
$$
These errors are summable. In particular in the actual presence model the probability of (2), exactly one pivot, and failure at a favorable time is summable, without needing a uniform estimate after freezing the prefix.

If $h_t\gg e^{-bt}$, the Poisson central limit theorem gives probability bounded below for $t+\sqrt t\le K\le2t$, implying (2). Exactly one pivot has independent probability bounded below. Choose a subsequence of favorable times with disjoint full trial ranges, possible by (1). Independent trials and Borel–Cantelli give infinitely many successful hits almost surely. Taking $h_t$ a small constant times $e^{-bt}$ proves the positive direction for all $\rho\le b$.

## 3. Exclusion at narrow widths

Use now the two-sided targets $\|\theta d\|\le h_t$, so the conclusion applies also to the one-sided targets. Let $B_t=\sum_{p\le\exp(eX)} V_p$. Almost surely $B_t/t\to1$, by the exponential relative-deviation bounds for the sum of independent prime presence indicators with mean $t+O(1)$ and the finite expected total number of repeated factors.

Use dyadic intervals $[D,2D)$ meeting the band in §2. Delete, in each interval, multiples of the last convergent denominator $v$ up to $D^{4/5}$. Almost surely this does not delete any present integer in the sufficiently late bands: the $v$ tend to infinity and the sum of reciprocal convergent denominators converges, so only finitely many denominators are present. For the remaining targets $\mathcal D$ in the band, the probability of a hit with $B_t\le k$ is at most
$$
2^k\mathbb E[2^{-B_t}]\sum_{d\in\mathcal D}\frac{2^{-\Omega(d)}}d
\ll 2^k t^2(h_t+e^{-cX}).
\tag{4}
$$
Indeed, presence of $d$ costs $1/d$ and shifts the conditional law of $B_t$ up by $\Omega(d)$ by geometric memorylessness. Mertens gives
$\mathbb E[2^{-B_t}]=\prod_{p\le\exp(eX)}(1-1/p)/(1-1/(2p))\ll X^{-1/2}$.
For the sum use the weighted bound (6) of §1 of the criterion companion with ambient size $\lceil\exp(eX)\rceil$. Each of $O(X)$ dyadic intervals costs $O(t^2(h_t+e^{-cX})/\sqrt X)$.

For $\rho>b$ take $h_t=C e^{-\rho t}$ and $k=(1+\epsilon)t$ with $(1+\epsilon)b<\rho$. The bound (4) is summable, and the count restriction holds eventually almost surely. This proves the negative direction and completes the main theorem.

## 4. Optional refinement beyond the iterated-logarithm scale

Let $t=\lfloor\log\log d\rfloor$, and consider only sufficiently large $d$. For every fixed irrational $\theta$, and either one-sided fractional part or two-sided distance, replace the threshold in the theorem by
$$
h_t=\exp\!\left\{-bt-b\sqrt{t\left(2\log\log t+
 c\log\log\log t\right)}\right\}.
$$
Then the Behrend property holds **if and only if $c\le3$**. We invoke just the probabilistic boundary lemma in §1 of the [packing-criterion companion on regular short blocks of divisors](../r370-block-behrend-endpoint/PACKING.md). This is an upper-class test, not merely the ordinary law of the iterated logarithm.

Here are details for restricting the test to the favorable times. Couple all prime indicators with independent Poisson counts of means $1/p$, with only finitely many discrepancies almost surely. Realize the counts as consecutive increments of a rate-one Poisson process $S$, in prime order. Mertens and Poisson tail estimates give almost surely
$$
B_t=S(t)+O((\log t)^2),\qquad
K_t=S(t)+O((\log t)^2),
$$
where $K_t$ is the prefix count from §2. In fact the cumulative times of the upper and lower prefix cuts are $t-8\log t+O(1)$ and $3\log t+O(1)$, and that of the full band cutoff is $t+O(1)$; increments over these $O(\log t)$ differences exceed $(\log t)^2$ with summable probabilities. Extra prime powers are almost surely finite in total.

Write $a_t=b^{-1}\log(1/h_t)$ and $z_t=(a_t-t)/\sqrt t$. The cited lemma tests crossings of $a_t$ by $S(t)$ and allows perturbations $\pm t^{1/4}$ without changing the outcome. Within each dyadic block $2^m\le t<2^{m+1}$, its packing keeps a point of smallest remaining $z_t$ and removes indices within $1/z_t^2$ in log time, iterating. The contribution is the sum of $e^{-z_t^2/2}/z_t$ over kept points. On a whole sufficiently large block, $z_t^2=2\log m+c\log\log m+O(1)$ uniformly. Thus there are $\asymp\log m$ kept points by separation and covering in log time (mesh $O(2^{-m})$), and the block contribution is
$$
\asymp \frac{1}{m(\log m)^{(c-1)/2}} .
$$
For $c>3$ the series converges, so eventually $B_t\le\min(2t,a_t-t^{1/5})$ almost surely. Apply (4), which is summable with this count restriction.

For $c\le3$ even the whole dyadic blocks contained in the favorable stretches (1) give a divergent series. Indeed each sufficiently large $Q$ contributes all block indices from $\lceil\log_2(2\log\log Q)\rceil$ to $\lfloor \tfrac12\log_2(\log Q)\rfloor-1$, where $\log_2$ here means base two. Even for $c=3$ the sum of $1/(m\log m)$ over that range tends to infinity; no disjointness of the stretches is required. To restrict the lemma to those blocks, set the threshold elsewhere to $t^2$ so those indices are discarded in the test and cannot contribute infinitely many crossings. Almost surely $S(t)\ge a_t+t^{1/4}$ infinitely often along favorable times, so (2) holds infinitely often there.

At these opportunities the event of exactly one pivot has conditional probability bounded below: expose primes in increasing order, determining (2) before the pivot range, and note that the pivot ranges are disjoint and ordered. The probability of at least $j$ opportunities after any chosen starting time but no single-pivot event in the first $j$ is at most $(1-c_0)^j$ for some $c_0>0$, by induction conditioning just before the $j$th pivot range. Thus there are infinitely many such events. The unconditional summable bound (3) then leaves infinitely many successes almost surely.
