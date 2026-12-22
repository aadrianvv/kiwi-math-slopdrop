# Complete convergence and the last deviation of the Galton–Watson growth ratio

Research manuscript, 18 December 2026. Independently checked within the project. The first assertion answers Athreya–Vidyashankar's Remark 2. The sharper assertion characterizes all positive moments of the last-deviation time.

Let $(Z_n)_{n\ge0}$ be a single-type Galton–Watson process starting with a fixed $Z_0=z_0\ge1$. Its offspring $X$ is nonnegative integer-valued with $1<m=\mathbb E X<\infty$. Extinction is allowed. For $\epsilon>0$ let
$$
D_n=\{Z_n>0,\ |Z_{n+1}/Z_n-m|>\epsilon\},
\qquad T=\sup\big(\{n+1:D_n\}\cup\{0\}\big).
$$

**Theorem.** For every $\epsilon>0$, $\sum_{n\ge0}\mathbb P(D_n)<\infty$ under just $\mathbb E X<\infty$ and $m>1$. For every $r>0$, the following are equivalent:
$$
\mathbb E[X(\log(e+X))^r]<\infty,\qquad
\sum_{n\ge0}(n+1)^r\mathbb P(D_n)<\infty,\qquad
\mathbb E T^r<\infty.
\tag{1}
$$
All these finiteness conclusions and the equivalence hold as well when the probabilities and expectations involving the process are conditioned on nonextinction. The statement concerns the actual random generation sizes, without assuming regular variation of the offspring tail.

**Exact prior.** K. B. Athreya and A. N. Vidyashankar, [*Large Deviation Results for Branching Processes*](https://doi.org/10.1007/978-1-4615-7909-0_2), Springer 1993, pp. 7–12, [author manuscript §2, Remark 2, pp. 8–9 of the manuscript](https://static1.squarespace.com/static/5a11ce5b6f4ca3591b471bf2/t/5f53ee866993cf0a0fa5c5f0/1599336071035/Large%2Bdeviation%2Bresults%2Bfor%2Bbranching%2Bprocesses_AV.pdf#page=5), prove complete convergence with a second offspring moment and ask whether finite mean $m>1$ suffices when extinction is impossible, for sets separated from zero. The conjecture in the scan omits the outer summation after displaying it; the explicitly defined complete-convergence series is the object of the remark. They cite Asmussen–Kurtz, [*Necessary and sufficient conditions for complete convergence in the law of large numbers*](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1977/preprint_1977_-_no_9_asmussen__s_ren__knrtz__thomas_g_-_necessary_and_sufficient_conditions_for_complete---.pdf), Ann. Probab. 8 (1980), 176–182. Its Introduction and Example analyze fixed paths of sample sizes; applied pathwise to a realized branching trajectory this does not by itself prove integrability of the random sum of the one-step probabilities. Athreya's [1994 sequel](https://doi.org/10.1214/aoap/1177004971) treats geometric or faster large-deviation rates under stronger moments. The accessible abstract of Athreya–Vidyashankar's [1997 sequel](https://doi.org/10.1007/978-1-4612-1862-3_1) describes the multitype supercritical and single-type critical settings. Ney–Vidyashankar's [2004 work](https://arxiv.org/abs/math/0407059) studies local limits and conditional large-deviation rates of the ratio, and Hui He [2016](https://arxiv.org/abs/1502.01433) treats precise rates for sums at Galton–Watson generation sizes under tail hypotheses. The recent same-author [controlled branching preprint](https://arxiv.org/abs/2609.23696) concerns large deviations/harmonic-moment profiles, not complete convergence or last-time moments. [Kuelbs–Vidyashankar, Theorem 2(b) and Lemma 5](https://mason.gmu.edu/~avidyash/Submitted_Memoirs-05-10-2008_changes.pdf#page=7) prove multigeneration complete convergence under a stronger logarithmic moment and window summability; their single-generation specialization does not give the bare finite-mean result or the sharp last-time equivalence. A targeted search found no exact match to (1).

## 1. A growth bin has uniformly bounded expected occupation

Fix $1<a<m$. Choose a finite cutoff $L$ with $\mathbb E(X\wedge L)>a$. Conditional on $Z_n=z>0$, the next generation is the sum of $z$ fresh copies of $X$. Hoeffding's inequality for the cutoff variables gives
$$
\mathbb P(Z_{n+1}<a z\mid Z_n=z)\le e^{-c z}
$$
for some $c>0$. Thus from any deterministic $z$ the probability there is a first step failing this multiplicative lower bound is at most $\sum_{\ell\ge0} e^{-c a^\ell z}$, which tends to zero as $z\to\infty$. Use a conditional union bound only up to the first such step, so all sizes before it really are at least $a^\ell z$. In particular for every $z$ above some $K$, the probability of multiplying by at least $a$ forever is at least $1/2$.

Fix $B>1$ and write $I_k=[B^k,B^{k+1})$, $k\ge0$, for population bins. Pick an integer $h$ such that $a^h>B$. At a visit to $I_k$ with $B^k\ge K$, with conditional probability at least $1/2$ all later factors are at least $a$, so there are no further visits at or after $h$ additional steps. Define spaced visit times recursively as the first visit and the first next visit at least $h$ steps later, whenever present. At each such time the conditional chance of another spaced visit is at most $1/2$ by the strong Markov property. The expected number of spaced visits is at most $2$, and all visits are covered by the $h$-step intervals starting there. Consequently
$$
\mathbb E_{z_0}\sum_{n\ge0}\mathbf1_{\{Z_n\in I_k\}}\le 2h
\quad (B^k\ge K),
\tag{2}
$$
uniformly in $k$ and the deterministic initial population. This does not require a nondecreasing population.

We will also use an elementary small-positive-population bound: for some $\delta>0$, $C<\infty$, and $0<\theta<1$,
$$
\mathbb P_{z_0}(0<Z_n\le e^{\delta n})\le C\theta^n .
\tag{3}
$$
Write $f$ for the offspring p.g.f., $f^{\circ n}$ for its iterates, and $q<1$ for its extinction fixed point. For $s_n=\exp(-e^{-\delta n})$ the left side of (3) is bounded by $e[(f^{\circ n}(s_n))^{z_0}-(f^{\circ n}(0))^{z_0}]$. Since $f'(1-)=m>1$, there is $s_*<1$ with $q<s_*$ and $1-f(s)\ge a(1-s)$ whenever $s\ge s_*$. Choose $0<\delta<(\log a)/3$. Starting at $s_n$, the iterates reach $[0,s_*]$ in at most $n/2$ steps for all sufficiently large $n$: otherwise the amplified deficit $a^{\lfloor n/2\rfloor}(1-s_n)$ would exceed $1$. From that interval all iterates enter a fixed closed neighborhood of $q$ in finitely many further steps, uniformly, by monotonicity and convergence of the iterates at the endpoints. On this neighborhood the p.g.f. is a contraction, since $f'(q)<1$ for a nontrivial supercritical offspring law (use a one-sided neighborhood for $q=0$). Apply this to the upper and lower iterates. Raising to the fixed power $z_0$ is Lipschitz on $[0,1]$, yielding (3).

## 2. Upper summability under the logarithmic moment

Let $G_\epsilon(z)=\mathbb P(|z^{-1}\sum_{j=1}^z X_j-m|>\epsilon)$ for independent offspring copies. On $z\in I_k$, for all sufficiently large $k$, truncate each summand at level $B^k$ by replacing values larger than $B^k$ by zero. Their mean is within $\epsilon/2$ of $m$ by integrability. Union bound for a replaced value and Chebyshev for the truncated sum give
$$
\sup_{z\in I_k\cap\mathbb N}G_\epsilon(z)
 \le B^{k+1}\mathbb P(X>B^k)+C_\epsilon B^{-k}\mathbb E[X^2;\ X\le B^k]=:b_k .
\tag{4}
$$
In particular for $r\ge0$,
$$
\sum_{k\ge0}(k+1)^r b_k<\infty
\quad\text{if}\quad\mathbb E[X(\log(e+X))^r]<\infty .
\tag{5}
$$
The first term is integrated using $\sum_{B^k<x}(k+1)^r B^k\lesssim x(\log(e+x))^r$. For the second term use $\sum_{B^k\ge x}(k+1)^r B^{-k}\lesssim x^{-1}(\log(e+x))^r$ for $x\ge1$; the $X=0$ contribution vanishes. Both geometric sums are dominated up to constants by their end terms.

Now use the branching property at time $n$. The portion $0<Z_n\le e^{\delta n}$ is summable with every polynomial time weight by (3). On its complement, if $Z_n\in I_k$, then $n\le (\log B)(k+1)/\delta$, so $(n+1)^r\le C_r(k+1)^r$. Apply (2) and (4) and sum over bins. Only a bounded number of times can contribute here from the finitely many small bins not covered by the estimates. The result is weighted summability as in (1), including the case $r=0$ requiring only a first moment. In particular $T<\infty$ almost surely, and on nonextinction $Z_{n+1}/Z_n\to m$ almost surely by the first Borel–Cantelli lemma applied to a countable sequence of deviation thresholds. Also, for $r>0$, $T^r\le\sum_n (n+1)^r\mathbf1_{D_n}$.

## 3. Matching necessity and a uniform probability of no more deviations

Let $D_n^+=\{Z_n>0,\ Z_{n+1}/Z_n>m+\epsilon\}$. For $z$ large, one offspring larger than $(m+\epsilon)z$ is sufficient, so
$$
\mathbb P(D_n^+\mid Z_n=z)
 \ge 1-(1-\mathbb P(X>(m+\epsilon)z))^z
 \ge c_\epsilon z\,\mathbb P(X>(m+\epsilon)z).
\tag{6}
$$
Here $z\mathbb P(X>Cz)\to0$ by finite mean.

On nonextinction, the ratio limit in §2 implies that eventually every step multiplies by a factor in some deterministic interval $[a_0,b_0]\subset(1,\infty)$ with $a_0<m<b_0$. Choose $B>b_0$. On each such realization every sufficiently large bin $I_k$ is visited: at the first crossing of $B^k$ from below after the large-time phase begins, the new size is less than $b_0 B^k<B^{k+1}$. These crossings have distinct times, and the crossing time $n$ is bounded above and below by positive constant multiples of $k$ for all sufficiently large $k$ on that trajectory, by the exponential growth bounds from the ratios. Thus if $\mathbb E[X(\log(e+X))^r]=\infty$, the nonnegative random series
$$
\sum_{n:\ Z_n\ge K_0}(n+1)^r Z_n\,\mathbb P(X>(m+\epsilon)Z_n)
$$
is infinite on the nonextinction event for each fixed $K_0$. Its terms at the crossings dominate a constant times the divergent sequence $(k+1)^r B^k\mathbb P(X>(m+\epsilon)B^{k+1})$. The divergence is exactly the geometric tail integration test (the same end-term comparison as in (5), with a fixed threshold multiple). This uses a pathwise lower bound only for the random conditional-probability sum, not for realized deviations. Since survival has positive probability, Tonelli and (6) show $\sum_n(n+1)^r\mathbb P(D_n^+,Z_n\ge K_0)=\infty$ for $K_0$ sufficiently large.

To transfer the lower bound to the last-deviation time, set $\epsilon_0=\min\{\epsilon,(m-1)/2\}$. Starting at $z$, before the first $\epsilon_0$-deviation all updates multiply by at least $m-\epsilon_0>1$. In each bin there can be only a bounded number of such observation times, including the observation immediately before the first failure, as long as the starting population is positive. Thus the probability, from $z\in I_\ell$, of any $\epsilon_0$-deviation is at most a constant times $\sum_{k\ge\ell}\sup_{x\in I_k\cap\mathbb N}G_{\epsilon_0}(x)$: expose trials only while no previous failure has occurred, sum their conditional probabilities, and use the pathwise visit bound before the failure. By (4)–(5) for $r=0$, this tends to zero uniformly as $z\to\infty$. In particular from every $z\ge K_0$ there is probability at least $1/2$ of no further $\epsilon$-deviation, for large enough $K_0$.

On $D_n^+$ with $Z_n\ge K_0$, $Z_{n+1}\ge Z_n$. Conditional on the history up to generation $n+1$, the just-established uniform probability of no further deviations gives
$$
\mathbb P(T=n+1)\ge\tfrac12\mathbb P(D_n^+,Z_n\ge K_0).
$$
The weighted divergence already proved gives $\mathbb E T^r=\infty$. This completes (1).

Lastly, extinction contributes only an exponentially summable error. Indeed
$$
\mathbb P(\mathrm{extinction},Z_n>0)
 =\mathbb E[q^{Z_n}; Z_n>0]
 =q^{z_0}-(f^{\circ n}(0))^{z_0}=O(\theta_1^n)
$$
for some $\theta_1<1$, by contraction near $q$; if $q=0$ the contribution is zero. This bounds all deviation events on extinction and their weighted sums, including the contribution to $\mathbb E T^r$. Dividing by the positive nonextinction probability therefore preserves every conclusion.
