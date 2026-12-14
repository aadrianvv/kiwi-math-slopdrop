# The log-divisor discrepancy exponent is positive: the sharp value in Tenenbaum's conjecture at one

Research draft, 14 December 2026. Proposed proof, pending independent review.

## 1. Result

Let $\tau(n)$ and $\omega(n)$ denote the number of positive divisors and of distinct prime factors. For fixed $\lambda\ne0$ put
$$
\Delta_\lambda(n)=\sup_{0\le u\le v\le1}
 \left|\#\{d\mid n:\ u<\{\lambda\log d\}\le v\}-(v-u)\tau(n)\right|.
$$
In [*Uniform distribution on divisors and Behrend sequences*, L'Enseignement Mathématique 42 (1996), 153–197, author's PDF p. 13, conjecture after (2.19)](https://tenenb.perso.math.cnrs.fr/PPP/Udd%2BBehrend.pdf#page=13), Tenenbaum asks especially about $\lambda=1$. His proposed exponent $\ell(\alpha)$ for the discrepancy of $(\log d)^\alpha$ on a sequence of logarithmic density one is $\max\{0,1-\alpha/(1-\log 2)\}$, hence $\ell(1)=0$. The preceding paragraph records the upper exponent $\log(4/\pi)/\log 2$ proved in his §5.

**Theorem.** For every fixed real $\lambda\ne0$, with $n$ uniform on $[1,N]\cap\mathbb N$, $X=\log N$, $t=\log X$ and $a=\log(4/\pi)$, we have
$$
\Pr\!\left(\left|\log\Delta_\lambda(n)-a\,\omega(n)\right|
 \le C_\lambda\log t\right)\longrightarrow1.
\tag{1}
$$
In particular in natural density, hence also logarithmic density,
$$
\Delta_\lambda(n)=\tau(n)^{\log(4/\pi)/\log 2+o(1)}.
$$
Thus the conjecture is false, and at $\alpha=1$ the existing upper exponent is exact:
$$
\boxed{\ell(1)=\log(4/\pi)/\log 2=0.34850\ldots .}
$$
We do not determine $\ell(\alpha)$ at other powers. By Erdős–Kac, (1) also gives
$$
\frac{\log\Delta_\lambda(n)-at}{a\sqrt t}\ \xrightarrow{d}\ \mathcal N(0,1).
$$
Here we have used $\log\tau(n)=(\log2)\omega(n)+O_{\mathbb P}(1)$, since the expected count of repeated prime factors is bounded by $\sum_p\sum_{j\ge2}p^{-j}$.

The lower bound is the main point. A typical fixed frequency misses the true exponent. We use many frequencies and look in a short window under a change of measure weighted by the Fourier magnitude.

## 2. Fourier reduction

Write $e(x)=\exp(2\pi i x)$ and set
$$
S_h=\sum_{d\mid n}e(h\lambda\log d)
=\prod_{p^v\parallel n}\sum_{j=0}^v e(jh\lambda\log p).
$$
For all integers $h,H\ge1$,
$$
\frac{|S_h|}{2\pi h}\le\Delta_\lambda(n)
 \ll \frac{\tau(n)}H+\sum_{j=1}^H \frac{|S_j|}{j}.
\tag{2}
$$
For the left inequality integrate by parts using the signed measure of the points minus $\tau(n)$ times Haar measure and the primitive given by its mass on $(x,1]$. This includes any atom at zero via total mass zero (equivalently use $e(hy)-1=\int_0^y 2\pi ih\,e(hx)\,dx$). The right inequality is Erdős–Turán on circular intervals, allowing arbitrary endpoint conventions by limits.

Put
$$
M=4/\pi,\qquad g(x)=\frac{2|\cos(\pi x)|}{M}.
$$
For a prime occurring once the local magnitude is $M g(h\lambda\log p)$, and $\int_0^1g=1$. The mean of $\log g$ under the probability density $g$ is
$$
I=\int_0^1g\log g=\log\pi-1>0 .
\tag{3}
$$
Indeed substitution $u=\sin(\pi x)$ on $[0,1/2]$ gives $\log(\pi/2)+\tfrac12\int_0^1\log(1-u^2)\,du$. The variance under that density is strictly positive and the absolute third moment finite.

We use Mertens' estimates and the classical prime number theorem with error $O(y\exp(-c\sqrt{\log y}))$. For any specified prime range up to $N$ the count of prime divisors of $n$ has mean equal to its reciprocal prime sum up to $O(\pi(N)/N)$ and variance at most that sum plus $O(1)$, by $\Pr(pq\mid n)\le1/(pq)$ for distinct primes.

## 3. Upper bound in natural density

Take $Y=\exp(t^4)$, $R=\exp(X/t^4)$ and let $k$ count primes dividing $n$ in $(Y,R]$. With probability tending to one, all these primes occur once, $k\le2t$, and the other prime powers together contribute at most $C\log t$ factors with multiplicity. Indeed their distinct-prime mean is $8\log t+O(1)$, so use the variance bound and the bounded expectation for repeats. Thus
$$
|S_h|\le t^C M^{\omega(n)}
\prod_{\substack{Y<p\le R\\p\mid n}}g(h\lambda\log p)
\tag{4}
$$
on this event, increasing the absolute $C$ if needed.

The indicated prime set can be replaced in probability estimates at total variation cost $o(1)$ by independent Poisson counts of means $1/p$. For a direct proof compare first with independent Bernoulli variables of means $1/p$. Write $L=\sum_{Y<p\le R}1/p\sim t$. Both laws give $o(1)$ probability of count above $10t$ by the factorial-moment bound $L^l/l!$ at $l=\lceil10t\rceil$. For any prescribed set of $l\le10t$ primes expand the exclusions of remaining primes by Bonferroni through $J=2\lceil50t\rceil$ terms of positive degrees. Summed over such sets of size $l$, the remainders of the two laws total at most $2L^{l+J+1}/(l!(J+1)!)$. The differing floor terms cost at most $\sum_{j=0}^J R^{l+j}/N$. Both errors summed over $l$ are $o(1)$. The Poisson replacement costs $O(\sum_{p>Y}p^{-2})$.

Conditional on total $k$, use independent prime labels of probabilities $1/(pL)$. Uniformly for $1\le h\le X^2$,
$$
\frac1L\sum_{Y<p\le R}\frac{g(h\lambda\log p)}p=1+O_\lambda(t^{-3}).
\tag{5}
$$
Indeed partial summation and the Lipschitz property replace the numerator by $\int_{\log Y}^{\log R} g(h\lambda u)\,du/u$ with error
$\ll_\lambda (1+X^2)\int_{t^4}^\infty e^{-c\sqrt u}\,du+O(e^{-ct^2})$.
The integral differs from $\int_{\log Y}^{\log R}du/u$ by $O_\lambda(1/(h t^4))$ since $g-1$ has a bounded periodic primitive. The constant function gives the analogous estimate for $L$.

By (5) the expected product in (4) in this model is bounded uniformly for $k\le2t$. The harmonic sum of these products through $\lfloor X^2\rfloor$ is at most $t^3$ with probability tending to one by Markov, since its conditional expectation is $O(t)$. Transfer back, ignoring the negligible repeated-label probability. With $H=\lfloor X^2\rfloor$, the first term on the right of (2) is $o(1)$ with high probability by the factor counts above. This proves the upper half of (1).

## 4. Lower bound: localizing the prime factors

Now take **all** prime factors above $Y$. With probability tending to one,
$$
n=c\prod_{i=1}^k p_i,\qquad
p_i>Y\text{ distinct},\qquad
t/2\le k\le2t,\qquad
\Omega(c)\le20\log t,
\tag{6}
$$
where $c$ consists of the prime powers up to the prime cutoff $Y$ and $\Omega$ counts factors with multiplicity. This follows from the same estimates, since $\log\log Y=4\log t$.

Partition $(Y,N]$ into boxes of relative interval lengths between $t^{-4}$ and $3t^{-4}$ (merge any short last piece). We can condition on $c,k$ and the ordered prime boxes, keeping only boxes whose upper endpoints have product at most $N/c$, and work with independent uniform primes in the boxes. To see this rigorously, give each ordered box vector weight $\prod_i |B_i|/(N k!)$ where $|B_i|$ counts primes in its box, and then sample the labels independently. Distinct labels give exactly the correct mass on admissible integers upon summing the orderings. The missed boundary requires $n\ge N/(1+3t^{-4})^{2t}$ and so costs $o(1)$. Repeated labels have total mass at most the probability of some $p^2\mid n$, $p>Y$, because each integer gets mass at most $1/N$ even counting all orderings with repeats. Thus it suffices to prove a uniform conditional high-probability assertion, ignoring repeats on transfer back.

For a uniform prime $p$ in any such box, uniformly for integers $t^{100}\le |m|\le X^2$,
$$
|\mathbb E e(m\lambda\log p)|\ll_\lambda t^{-96}.
\tag{7}
$$
In fact the prime number theorem and partial summation on a box starting at $P$ replace this mean by the normalized $du/\log u$ integral, at error
$\ll_\lambda (1+|m|)t^4(\log P)\exp(-c\sqrt{\log P})$,
smaller than any negative power of $t$. Integration by parts against $u^{2\pi i m\lambda}$ bounds the normalized integral by $O_\lambda(t^4/|m|)$.

## 5. Many usable frequencies

Keep $c,k$ and the boxes fixed as in §4. Let
$$
H=\lfloor e^{Ik} t^{500}\rfloor .
$$
For large $N$, $2t^{50}H\le X^2$ since $2I<2$. There is a set $\mathcal H$ of at least $H t^{-300}$ integers $1\le h\le H$ with the following properties:
* Every local sum for $p^v\parallel c$ at frequency $h$ has magnitude at least one.
* Each $h\ge t^{100}$, and for distinct $h,h'\in\mathcal H$,
$$
|u h+v h'|\ge t^{100}\quad
(0<\max(|u|,|v|)\le t^{50},\ u,v\in\mathbb Z).
\tag{8}
$$

Indeed, consider the vectors $(\{j\lambda\log p\})_{p\mid c}$ for $0\le j\le H$, partitioning coordinate $p^v\parallel c$ into $20(v+1)$ equal intervals. There are at most $40^{\Omega(c)}\le t^{74}$ cells. Subtract the smallest index in the most populated cell from all the others there. For each resulting positive difference $h$ we have $\|h\lambda\log p\|\le1/(20(v+1))$, so the real part of the local sum is at least $(v+1)\cos(\pi/10)>1$. Remove $h<t^{100}$. For each remaining $h$, the number of potential partners violating (8) is $O(t^{200})$: for each of $O(t^{100})$ coefficient pairs with $v\ne0$ there are $O(t^{100})$ integers $h'$ in the forbidden interval, and $v=0$ cannot violate it. Greedy selection gives the claim. This construction does not use the within-box labels.

Partition the circle into $m_0=\lceil t^6\rceil$ equal bins. For $h\in\mathcal H$ and any one label $p_i$ the bin probabilities of $\{h\lambda\log p_i\}$ agree with uniform bin probabilities up to a relative error $O_\lambda(t^{-35})$. For $h\ne h'$ in the set, the same holds on bin pairs relative to **independent** uniform bins. Indeed apply the one- and two-dimensional Erdős–Turán–Koksma inequalities with cutoff $\lfloor t^{50}\rfloor$. By (7)–(8) the absolute interval or rectangle error is
$$
\ll_\lambda t^{-50}+(\log t)^2 t^{-96},
$$
whereas a uniform bin pair has mass $m_0^{-2}$. Across $k\le2t$ independent labels, the relative errors remain $o(1)$ uniformly in all bin arrays. In particular they apply to expectations of any nonnegative functions of those bins, even on very rare events. We will use only the one- and two-frequency comparisons.

## 6. The tilted window

Let $g_*$ be the infimum of $g$ on each bin, made constant there. Then $0\le g_*\le g$, $\|g-g_*\|_\infty\ll t^{-6}$ and $m_*=\int_0^1g_*=1+O(t^{-6})$. For independent uniform points $U_1,\ldots,U_k$ set
$$
W=\prod_{i=1}^k g_*(U_i),\qquad
F=W\,1_{\{e^{Ik}\le W\le t e^{Ik}\}} .
$$
We claim uniformly that
$$
\mathbb E F\gg (\log t)/\sqrt{k}.
\tag{9}
$$
Indeed, weighting each point by the density $g_*/m_*$ gives
$$
\mathbb E F=m_*^k\Pr_*\left(Ik\le\sum_{i=1}^k\log g_*(U_i)\le Ik+\log t\right).
$$
The zero bins have no tilted mass. The tilted mean of $\log g_*$ is $I+O(t^{-3})$ since $x\log x$, extended by zero, is Hölder of exponent $1/2$ on $[0,2]$. Its variance tends to the positive variance in (3) and its absolute third moment stays bounded by continuity of $x|\log x|^j$ at zero for $j=2,3$. Hence Berry–Esseen gives the claimed lower bound: the corresponding normal interval has probability $\gg(\log t)/\sqrt{k}$ and the approximation error is $O(1/\sqrt k)$.

For each $h\in\mathcal H$ let $F_h$ be the same function of the points $\{h\lambda\log p_i\}$. Write $m_F=\mathbb E F$ in the independent uniform model. The relative comparisons of §5 imply, uniformly in our conditional model,
$$
\mathbb E F_h=(1+o(1))m_F,\qquad
\mathbb E F_hF_{h'}=(1+o(1))m_F^2\quad(h\ne h').
$$
Also $F_h^2\le t e^{Ik}F_h$. Thus the relative variance of $\sum_{h\in\mathcal H} F_h$ is at most
$$
o(1)+O\left(\frac{t e^{Ik}}{|\mathcal H|\,m_F}\right)=o(1)
$$
by (9) and the chosen size of $H$. With probability tending to one some $F_h>0$, so at this frequency
$$
\prod_{i=1}^k g(h\lambda\log p_i)\ge e^{Ik}.
$$
The small-prime factors have all been protected. From (2), on distinct labels,
$$
\Delta_\lambda(n)\ge\frac{M^k e^{Ik}}{2\pi H}
\gg M^{\omega(n)}t^{-C}
$$
for an absolute $C$, using $\omega(n)-k\le20\log t$. The estimate transfers by §4. This proves the lower half of (1), and completes the proof.

For the density interpretation, the estimates with $t=\log\log N$ can equivalently use $\log\log n$ after discarding $n<\sqrt N$. The passage to a single density-one sequence for the $o(1)$ exponent follows also from the normal order of $\omega(n)$ and the bounded-mean repeated-factor estimate. Natural density one implies logarithmic density one by partial summation.

