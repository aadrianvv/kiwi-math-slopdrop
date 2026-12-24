# Covering a random cyclic set by shifts in arithmetic progression

*The full limiting law below concerns the arithmetic-progression restriction. Its consequences for arbitrary translating sets give partial answers to Bollobás–Janson–Riordan Question 7.4, not a full threshold theorem for unrestricted covers.*

Let $S$ be uniform among the $k$-subsets of $\mathbb Z/n\mathbb Z$, $k\to\infty$. Write
$$
  D(S)=\frac kn\min\{L:S+\{0,a,2a,\ldots,(L-1)a\}=\mathbb Z/n\mathbb Z
                         \text{ for some } a\in\mathbb Z/n\mathbb Z\}.
$$
A common starting offset is immaterial. All steps, not necessarily units, are permitted. Write $D_*(S)$ for the same quantity with unit steps only. Thus the unrestricted covering multiplicity $\kappa(S)$ satisfies
$$
                   1\le\kappa(S)\le D(S)\le D_*(S).
$$

## 1. The law and the unrestricted implications

For $t>1$ define
$$
  Z_t(b)=\int_0^t e^{b y}\,dy,\qquad
  I(t)=1+\sup_{b\in\mathbb R}\{b-\log Z_t(b)\}.
$$
The maximizing $b=b_t$ is the unique one for which the density $e^{by}/Z_t(b)$ on $[0,t]$ has mean one. Its mean increases strictly with $b$ since the derivative is the positive variance. The function $I$ is continuous, strictly decreasing from infinity to zero: differentiation gives $I'(t)=-e^{b_t t}/Z_t(b_t)$; the test $b=1/(t-1)$ gives $I(t)\ge-\log(t-1)$; and $b_t\to-1$ as $t\to\infty$ by bracketing the mean with fixed negative parameters on either side of $-1$. Denote its inverse by $t(c)$, $c>0$.

**Theorem.** Suppose $k=o(n)$. With convergence in probability, for either $D$ or $D_*$ as $X$,
$$
\begin{array}{lll}
   X\to1 &\text{if}& \log n/k\to\infty,\\
   X\to t(c) &\text{if}& \log n/k\to c\in(0,\infty),\\
   X/\log(k/\log n)\to1 &\text{if}& \log n=o(k).
\end{array}                                                             \tag{1}
$$
Here $\log n/k$ denotes $(\log n)/k$. All logarithms are natural. The first and third regimes concern different orders of growth of $n$ relative to $k$.

In the notation of [Bollobás–Janson–Riordan, *On covering by translates of a set*, Question 7.4](https://arxiv.org/pdf/0910.3815#page=21) the unrestricted efficiency is $1/\kappa(S)$. Consequently:

* If $k=o(\log n)$, the unrestricted efficiency tends to one.
* If the unrestricted efficiency is asymptotic in probability to $1/\log k$, then necessarily $n/k\to\infty$ and $\log\log n=o(\log k)$. In particular, for $\log n=k^{\alpha+o(1)}$ with fixed $0<\alpha<1$ we obtain $\kappa(S)\le(1-\alpha+o_{\mathbb P}(1))\log k$.

To check the first necessary condition, suppose $k/n\ge p_0>0$ on a subsequence. Given one selected point, the probability that the next $h$ points are all absent is at most $(1-(k-1)/(n-1))^h$, by sampling without replacement. For $p=k/n\ge p_0$, the continuous function $-\log(1-p)/p$ is increasing and bounded away from one, interpreting its endpoint as infinity. Equivalently, with $p'=(k-1)/(n-1)$ we have $-\log(1-p')\ge(1+\delta)p$ for some fixed $\delta>0$ and large $k$. A union bound over selected points now gives $D_*(S)\le(1-\delta')\log k$ with high probability for some $\delta'>0$, using step one and $h=\lceil(1-2\delta')(\log k)/p\rceil$ with $\delta'$ sufficiently small. The case $k=n$ is immediate. With $k=o(n)$ established, (1) proves the other necessary condition by subsequences. The much denser regime $n=k^{1+o(1)}$, $n/k\to\infty$, is covered on the worst-efficiency side by the prior work of Bollobás, Janson and Riordan.

## 2. A fixed positive limit of $(\log n)/k$: lower bound

For each step $a$, write $g=\gcd(a,n)$, using $g=n$ for $a=0$. The step splits the group into $g$ cycles of length $n/g$; they are precisely the residue classes modulo $g$. A cover with $L$ centers requires every cycle to be occupied and the maximum circular spacing of marked sites in that cyclic order to be at most $L$. A singleton on a cycle has spacing equal to the cycle length.

When $(\log n)/k\to c\in(0,\infty)$ we may sample $k$ independent uniform points with replacement: the probability of any coincidence is $O(k^2/n)=o(1)$. With high probability no $g\ge k/\sqrt{\log k}$ allows all its classes to be occupied. Indeed $g>k$ is impossible; otherwise, under independent Poisson counts of mean $k/g$ per class, this probability is at most $\exp(-g e^{-k/g})$, and conditioning their sum to be $k$ costs $O(\sqrt k)$ by Stirling. The union over at most $k$ possible values of $g$ tends to zero. This occupancy condition depends on $g$ only, not on the orientation inside each class.

Consider any remaining fixed step and give each cycle circumference $u=k/g$, so adjacent sites are $k/n$ apart. Independently jitter each marked site uniformly forward by up to $k/n$. Conditional on the counts $m_1,\ldots,m_g$, sites are now independent continuous uniform points on their cycles. Jitter increases maximum spacing by at most $2k/n$. Thus for fixed $1<t<t'<t(c)$, a cover with $kL/n\le t$ requires all resulting spacings to be at most $t'$ when $k$ is large.

For $m$ independent uniform points on circumference $u$, the spacings read from a marked point have constant density $(m-1)!/u^{m-1}$ on the simplex of positive coordinates summing to $u$, in the first $m-1$ coordinates. This follows by translating the marked point to zero and ordering the others. For $b=b_{t'}$, let $f_m$ be the density of the sum of $m$ independent variables with density $e^{by}/Z_{t'}(b)$ on $[0,t']$. The probability all these spacings are at most $t'$ is
$$
       \frac{(m-1)!}{u^{m-1}} e^{-bu} Z_{t'}(b)^m f_m(u).                \tag{2}
$$
This is simplex integration with the exponential factors multiplied out; for $m=1$ use the density including its endpoints. The densities satisfy $\|f_m\|_\infty\le\|f_1\|_\infty$ by convolution.

Multiply (2) over the cycles and by the multinomial probability $k!g^{-k}/\prod_j m_j!$. As $g u=k$, the result is
$$
  \frac{k!}{k^k} e^{-bk} Z_{t'}(b)^k
             \prod_{j=1}^g \frac{u f_{m_j}(u)}{m_j}.
$$
Only $m_j\ge u/t'$ contribute, so every product factor is bounded by a constant depending only on $t'$. The number of positive compositions of $k$ into $g$ parts is $\binom{k-1}{g-1}=\exp(o(k))$ uniformly for the remaining $g=o(k)$. Stirling's formula gives an upper bound $\exp(-k I(t')+o(k))$ per step. Since $I(t')>c$, a union bound over the at most $n$ steps tends to zero. This proves the lower bound, including for nonunits.

## 3. A second moment for unit dilations

Here suppose $\log n/\log k\to\infty$. Continue to use independent uniform points $x_1,\ldots,x_k$ modulo $n$; coincidences have probability $o(1)$. A unit dilation $v$ sends the step $a=v^{-1}$ to step one, so the maximum spacing of $vS/n$ on the unit circle, multiplied by $k$, is the cost of that step.

Put $R=k^4$, divide the circle into $R$ equal half-open bins, and consider **any** event depending only on the ordered bin indices of the $k$ points. Let $P$ be its probability for one unit dilation. We claim some unit dilation achieves the event with probability tending to one whenever
$$
                      P\,\varphi(n)/k^{48}\to\infty,                      \tag{3}
$$
where $\varphi$ is Euler's totient.

For a pair of unit multipliers let $v$ denote their ratio modulo $n$. Call it exceptional if $h_1+v h_2=0\bmod n$ for a nonzero pair with $|h_i|<H=k^{16}$. There are $O(H^3)$ exceptional ratios: $h_2$ must be nonzero as $H<n$ eventually, and each equation has at most $\gcd(h_2,n)\le H$ solutions.

For any nonexceptional ratio and any pair of bins $I,J$, the joint bin probability for one point is at most $(1+O(k^{-3}))$ times the product of the two marginal probabilities. To see this, enlarge each bin by $b=k^{-7}$ on both sides, convolve its indicator with the normalized Fejér kernel
$$
                 F_H(y)=\frac1H\left|\sum_{j=0}^{H-1}e^{2\pi i j y}\right|^2 ,
$$
and divide by $1-\tau$, where $\tau$ is its integral over $\|y\|>b$. These polynomials majorize the original indicators; $\tau\ll1/(Hb)$ by the geometric sum bound. The mean of their product at $x/n,vx/n$ for uniform $x$ is exactly the product of their constant coefficients, by the exclusion of low-frequency relations. Each constant coefficient is $(1/R+2b)/(1-\tau)$ while each true marginal is at least $1/R-1/n$. This proves the comparison.

Independence across the $k$ points and summation over bin patterns bound the joint probability of the event by $(1+o(1))P^2$ for nonexceptional pairs. Exceptional pairs cost at most $P$ each. Thus the count of successful unit multipliers has second moment at most
$$
       (1+o(1))(\varphi(n)P)^2 + O(\varphi(n)H^3 P),
$$
proving the claim. We use $\log\varphi(n)\sim\log n$, which follows already from $\varphi(n)\ge n/2^{\omega(n)}$ and $\omega(n)!\le n$, where $\omega(n)$ counts distinct prime divisors.

For continuous comparisons couple the points $x_j/n$ with continuous independent uniform points by adding independent uniform jitter in $[0,1/n)$. Replacing all points by their bin starts changes the scaled maximum spacing relative to the continuous sample by at most $2k(1/R+1/n)=o(1)$. This follows since a pointwise displacement by at most $e$ changes the longest empty arc by at most $2e$. Hence if the continuous sample succeeds at a given threshold, the bins succeed at a threshold enlarged by $o(1)$; a successful bin pattern forces success of the original grid sample with another $o(1)$ enlargement.

## 4. The upper bounds at positive or infinite limit

For fixed $t>1$ with $I(t)<\lim(\log n)/k$ choose $1<t_0<t_1<t$ with $I(t_0)$ still below this limit. The continuous scaled spacings have the law of $k E_i/\sum_j E_j$ for independent mean-one exponential variables $E_i$. This is the same constant-density simplex law, by changing variables to the sum and normalized coordinates.

Instead sample the $E_i$ from the tilted density on $[0,t_0]$ with parameter $b_{t_0}$ and mean one. With probability tending to one their mean differs from one by at most $k^{-1/4}$, so the normalized maximum is at most $t_1$. On these samples the exponential law has likelihood ratio
$$
      Z_{t_0}(b_{t_0})^k
             \exp\left(-(1+b_{t_0})\sum_i E_i\right)
                  =\exp(-k I(t_0)+o(k))
$$
relative to the tilted law. Thus the original continuous probability is at least $\exp(-k I(t_0)-o(k))$. By the bin comparison, the event that the scaled maximum for bin starts is at most $(t+t_1)/2$ has at least this probability for large $k$. Condition (3) holds, giving $D_*(S)\le t$ with high probability. This proves the matching upper bound at finite positive limit and, since the counting bound is one, also the infinite-limit case.

## 5. The regime $\log n=o(k)$

Put $u=\log(k/\log n)\to\infty$. Fix $0<\epsilon<1$. For the lower bound sample a Bernoulli subset of density $p=k/n=o(1)$ and condition its size to equal $k$, which costs $O(\sqrt k)$ by Stirling.

For any fixed $\rho>0$, with high probability a successful step has $g\le(1+\rho)k/\log k$. Indeed for larger $g\le k$ the probability all residue classes are hit before conditioning is at most
$$
     \exp(-g(1-p)^{n/g})
           \le \exp\left(-k^{\rho/(1+\rho)+o(1)}\right).
$$
The bound survives conditioning and a union over the possible $g$. Take $\rho$ small enough that $(1+\rho)(1-\epsilon)<1$. In each cycle for a remaining step fit disjoint intervals of length $L=\lfloor(1-\epsilon)u n/k\rfloor$, with at least $n/(2L)$ such intervals in total, since $u\le\log k$ and $n/g\ge L$. Each must be hit for a cover of length at most $L$. The Bernoulli probability is at most
$$
 \exp\left(-\frac{n}{2L}(1-p)^L\right)=\exp(-\omega(\log n)),
$$
because the exponent magnitude divided by $\log n$ is at least a constant times $\exp((\epsilon+o(1))u)/u$. Conditioning and the union over all $n$ steps are harmless.

For the upper bound first suppose $\log n/\log k\to\infty$. Under independent exponentials as above, all $E_i$ are at most $(1+\epsilon/3)u$ with probability
$$
             (1-\exp(-(1+\epsilon/3)u))^k=\exp(-o(\log n)).
$$
Conditionally they remain independent truncated exponentials with means tending to one and uniformly bounded variance. Hence with conditional probability tending to one the normalized maximum is at most $(1+2\epsilon/3)u$. The bin comparison and (3) give $D_*(S)\le(1+\epsilon)u$ with high probability.

If $\log n=O(\log k)$ instead, $u\sim\log k$. For step one alone, conditional on a marked point the next $h=\lfloor(1+\epsilon)u n/k\rfloor$ points are absent with probability at most $\exp(-h(k-1)/(n-1))$. A union bound over marked points suffices. Every subsequence admits a further subsequence in one of the two cases, finishing (1).

## Comparisons

[Bollobás–Janson–Riordan](https://doi.org/10.1002/rsa.20346) discuss fixed cardinality and typical small group orders; their Question 7.4 concerns **arbitrary** translating sets. The necessity statements in (1) itself apply to progression centers, not to arbitrary centers. [Alon–Peres, *Uniform dilations*](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Uniform%20dilations.pdf) ask for worst-case guarantees; random input is different. [Konyagin–Ruzsa–Schlag](https://doi.org/10.1006/jnth.1999.2420) treat the related worst-case optimization over real dilations of integer sequences. [Wittcop's preprint](https://www.academia.edu/181370028/Long_Gaps_in_Dilates_of_Random_Sets_and_the_Minrank_of_Affine_Difference_Digraphs) studies a **largest** achievable free run, not minimization of the maximum gap. No claim of a complete answer to the unrestricted question is intended.
