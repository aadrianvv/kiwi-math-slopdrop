# Prime factors near their rank: a half-normal law, two critical CLTs, and a capacity test

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Write $p_1(n)<\cdots<p_{\omega(n)}(n)$ for the **distinct** prime factors of $n$ and put $u(p)=\log\log p$. All logarithms are natural. A rank condition counts only existing ranks.

In [Erdős, *Some unconventional problems in number theory*, Astérisque 61 (1979), 73–82, p. 77](https://www.numdam.org/item/AST_1979__61__73_0.pdf#page=6), the display (4) concerns the count
$$
D(n)=\sum_{k\le\omega(n)} 1_{\{k<u(p_k(n))<k+1\}} .
$$
Erdős says that this count is not concentrated around a constant times $\sqrt{\log\log n}$, and that its distribution could be calculated. He also states a weighted normal order and a shrinking-window dichotomy, without giving the proofs there. [Tenenbaum, *Some of Erdős' unconventional problems in number theory, thirty-four years later*, p. 13](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=13) calls attention to the lack of detailed proofs and effective results. The [1969 paper of Erdős, pp. 178–179](https://www.renyi.hu/~p_erdos/1969-07.pdf#page=2), cited in 1979, discusses related counts on a **half-line** (including an arcsine law), not the distribution in this unit window. The proofs below use the classical independent prime model, a skip-free walk, and Poisson arrival times. The qualitative assertions already stated in 1979 are credited to Erdős, not presented as new conjectures.

## 1. Results

Take $n$ uniformly from $1,\ldots,x$ with $x$ a large integer. Put
$$
L=\log\log x,\qquad J=\log L,\qquad \rho=1/\sqrt{2\pi}.
$$
Let $Z$ be standard normal; $d_K$ denotes Kolmogorov distance. We prove
$$
\boxed{d_K\big(D(n)/\sqrt L, |Z|\big)\ll J/\sqrt L.}
\tag{1}
$$
The same bound holds with $\log\log n$ in the denominator in place of $L$, assigning arbitrary values for $n\le2$. For the weighted count
$$
D_*(n)=\sum_{k\le\omega(n)} k^{-1/2}1_{\{k<u(p_k(n))<k+1\}},
$$
we obtain
$$
d_K\left(\frac{D_*(n)-\rho J}{\sqrt{4(\log2)\rho^2 J}},Z\right)
 \ll J^{-1/20}. \tag{2}
$$

For $h_\alpha(n)=\sum_{k\le\omega(n)}1_{\{|u(p_k(n))-k|<\alpha_k\}}$ with $\alpha_k\ge0$ tending to zero, §4 gives a necessary and sufficient capacity criterion **without monotonicity** for a proper limiting distribution on the nonnegative integers; in the other case $h_\alpha$ tends to infinity in probability. For nonincreasing $\alpha_k$ the criterion is exactly Erdős's, namely convergence of $\sum \alpha_k/\sqrt k$ for the first case. The total probability in that case includes mass at **zero**, as is required by the distribution interpretation of the 1979 statement. The method also applies with both endpoints included.

For example, if $2\alpha_k=c k^{-1/2}$ with $c>0$, then with $\mu=c\rho$,
$$
d_K\left(\frac{h_\alpha(n)-\mu J}{\sqrt{(\mu+4(\log2)\mu^2)J}},Z\right)
 \ll_c J^{-1/20}. \tag{3}
$$
The extra term $\mu$ in the variance coefficient is a diagonal contribution absent in (2). If $2\alpha_k=c k^{-\beta}$ with $0<\beta<1/2$, then writing $\delta=1/2-\beta$ we have
$$
h_\alpha(n)/L^\delta\ \Rightarrow\ Y_{\beta,c},\qquad
\mathbb E Y_{\beta,c}^{\,r}
=\frac{r!(c\rho)^r}{r\delta}\prod_{i=1}^{r-1}\mathrm B(i\delta,1/2)
\quad(r=1,2,\ldots), \tag{4}
$$
where $\mathrm B$ is the beta function. These formulas specify a unique law. Our arguments concern the natural-density distribution, not pointwise convergence in $n$.

## 2. From primes to rate-one clocks

Use a model in which each prime $p$ is selected independently with probability $1/p$. We use the classical Mertens estimate
$$
\sum_{u(p)\le t}1/p=t+B+O(e^{-t})\qquad(t\ge1).
$$
Changing either endpoint convention in an interval costs at most the two possible individual endpoint weights. In particular any unit interval beginning at $t\ge1$ has total weight $1+O(e^{-t})$, and each subinterval has total weight its length plus $O(e^{-t})$.

### Truncating the arithmetic sample

Let $y=x^{1/L^2}$ and $t_0=\log\log y=L-2J$. Up to $y$, the arithmetic divisibility indicators and the independent selections have total variation distance $O(e^{-L})$. Here is a proof at this cutoff. For a finite family of indicators with selected set $S$, the binomial expansion for an arbitrary test $|f|\le1$ is
$$
f(S)=\sum_{A\subseteq S} c_A,\qquad
c_A=\sum_{B\subseteq A}(-1)^{|A|-|B|}f(B),\qquad |c_A|\le 2^{|A|}.
$$
In both models $\Pr(A\subseteq S)\le\prod_{p\in A}1/p$, and the two probabilities differ by at most $1/x$. For $r=\lceil 40L\rceil$, the total contribution from sizes $>r$ is bounded by $\sum_{j>r}(2L+O(1))^j/j!\ll e^{-L}$ in either model, while the difference through size $r$ is at most $(1+2y)^{r+1}/x\ll e^{-L}$ by the choice of $y$.

All windows herein ultimately lie in $[k-1,k+1]$. We may use only ranks $k\le N=\lfloor t_0\rfloor-2$ for large $x$, up to the following errors. The omitted ranks number at most $O(J)$ deterministically, since $u(p)\le L$; here and below this refers only to ranks that can hit. In fact the probability of any omitted hit is $O(J/\sqrt L)$. The count of prime divisors above $y$ has exponential moment at parameter one bounded by
$\prod_{y<p\le x}(1+(e-1)/p)\ll \exp(2(e-1)J)$,
by expanding and using the divisibility bound. Thus except with probability $O(L^{-2})$ this count is $O(J)$. An omitted hit implies $\omega(n)>N$; and if its window extends down below $t_0$, the prime count in $[t_0-5,t_0]$ must be allowed for in an upper bound on the count through $y$. This latter band also has $O(J)$ primes selected except with probability $O(L^{-2})$ by the same argument. Consequently an omitted hit requires the count through $y$ to lie within $O(J)$ of $L$, apart from the indicated exceptions. In the independent model a sum of these Bernoulli variables of variance $V$ has maximal atom $O((1+V)^{-1/2})$: integrate its characteristic function in absolute value using the bound $\exp(-2V\sin^2(t/2))$ on $[-\pi,\pi]$. Here $V=L+O(J)$; transfer through $y$ proves the claim.

### The infinite independent model

For either kind of window of length $\ell_k$ in $[k-1,k+1]$ the probability of a hit in this model is
$$
\ll(\ell_k+e^{-k})/\sqrt k. \tag{5}
$$
Sum over primes in the window, multiplying $1/p$ by the probability that the number of selected smaller primes equals $k-1$. Use Mertens and the maximal-atom bound.

Let $P(t)$ be a rate-one Poisson process on $[0,\infty)$ with arrival times $T_k$. For all sufficiently large integers $K$ the infinite sequence of hit indicators at ranks $k\ge K$ in the independent prime model can be coupled with the corresponding indicators $1_{\{T_k\text{ in window }k\}}$ with probability of any discrepancy
$$
O(K^{-1/2}). \tag{6}
$$
We assume a bounded number of window endpoints in each unit interval, as in the applications. Indeed after time $K-2$ subdivide each unit cell at all window endpoints; endpoints themselves can be treated as singleton cells. Counts in disjoint pieces are independent. Coupling each prime Bernoulli to a Poisson variable of the same mean costs $O(1/p^2)$ in probability of disagreement, directly by the Poisson formula. Replacing a Poisson mean by another costs at most the absolute change by addition of independent Poisson counts. This couples the entire partition after $K-2$ at cost $O(e^{-K})$ by Mertens. Rank tests use only the counts through the endpoints.

To couple the count through time $t=K-2$, do the same on $(t/2,t]$ at cost $O(e^{-t/2})$. The two counts through $t/2$ admit a coupling with expected absolute difference $O(1)$, by the same prime-by-prime comparison in mean absolute distance (the Poisson tail from 2 has first moment $O(p^{-2})$) and Mertens. Convolution with the Poisson count of mean $t/2$ costs at most $O(t^{-1/2})$ in total variation for these initial differences: a shift by one has distance the maximal Poisson atom by unimodality, and use telescoping for any shift. This proves (6). For (1) we instead keep the independent initial count and couple only later cells, with the exponentially small error just proved.

## 3. Exact local time representation and (1)

For the unit windows use counts through integer times. Any prime exactly at an integer endpoint $k\ge K$ can be ignored at total probability cost $O(e^{-K})$ in the independent model. Write $S_k$ for the count through time $k$ minus $k$. The increments are at least $-1$. The hit indicator at rank $k$ is, in the absence of endpoint ties,
$$
1_{\{S_k\le-1,\, S_{k+1}\ge-1\}}
=1_{\{S_k=-1\}}+1_{\{S_{k+1}\ge-1\}}-1_{\{S_k\ge-1\}}.
\tag{7}
$$
The equality uses precisely the fact that from $S_k\ge0$ one cannot move below $-1$ in one step. Thus the count on a consecutive range differs from the number of visits to $-1$ by at most one.

We give the needed quantitative walk law. For a walk starting at zero with increments $\mathrm{Pois}(1)-1$, let $V_m$ count returns to zero at times $1,\ldots,m$. Then
$$
d_K(V_m/\sqrt m,|Z|)\ll 1/\sqrt m\qquad(m\ge1). \tag{8}
$$
To see this, let $T=T(z)$ be the power series with $T(0)=0$ satisfying $T=z\exp(T-1)$. Lagrange inversion for $r\ge1$ gives
$$
[z^n]T^r=\frac r n e^{-n}\frac{n^{\,n-r}}{(n-r)!}\quad(n\ge r),
$$
and zero otherwise. The generating function of all return probabilities including time zero equals
$$
1+\sum_{n\ge1} e^{-n}\frac{n^n}{n!}z^n
=1+zT'(z)=\frac1{1-T(z)} .
$$
The first-return decomposition therefore shows that $T$ is the first return generating function. Returns occur almost surely since the displayed sum diverges at 1. By independence after each return,
$$
\Pr(V_m<r)=\sum_{n>m}\frac r n \Pr(\operatorname{Pois}(n)=n-r).
$$

For completeness, uniformly for $n\ge1,r\ge1$,
$$
\Pr(\operatorname{Pois}(n)=n-r)
=\rho n^{-1/2}e^{-r^2/(2n)}
+O\!\left(n^{-1}(1+(r/\sqrt n)^3)e^{-r^2/(4n)}\right).
$$
For $r\le n/2$ apply Stirling with $u=r/n$; the exponent is $-n[u+(1-u)\log(1-u)]$, differing from $-nu^2/2$ by a nonpositive quantity of size $O(nu^3)$, and the prefactor correction is $1+O(u+1/n)$. For $n/2<r\le n$ use the Poisson lower-tail bound $\exp(-r^2/(2n))$ from exponential Markov, and for $r>n$ the probability vanishes. The weighted sum of the errors over $n>m$ is $O(m^{-1/2})$ because $v(1+v^3)e^{-v^2/4}$ is bounded. The main sum differs by $O(1/m)$ from the integral over $t\in[m,\infty)$ of $\rho r t^{-3/2}e^{-r^2/(2t)}$, a unimodal function of supremum $O(1/m)$ there. The integral equals $\Pr(|Z|\le r/\sqrt m)$; bounded density permits shifting one lattice step, proving (8).

If the walk starts a distance $|a|$ from its target, the first hitting time $\tau$ (time zero allowed) has
$$
\Pr(\tau>m)\ll |a|/\sqrt m. \tag{9}
$$
Indeed with $p_n(j)=\Pr(\mathrm{Pois}(n)=n+j)$ and $a$ now the signed displacement to the target,
$$
\Pr(\tau>m)\sum_{n=0}^m p_n(0)
\le \sum_{n=0}^m(p_n(0)-p_n(a))\ll |a|.
$$
The first inequality follows by decomposing visits at the first hit. For $n\ge1$ the ratio $p_n(a)/p_n(0)$ is $\prod_{i=1}^{a}(1+i/n)^{-1}$ for $a>0$, and $\prod_{i=0}^{|a|-1}(1-i/n)$ for $a<0$ with $|a|\le n$ (zero for larger $|a|$). Hence the difference is $O(n^{-1/2}\min(1,a^2/n))$, and the denominator on the left is $\gg\sqrt m$. This proves (9).

The count of visits including time zero up to time $m$ from this displaced start, divided by $\sqrt m$, has distance $O((1+|a|)/\sqrt m)$ from $|Z|$. Indeed discard $\tau>m/2$ by (9). Conditional on $\tau\le m/2$ the count has law $1+V_{m-\tau}$. In (8) the unit shift costs $O(1/\sqrt m)$, and the change of normal scale costs $O(\tau/m)$ by boundedness of $t e^{-t^2/2}$. Summing (9) bounds the truncated expectation of $\tau$ by $O(|a|\sqrt m)$ for $a\ne0$, and for $a=0$ it is zero.

Now take $K=\lceil 4J\rceil$. After the arithmetic cutoff and prime-model comparison, couple just the cells after $K$ to Poisson increments with cost $O(e^{-K})$. The mean distance of $S_K$ to $-1$ is $O(1+\sqrt K)$ by Mertens and the variance bound, and future increments are independent of it. Use (7) and the displaced-start estimate for $m=N-K$. The terms outside $[K,N]$ cost $O(J)$ deterministically; scaling by $\sqrt L$ instead of $\sqrt m$ adds an $O(J/L)$ change in the comparison law. This gives (1) by boundedness of the half-normal density. Except on $n<\sqrt x$, the change from $L$ to $\log\log n$ is bounded, so the same scale comparison applies.

## 4. Arbitrary shrinking windows

Assume only $\alpha_k\ge0,\ \alpha_k\to0$. Set $\ell_k=2\alpha_k$, ignoring finitely many initial ranks so $\alpha_k\le1/4$. Use dyadic blocks $B_j=[2^j,2^{j+1})\cap\mathbb N$ for $j\ge j_0$ sufficiently large. On the indices with $\ell_k>0$ in each block set
$$
\mathcal E_j(\lambda)
 =\sum_{k\in B_j}\frac{\lambda_k^2}{\ell_k}
 +2\sum_{\substack{i<k\\i,k\in B_j}}\frac{\lambda_i\lambda_k}{\sqrt{k-i}},
\qquad
b_j=2^{-j/2}\left(\inf_\lambda\mathcal E_j(\lambda)\right)^{-1}
\tag{10}
$$
where the infimum is over probability weights on those indices. Put $b_j=0$ for an empty support. The criterion is as follows:

* If $\sum b_j<\infty$, then $h_\alpha(n)$ has a limiting distribution, namely the count in the infinite independent prime model. The distance in total variation is
$$
\ll \frac{J}{\sqrt L}+\sum_{2^j\ge L/4} b_j.
\tag{11}
$$
* If $\sum b_j=\infty$, then $h_\alpha(n)\to\infty$ in probability. More explicitly, for integers $j_0\le a\le d$ with $2^{d+1}\le N$ and $S=\sum_{a\le j\le d} b_j>0$, one has for some absolute $c_0>0$
$$
\Pr\big(h_\alpha(n)< c_0 S\big)\ll S^{-1}+2^{-a/2}+e^{-L}. \tag{12}
$$

### The Poisson block probability

For the rate-one process the density of $T_r$ is $g_r(t)=e^{-t}t^{r-1}/(r-1)!$ for $t>0$, zero for $t<0$. Stirling gives, uniformly on $|v|\le1$ with $r+v>0$,
$$
g_r(r+v)=\rho r^{-1/2}+O(r^{-3/2}). \tag{13}
$$
On $|v|\le 1/2$ this density is also bounded below by a positive multiple of $r^{-1/2}$ for all $r\ge1$.

Write $I_k=(k-\alpha_k,k+\alpha_k)$ and $A_k=\{T_k\in I_k\}$. For $i<k$ in a block beginning at $M=2^j$, (13) and independence of successive waiting times yield
$$
\Pr(A_k)\asymp\ell_k/\sqrt M,\qquad
\Pr(A_i\cap A_k)\asymp\ell_i\ell_k/(\sqrt M\sqrt{k-i}).
$$
Consequently the probability $P_j$ of at least one hit in the block satisfies
$$
P_j\asymp b_j. \tag{14}
$$
For the lower bound, use Cauchy–Schwarz on $Y=\sum\lambda_k1_{A_k}/\ell_k$: its mean is comparable to $1/\sqrt M$ and its second moment to $\mathcal E_j(\lambda)/\sqrt M$. For the upper bound, assuming $P_j>0$, choose $\lambda_i$ to be the probability that $i$ is the first hit conditional on a block hit. Given that $i$ is first and $T_i=t\in I_i$, the future is generated by independent waiting times, so
$$
\mathbb E(Y\mid i\text{ first},T_i=t)
\gg \lambda_i/\ell_i+\sum_{k>i}\lambda_k/\sqrt{k-i}.
$$
Averaging gives $\mathbb E Y\gg P_j\mathcal E_j(\lambda)$, as required.

For $l\ge j+2$, the probability of a hit in block $l$ conditional on a first hit at index $i$ in block $j$ and $T_i=t\in I_i$ is
$$
P_l(1+O(2^{j-l})). \tag{15}
$$
Indeed decompose by the **last** hit $k$ in block $l$. The unconditional formula integrates $g_k(u)$ on $I_k$ times the probability of no further hit in block $l$ given $T_k=u$, and sums over $k$. In the conditional formula only $g_k(u)$ changes, to $g_{k-i}(u-t)$. By (13) their ratio is $1+O(i/k)$ uniformly, proving (15). Thus the number of blocks hit among $a,\ldots,d$ has mean comparable to $S$ and variance $O(S)$, using the trivial bound by $P_j$ on the absolute covariance at adjacent blocks. Chebyshev, (6), and the arithmetic truncation imply (12). One may take $a$ tending to infinity sufficiently slowly to make $S\to\infty$.

If the series converges, (14) and the union bound control every Poisson tail. By (6) the same holds for the independent prime model with an added $O(K^{-1/2})$ error after rank $K$; in particular this model has only finitely many hits almost surely, even if the expected total were infinite. Compare the arithmetic sample with that model through $N$ by §2; the independent tail starts in a block with $2^j\ge L/4$ for large $x$. The omitted-hit estimate of §2 proves (11). Open or closed endpoints in the arithmetic definition are handled by using the same endpoints in the prime model; zero-length windows can give endpoint hits there, but (6) still applies to the tail.

### Reduction for decreasing radii

For $\ell_k$ nonincreasing on the tail, the diagonal term of (10) gives $b_j\le \sqrt M\,\ell_M$, and the full energy is at least a constant times $M^{-1/2}$ since all gaps are at most $M$. Uniform weights when $\ell_{2M}>0$ give
$$
\min(1,\sqrt M\,\ell_{2M})\ll b_j\ll\min(1,\sqrt M\,\ell_M)
$$
by summing inverse square roots of the gaps. Dyadic condensation proves the stated reduction. Monotonicity matters for this simpler criterion: take $\ell_k=1/j$ on the first $\lfloor j\sqrt M\rfloor$ indices of each sufficiently late block and zero elsewhere. Then $\sum \ell_k/\sqrt k$ diverges, but $b_j\ll \sqrt j\,M^{-1/4}$, since the support diameter is at most $j\sqrt M$ and the diagonal weights are at least one.

The issue at zero in the 1979 mass formula is not merely formal. For example take $\alpha_k=\epsilon e^{-k}$ with $\epsilon>0$ sufficiently small, and **open** windows. The hit probabilities in the independent prime model tend to zero at each fixed $k$ as $\epsilon\downarrow0$ and are dominated by a summable sequence by (5). Hence there is positive limiting mass at zero.

## 5. The two critical central limit theorems

We first prove the claims for the Poisson model through a large rank $N$. In (2) use $I_k=(k,k+1)$, $w_k=k^{-1/2}$, $c=1$; in (3) use $I_k=(k-c/(2\sqrt k),k+c/(2\sqrt k))$, $w_k=1$. In both cases $w_k|I_k|=c/\sqrt k$. Write $X_k=w_k1_{\{T_k\in I_k\}}$ and $\mu=c\rho$. Discard finitely many initial ranks to make the intervals disjoint and ordered, with offsets from $k$ of magnitude at most one and any two offsets differing by at most one.

### Variance

Equation (13) implies $\mathbb E X_i=\mu/i+O_c(i^{-2})$. For $i<k$,
$$
\operatorname{Cov}(X_i,X_k)
 =\frac{\mu^2}{ik}\left((1-i/k)^{-1/2}-1\right)+R_{i,k},
\qquad \sum_{i<k}|R_{i,k}|<\infty. \tag{16}
$$
Indeed integrate $g_{k-i}(u-t)-g_k(u)$ over $u\in I_k$, times $w_k$, against $w_i g_i(t)\,dt$ on $I_i$. By (13) the inner integral is
$$
\frac{\mu}{k}\left((1-i/k)^{-1/2}-1\right)
 +O_c\!\left(\frac{1}{\sqrt k\,(k-i)^{3/2}}\right).
$$
The error after outer integration sums by $\sum_i i^{-3/2}<\infty$. Replacing $\mathbb E X_i$ by $\mu/i$ in the main term costs a summable error because
$\sum_{k>i} k^{-1}((1-i/k)^{-1/2}-1)\ll1$,
by splitting at $2i$. Moreover
$$
\sum_{i=1}^{k-1}\frac{(1-i/k)^{-1/2}-1}{i}
 =\int_0^1\frac{(1-t)^{-1/2}-1}{t}\,dt+O(k^{-1/2})
 =2\log2+O(k^{-1/2}).
$$
For the Riemann sum use monotonicity of the integrand and the last cell's integral. The sum of diagonal variances is bounded for (2), and equals $\mu\log N+O_c(1)$ for (3). Hence
$$
\operatorname{Var}\sum_{k\le N}X_k=\sigma^2\log N+O_c(1),\quad
\sigma^2=4(\log2)\mu^2+
\begin{cases}0&\text{in (2)},\\ \mu&\text{in (3)}.\end{cases} \tag{17}
$$
Here and in (17) the sum starts after the fixed initial deletion. For any subset of ranks the variance of the restricted sum is $O_c(1+\sum_{k\text{ in subset}}1/k)$ by (16) and positivity of its leading term.

### Blocking and an effective normal approximation

Set $H=\log N$. Use consecutive blocks of integer ranks in $[e^j,e^{j+1})$, trimming the last one if necessary. The sums of $X_k$ in individual blocks have bounded third moments uniformly. To check this, expand the cube, use $0\le X_k\le1$ for repeated indices, and let $k_1<\cdots<k_r$ be the distinct ranks, $r\le3$, $k_0=0$. By (13) and independent arrival increments the product expectation is
$$
\ll_c e^{-jr/2}\prod_{i=1}^r(k_i-k_{i-1})^{-1/2}.
$$
Summing the gaps up to $e^{j+1}$ proves the bound, also for centered sums by the triangle inequality in $L^3$.

The dependence across a gap of $g$ whole blocks can be controlled in total variation. Given the Poisson history through time $a$, the future from $b>a$ uses the count $P(a)+\mathrm{Pois}(b-a)$ at $b$ and fresh increments thereafter. Replacing $P(a)$ by an independent copy costs in expected conditional total variation at most
$$
O\!\left(\sqrt{a/(b-a)}\right)
$$
by the shift bound of §2 and Cauchy–Schwarz. The later rank tests are measurable from this count and the future increments when their intervals lie after $b$. Thus groups of blocks separated by $g$ omitted ones can be replaced by independent copies at total cost $O(H e^{-g/2})$: take $a$ at the end of the earlier rank range plus one and $b$ at the start of the later range minus one, then telescope the joint law one conditional factor at a time. The same estimate holds conditional on observing only the preceding groups, by averaging.

Keep groups of $B=\lfloor H^{1/5}\rfloor$ consecutive blocks separated by $g=\lceil10\log H\rceil$ omitted blocks, discarding a short final remainder if needed. The omitted centered sum has variance $O_c(H^{4/5}\log H)$ by the subset bound following (17). The sum of variances of the independent retained groups is
$$
\sigma^2 H+O_c(H^{4/5}\log H).
$$
Indeed in (16) the total leading contribution of pairs with an omitted endpoint is $O_c(1+\sum_{k\text{ omitted}}1/k)$, by the two one-variable sums used there. For pairs in different kept groups one has $i/k\ll e^{-g}$, giving total leading contribution $O_c(H e^{-g})$ on summing first in $i$. All error terms are absolutely summable.

The classical Berry–Esseen inequality for independent centered variables now gives a normal approximation with error
$O_c(H B^2/H^{3/2})=O_c(H^{-1/10})$
for the independent kept sum at its own standard deviation: each group has third absolute centered moment $O_c(B^3)$ by the block bound. The variance change relative to $\sigma^2H$ costs $O_c(H^{-1/5}\log H)$ in normal distance. The dependence error above is smaller. By Chebyshev the omitted centered sum exceeds $H^{1/2-1/20}$ in absolute value with probability $O_c(H^{-1/10}\log H)$. Bounded normal density and the mean formula yield
$$
d_K\left(\frac{\sum_{k\le N}X_k-\mu H}{\sigma\sqrt H},Z\right)
\ll_c H^{-1/20}. \tag{18}
$$
The finite initial terms can now be restored at cost $O_c(H^{-1/2})$.

### Transfer

Use the arithmetic cutoff of §2, giving $H=\log N=J+O(J/L)$. Compare the infinite prime and Poisson models for $k\ge K=\lceil J^2\rceil$ by (6). The expected contribution from earlier ranks in either model is $O_c(1+\log K)$ by (5) and (13), so the probability that it exceeds $J^{1/2-1/20}$ is $O_c((1+\log J)J^{-9/20})$ by Markov. The probability of an omitted arithmetic endpoint hit is $O(J/\sqrt L)$. These errors, together with (18) and the deterministic change of centering and scale from $H$ to $J$, prove (2)–(3). In particular the weighted normal order in 1979 has constant $\rho$.

## 6. Subcritical shrinking windows

Let $0<\beta<1/2$, $2\alpha_k=c k^{-\beta}$, and $\delta=1/2-\beta$. For the Poisson count through $N$, discard finitely many initial indices as before. Its $r$th falling factorial moment is $r!$ times the sum over ordered ranks $k_1<\cdots<k_r\le N$ of their joint hit probabilities. With $k_0=0$, each summand is bounded by
$$
C_c^r\prod_{i=1}^r k_i^{-\beta}(k_i-k_{i-1})^{-1/2}
 \le C_c^r\prod_{i=1}^r(k_i-k_{i-1})^{\delta-1}
$$
by (13). After division by $N^{r\delta}$ the part with any gap below $\epsilon N$ is therefore $O_{r,c,\beta}(\epsilon^\delta)$. For the remaining ranks (13) gives uniform asymptotic equivalence to the first product with prefactor $(c\rho)^r$. Taking Riemann sums then letting $\epsilon\downarrow0$ gives normalized factorial moment limit
$$
r!(c\rho)^r \int_{0<t_1<\cdots<t_r<1}
 \prod_{i=1}^r t_i^{-\beta}(t_i-t_{i-1})^{-1/2}\,dt_1\cdots dt_r
\quad(t_0=0).
$$
Substitute $s_i=t_i/t_{i+1}$ for $i<r$, $s_r=t_r$. The Jacobian is $\prod_i s_i^{i-1}$, and the resulting integrand including this Jacobian is
$\prod_i s_i^{i\delta-1}\prod_{i<r}(1-s_i)^{-1/2}$,
giving (4). The ordinary moments have the same normalized limits since lower factorial moments have strictly smaller order. These limits are at most $r!C_{\beta,c}^r$, by the gap bound, so determine a unique probability law (there is an exponential moment near zero). Existence and convergence follow by tightness from the first moment and uniform integrability of each power from the next one.

Finally use the arithmetic cutoff and (6), taking for example $K=\lceil 4J\rceil$ and dropping the first $K$ terms. The deterministic losses at either end are $O(J)=o(L^\delta)$, the coupling error tends to zero and $N\sim L$. This proves (4).
