# The fixed-interval exponent of the complex divisor function

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r197.md)

For positive **fixed** $a,b$, put
$$
\tau(n,\theta)=\sum_{d\mid n} d^{i\theta},\qquad
M_n(a,b)=\max_{a\le\theta\le a+b}|\tau(n,\theta)|.
$$
Hall and Tenenbaum, *Divisors* (1988), §3.2, asked for the infimum $\lambda(a,b)$ of $\lambda$ such that $M_n(a,b)<\tau(n)^\lambda$ on a set of natural density one. See [Tenenbaum (2005), pp. 1–3](https://tenenb.perso.math.cnrs.fr/PPP/Ecart_quad%2C2.pdf#page=2) for this formulation and the earlier bounds. The constant below is **Hall's upper bound**, not a new candidate. Our contribution is the matching lower bound for every fixed interval away from zero.

Use natural logarithms and put
$$
g(u)=|1+e^{iu}|,\qquad
F(s)=\int_0^{2\pi}g(u)^s\frac{du}{2\pi}
=\frac{2^s\Gamma((1+s)/2)}{\sqrt\pi\Gamma(1+s/2)},\qquad
m(s)=(\log F)'(s),\quad I(s)=s m(s)-\log F(s).
$$
Let $v$ be the unique positive solution of $I(v)=1$. In fact $I(2)=1-\log 2$, $I'(s)$ is $s$ times the positive variance of $\log g$ under the $g^s$ tilt, and $I(s)=\frac12\log s+O(1)$ at infinity by Stirling's formula (or the gamma and digamma expansions).

**Theorem.** For each $a,b>0$,
$$
\boxed{\displaystyle \lambda(a,b)=\frac{m(v)}{\log 2}=0.941190945\ldots.}
$$
More precisely, if $n$ is uniform in $[1,N]\cap\mathbb Z$ and $t=\log\log N$, then
$$
\log M_n(a,b)=m(v)t+o_{\mathbb P}(t).
$$
Here $v=11.74564\ldots$. The theorem does not assert the strict upper inequality at the infimum or uniformity for moving intervals.

## 1. Separating the prime scales

Write $X=\log N$ and let
$$
j_0=\lceil4\log t\rceil,\qquad
j_1=\lfloor t-4\log t\rfloor-1,\qquad
Y=\exp(e^{j_0}),\qquad R=\exp(e^{j_1+1}).
$$
Thus $\log Y\asymp t^4$ and $\log R\asymp X/t^4$. We use the independent model for the primes through $R$, keeping the few primes outside this range adversarial.

Here are elementary details of the approximation. For $p\le R$ the joint law of the valuations is at total variation distance $o(1)$ from independent $V_p$ with $\mathbb P(V_p\ge h)=p^{-h}$, $h\ge 0$. Indeed write $n_R=\prod_{p\le R} p^{\nu_p(n)}$. The number of distinct primes up to $R$ present in $n$ has mean $t+O(\log t)$ and variance $O(t)$ by Mertens' theorem, $\mathbb P(pq\mid n)\le1/(pq)$ for distinct primes, and total rounding error $O(R/N)$ in its mean. Expected excess multiplicity is bounded by $\sum_p 1/(p(p-1))$. These estimates hold also in the independent model, so $\Omega(n_R)>2t$ is negligible in either law.

For an $R$-smooth $m$ with $\Omega(m)\le 2t$, the event $n_R=m$ asks for $m\mid n$ and no $p\le R$ dividing $n/m$. In inclusion-exclusion through $J=2\lceil 50t\rceil$ terms in the number of excluded primes, each model has Bonferroni remainder bounded by
$$
m^{-1}\frac{(\sum_{p\le R}1/p)^{J+1}}{(J+1)!}.
$$
The sum over $m$ is $o(1)$ by Mertens' product theorem and Stirling, since $\sum_m 1/m\ll X$ for $R$-smooth $m$. The retained terms differ only by floor errors, at most $O((J+1)R^{2t+J}/N)=o(1)$ in total.

Keep the small-prime core $c=\prod_{p\le Y}p^{V_p}$ as is. For $Y<p\le R$ replace the multiplicities by independent Poisson variables of means $1/p$, with total variation error $O(\sum_{p>Y}p^{-2})=o(1)$; repeated labels occur with probability $o(1)$. We first work with their product of simple factors $g(\theta\log p)$ and return to the integers on the event of no repetitions in this range.

Group the medium labels by shells $e^j<\log p\le e^{j+1}$, $j_0\le j\le j_1$. The shell counts $k_j$ are independent Poisson, with means $1+O(\exp(-c_1 e^{j/2}))$ by the classical prime number theorem with remainder. Conditional on the counts, the logarithms $x_i=\log p_i$ are independent, drawn in their shells with weights proportional to $1/p$. For fixed $\epsilon>0$, with probability $1-o(1)$,
$$
|k-t|\le t^{2/3},\quad k=\sum_j k_j,\qquad
\max_j k_j\le \log t,\qquad
K_j:=\sum_{h=j_0}^j k_h
\le(1+\epsilon)(j-j_0+1)+\tfrac14\log t\quad\text{for all }j.
\tag{1}
$$
The first two follow from the total variance and a Poisson tail union bound. For the third, apply the exponential moment at a small fixed $u>0$ with $e^u-1<(1+\epsilon)u$; the sum of the resulting bounds is $O_\epsilon(t^{-u/4})$ by a geometric series.

Also $\Omega(c)\le20\log t$ with probability $1-o(1)$, by the same distinct-prime variance and bounded excess estimates (mean distinct count $4\log t+O(1)$). In the actual integer the residual part $r=\prod_{p>R}p^{\nu_p(n)}$ likewise satisfies $\Omega(r)\le20\log t$ with probability $1-o(1)$: the distinct count has mean $4\log t+O(1)$ and variance $O(\log t)$ using $\sum_{R<p\le N}1/p=4\log t+O(1)$, total mean rounding error $\le 1$, and the same pair upper bound. In particular
$$
\log \tau(n)=(\log 2)t+o_{\mathbb P}(t).
\tag{2}
$$

## 2. One-frequency estimates and the upper bound

In the independent model condition throughout on a profile satisfying (1) and a core satisfying the stated size bound. All subsequent model estimates are uniform under this conditioning. A single shell label $x$ satisfies, for every $A>0$,
$$
\mathbb E_j f(x)=\int_{e^j}^{e^{j+1}} f(x)\frac{dx}{x}+O_A(X^{-A})
\tag{3}
$$
for uniformly bounded functions of bounded Lipschitz constant. Indeed partial summation against the prime number theorem with classical remainder gives an error $O(\exp(O(j)-c_2 e^{j/2}))$ before normalization, also with $f=1$, which suffices since $e^{j_0/2}\ge t^2$. For a fixed bounded Lipschitz periodic $f_0$, taking $f(x)=f_0(\theta x)$ with $\theta\in[a,a+b]$ gives the period mean plus $O_a(e^{-j})+O_A(X^{-A})$ by the bounded primitive of the centered periodic function. Such errors sum to $o(1)$ over the labels.

For completeness we recover the upper exponent. Put $D(\theta)=\prod_{i=1}^k g(\theta x_i)^v$. A nonnegative differentiable function on $[a,a+b]$ has supremum at most its average plus the integral of its absolute derivative. By independence, (3), $x_i\le X$ and boundedness of $(g^v)'$,
$$
\mathbb E\sup D \ll_{a,b,v}(1+kX) F(v)^k .
$$
This uses a sum of $k$ derivative terms, with the other factors averaged independently. By Markov's inequality and (1), with probability $1-o(1)$ the logarithm of the maximum of the medium product $\prod_i g(\theta x_i)$ is at most
$$
\frac{1+\log F(v)}v\,t+o(t)=m(v)t+o(t).
$$
The core and residual each cost at most $2^{20\log t}$ multiplicatively, so this transfers to the actual integer.

## 3. A tilted mass with a prefix restriction

Fix $2<s<v$. Choose $\epsilon,\eta$ with $(1+\epsilon)I(s)<\eta<1$, using this $\epsilon$ in (1). On the interior interval $J'=[a+b/4,a+3b/4]$ use normalized Lebesgue measure $\nu$. Define
$$
w(u)=g(u)^s/F(s),\qquad
W_j(\theta)=\prod_{i:\,x_i\le e^{j+1}}w(\theta x_i),\qquad
W=W_{j_1}.
$$
The functions $w$, $w(\log g)^h$ for $h=1,2$ (extended by zero), and $w^{1+\xi}$ for small fixed $\xi>0$ are bounded Lipschitz. In particular $\mathbb E W_j=1+o(1)$ uniformly. At any fixed $\theta$, tilt the label law by $W/\mathbb E W$; the labels remain independent.

Under this tilt, the sum of the $\log g(\theta x_i)$ has mean $k m(s)+o(1)$ and variance $O(t)$ by (3). The tilted probability that any $g(\theta x_i)<t^{-3}$ is $O(k t^{-3s})$. Finally, choose $\epsilon'>0$ so that $(1+\epsilon)(I(s)+\epsilon')<\eta$. For sufficiently small fixed $\xi>0$,
$$
\log \int_0^{2\pi} w(u)^{1+\xi}\frac{du}{2\pi}
\le \xi (I(s)+\epsilon'),
$$
by differentiation at $\xi=0$. Thus under the tilt
$$
\mathbb E_* W_j^\xi \le (1+o(1))\exp\{\xi (I(s)+\epsilon')K_j\}.
$$
By (1), Markov and a geometric sum, with tilted probability $1-o(1)$ all the restrictions
$$
W_j(\theta)\le t\exp\{\eta(j-j_0+1)\},\qquad j_0\le j\le j_1
\tag{4}
$$
hold: the error is $O(t^{-\xi(1-(I(s)+\epsilon')/4)})$.

For each exact power $p^h\parallel c$, set
$$
G_{p,h}(\theta)=\left|\sum_{q=0}^h e^{iq\theta\log p}\right|.
$$
This is at least $|\sin((h+1)\theta\log p/2)|$, also at removable singularities. Thus on any interval of length $L>0$ the relative measure where $G_{p,h}<z$, $0<z<1/2$, is
$$
\ll z\left(1+\frac1{L(h+1)\log p}\right).
\tag{5}
$$
Exclude from $J'$ all $\theta$ where a core factor is below $t^{-3}$, discarding $o(1)$ of its measure.

Call $\theta$ good if it survives this exclusion, satisfies (4), all medium factors are at least $t^{-3}$, and
$$
\left|\sum_i\log g(\theta x_i)-k m(s)\right|\le t^{2/3}.
$$
The tilted estimates, Chebyshev's inequality and integration over $\theta$ give
$$
Z=\int_{J'} W(\theta)\mathbf 1_{\{\theta\ {\rm good}\}}\,d\nu(\theta),\qquad
\mathbb E Z=1+o(1).
\tag{6}
$$

## 4. Second moment, including rational resonances

For $(\theta,\phi)\in J'^2$ put
$$
\rho=\min\left(1,\inf_{u,v'\in\mathbb Z\setminus\{0\}}
 |u\theta+v'\phi|\,|uv'|^2\right),\qquad B=\log(1/\rho).
$$
A union bound on strips gives
$$
(\nu\times\nu)(B\ge z)\ll_b e^{-z}\qquad(z>0),
\tag{7}
$$
by summing $1/(|u|^2|v'|^3)$ (enlarge the strip widths by a factor two for an unattained infimum). Hence $B<\infty$ almost everywhere. In particular near-rational slopes, not just near-diagonal pairs, are included.

Since $s>2$, $w$ is $C^2$ and its Fourier coefficients are $O_s((1+|u|)^{-2})$ with constant coefficient 1. For one shell,
$$
\mathbb E_j[w(\theta x)w(\phi x)]
=1+O_{a,b,s}(e^{-(j-B)/4}+X^{-2}).
\tag{8}
$$
Indeed apply (3) to the whole Lipschitz product, then expand only the integral. A nonzero frequency $\omega$ gives an integral bounded by $\min(1,C e^{-j}/|\omega|)$. For $uv'\ne0$ use the one-quarter power bound and $|u\theta+v'\phi|\ge e^{-B}|uv'|^{-2}$; the remaining series of absolute values is bounded by a constant times $\sum |uv'|^{-3/2}$. Single nonzero indices use $\theta,\phi\ge a$.

Set $l=\lceil B+12\log\log t\rceil$. The product of the expectations (8) over all labels in shells $j>l$ is $1+o(1)$ uniformly: by (1) its total error is $O(\log t\,e^{-(l-B)/4}+t X^{-2})=o(1)$. For $l<j_0$ this bounds the entire second-moment integrand from above upon dropping both indicators. For $l\ge j_0$, bound the prefix product at $\theta$ through $j=\min(l,j_1)$ by (4) before dropping both indicators. The prefix at $\phi$ has expectation $1+o(1)$ and is independent of the later labels. Thus the total integrated contribution for $l\ge j_0$ is
$$
\ll t\int_{B\ge j_0-12\log\log t-1}
   e^{\eta(B+12\log\log t+2-j_0)}\,d(\nu\times\nu)
\ll t e^{-j_0}(\log t)^{12}=o(1),
$$
using (7) and $\eta<1$. This proves $\mathbb E Z^2\le 1+o(1)$. Together with (6), it gives $Z\to1$ in probability: a good frequency exists with probability tending to one, not merely bounded away from zero.

## 5. Restoring the residual primes

The existence of a good frequency depends only on the primes up to $R$ and transfers, with probability $1-o(1)$, to actual integers by Section 1. We may also require the residual multiplicity bound. Fix such an integer and a good $\theta$. On the interval of radius $1/(Xt^{10})$ about $\theta$, contained in $[a,a+b]$ for large $N$, each core or medium factor varies by at most $t^{-8}$: its Lipschitz constant is at most $h(h+1)\log p/2$ and $h\le 20\log t$ here. As the factors are initially at least $t^{-3}$ and number $O(t)$, the product changes by a relative $o(1)$.

For a residual factor $p^h$ one has $\log p\gg X/t^4$. By (5) the relative measure in this tiny interval where it falls below $t^{-20}$ is $O(t^{-20}(1+t^{14}))$. Even after taking the union over all residual factors it is $o(1)$. Hence there is a shift preserving the core and medium products up to relative $o(1)$ and losing at most $\exp(O((\log t)^2))$ from the core and residual factors combined. No conditional independence of residual primes was used.

Thus $\log M_n(a,b)\ge m(s)t-o(t)$ with probability $1-o(1)$ for every fixed $s\in(2,v)$. Letting $s$ approach $v$ proves the theorem together with the upper bound and (2). In particular for each $\lambda$ strictly below the displayed answer the proposed upper inequality fails on a density-one set, and for each $\lambda$ strictly above it the inequality holds on such a set.

## Prior work and what is new

Sections 3–5 supply the matching lower exponent on each fixed interval; the upper exponent is credited below.

- R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90 (1988), §3.2, as recorded in the 2005 reference above.
- R. R. Hall, [Uniform upper bounds for the complex divisor function](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/uniform-upper-bounds-for-the-complex-divisor-function/772681EEE915A621E048396F24442F00), *Math. Proc. Cambridge Philos. Soc.* 108 (1990), 421–427: the upper exponent used here.
- R. R. Hall, [Ω theorems for the complex divisor function](https://doi.org/10.1017/S030500410007198X), ibid. 115 (1994), 145–157, and G. Tenenbaum, [Sur l'écart quadratique moyen des diviseurs d'un entier normal, 2](https://tenenb.perso.math.cnrs.fr/PPP/Ecart_quad%2C2.pdf), ibid. 138 (2005). The latter distinguishes growing-interval mean squares from the fixed-interval infimum and records lower bounds $1/2$ in Corollaries 1.6 and 1.7, as well as Hall's constant.

## Reproducibility

The equation $I(v)=1$ defines the constant exactly. The decimal expansions are illustrative; no numerical estimate is needed in the proof.
