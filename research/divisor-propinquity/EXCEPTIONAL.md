# The logarithmic exponent of the exceptional set in the Maier–Tenenbaum theorem

Research draft. Proposed proof, not externally reviewed. This is a rare-event complement to the [typical-scale proof](PROOF.md) and [microscopic limit law](POISSON.md).

For every fixed $b>0$ let
$$
R_b(N)=\#\{1\le n\le N:\ \text{there are no divisors }d<d'\text{ of }n
\text{ with } \log(d'/d)\le b\}.
$$
Set
$$
\lambda=\frac1{\log 3},\qquad s=\frac{\log\log3}{\log3},\qquad
\beta=1-\lambda-s=0.00415\ldots .
$$

**Theorem.** For large $N$,
$$
\frac{N}{(\log N)^\beta(\log\log N)^8}
\ll_b R_b(N)\ll_b \frac{N(\log\log N)^2}{(\log N)^\beta}. \tag{1}
$$
In particular the logarithmic exponent is exactly $\beta$. The same exponent holds with a strict inequality in the excluded ratio condition, by comparison using $b/2$ and $b$.

For $b=\log2$, see the bounds attributed to André Stef's thesis in [Tenenbaum, *Some of Erdős' unconventional problems in number theory, thirty-four years later*, p. 4, equation (8)](https://tenenb.perso.math.cnrs.fr/PPP/Erdos-100.pdf#page=4) and [Stef–Tenenbaum, *Entiers lexicographiques* (1998), p. 3](https://tenenb.perso.math.cnrs.fr/PPP/NbsLexicographiques.pdf#page=3). They record the lower bound with exponent $\beta+o(1)$ and the upper bound $N\exp(-c\sqrt{\log\log N})$. The main result here is the matching **upper exponent**; we include an independent short lower bound for comparison. This is not a new resolution of the original density-one conjecture, settled by Maier and Tenenbaum, nor an asymptotic equivalent.

The key is an energy estimate at the critical change of prime intensity. The normalized energy of a ternary sum distribution is nondecreasing when a prime is added. A fractional power of it, however, becomes a supermartingale after killing close ratios and adding a variance correction. The correction compensates for configurations in which the previous signed sums are spread far beyond the largest individual summand.

## 1. A killed energy inequality

Fix $h>0$ and start at $U>0$. On $(U,\infty)$ take a Poisson process of intensity $\lambda\,dy/y$ with ordered points $y_1<y_2<\cdots$. Say we survive through step $i$ if
$$
\left|\sum_{j\le i}\epsilon_j y_j\right|>h/2
\qquad\text{for all nonzero }\epsilon\in\{-1,0,1\}^i.
$$
Denote this event by $B_i$, with $B_0$ certain. For a fixed realization of the points through step $i$, let $f_i$ be the probability density of the sum with independent uniform ternary signs, plus an independent uniform variable on $[-h/2,h/2]$. Thus $f_0$ is just the box density. Write
$$
E_i=\int f_i^2,\quad L_i=1/E_i,\quad Q_i=3^i h E_i,\qquad
C_i(z)=\int f_i(x)f_i(x+z)\,dx.
$$
For $i\ge1$ put
$$
u=y_i,\quad q=\frac{\operatorname{Var}(f_{i-1})}{u^2},\qquad
\psi(q)=\frac3{100}q^2.
$$
We claim that the following sequence, with $u,q$ updated at each step, is a supermartingale from step one:
$$
H_i=1_{B_i} Q_i^s\left(1+\frac{\lambda L_i}{2u}\psi(q)\right). \tag{2}
$$

Indeed, given the history, the next point $y>u$ has density $(\lambda/u)(y/u)^{-d}$ for $d=1+\lambda$. Adding this point averages three translates of $f_i$, whence
$$
r=\frac{Q_{i+1}}{Q_i}=1+\frac{4C_i(y)+2C_i(2y)}{3E_i}\in[1,3],
\qquad L_{i+1}=\frac{3L_i}r. \tag{3}
$$
In particular $L_i\le3L_{i-1}$. We estimate the three contributions to the one-step change on $B_i$.

**Killing.** If $y-u$ belongs to the positive half of the support of $f_{i-1}$, survival fails, by taking coefficients of opposite sign on $y$ and $u$. Put $A=\operatorname{supp}(f_{i-1})$. The conditional probability of killing is at least
$$
\frac{\lambda}{2u}\int_A(1+|x|/u)^{-d}dx
\ \ge\ \frac{\lambda L_{i-1}}{2u}(1+\sqrt q)^{-d}
\ \ge\ \frac{\lambda L_i}{2u}\frac{1}{3(1+\sqrt q)^2}. \tag{4}
$$
The middle bound follows by Cauchy–Schwarz with $f_{i-1}$ and the square root of the weight, followed by Jensen applied to $(1+z)^{-d/2}$ and $\mathbb E|x|/u\le\sqrt q$ under this centered density. The last step uses $d<2$.

**Energy growth.** Since $r^s\le1+s(r-1)$, the unconditional extra contribution from the power in (2), in units of $Q_i^s$, is bounded by $s\mathbb E(r-1)$ conditionally on the history, even without imposing survival. Let $D_i$ be the difference of two independent samples from $f_i$, so its symmetric density is $C_i$. Changing variables in the two integrals of (3) gives
$$
\mathbb E(r-1)=\frac{\lambda L_i}{2u}\mathbb E\,g(|D_i|/u),
\qquad
g(z)=\frac43 z^{-d}1_{\{z\ge1\}}+\frac13(2/z)^d1_{\{z\ge2\}}
$$
with $g(0)=0$. The final sign difference in $D_i/u$ is an independent integer $j\in[-2,2]$ with probabilities $(3-|j|)/9$. Hence
$$
\mathbb E\,g(|D_i|/u)\le
\sup_{z\ge0}\frac19\sum_{j=-2}^2(3-|j|)g(|z+j|)<0.79. \tag{5}
$$
Here is a direct check. Between successive integers each summand is convex, and at the endpoints its value is no smaller than the one-sided limits. Thus test integer $z$. We have $g(1)=4/3$ and $g(2),g(3),g(4),g(5)$ less than $0.70,0.325,0.19,0.14$ respectively by $d>1.9$ (or raise the individual power comparisons to the tenth power). The averages at $z=0,1,2,3$ are then less than $0.75,0.79,0.63,0.47$ respectively. For $z\ge4$ each term is at most $0.70$ before weighting. Since $s<0.086$, the expected extra contribution is less than $0.068\,\lambda L_i/(2u)$.

**Variance correction.** The next value of the variance parameter is $(q+2/3)(u/y)^2$. In the correction term of $H_{i+1}/Q_i^s$, use (3), $r^{s-1}\le1$, and omit killing. Its expectation is at most
$$
\frac{\lambda L_i}{2u}\frac3{100}(q+2/3)^2\,3\mathbb E(u/y)^5
=\frac{\lambda L_i}{2u}\frac3{100}(q+2/3)^2\,\frac{3\lambda}{5+\lambda}.
$$
The last ratio is less than $0.463$.

It therefore suffices for (2) that for $q\ge0$
$$
\frac{1}{3(1+\sqrt q)^2}+\frac3{100}\left(q^2-0.463(q+2/3)^2\right)-0.068\ge0. \tag{6}
$$
The first summand is convex. Replacing it by its tangent at $q=36/25$ gives a quadratic with leading coefficient $0.01611$, linear coefficient in $(-0.04461,-0.04460)$ and constant term exceeding $0.03226$. Its discriminant is negative, verifying (6) by rational arithmetic. The numerical bounds on the constants above already follow from $1.09861<\log3<1.09862$ and $0.09404<\log\log3<0.09406$, for example by the power series for $2\operatorname{arctanh}((x-1)/(x+1))$. This proves (2), trivially also on $B_i^c$. All quantities are integrable for fixed $i$ since $u\ge U$ and earlier points are at most $u$.

For $U\ge h$, $Q_1=1$ because the three boxes are disjoint up to endpoints, $L_1=3h$ and $q\le1/12$ at step one. We conclude
$$
\mathbb E_\lambda[1_{B_i}Q_i^s]\ll1\qquad(i\ge0). \tag{7}
$$
This is a bound at **each fixed step** under the indicated intensity; no independence of the stopping index used next is assumed.

## 2. Changing back to unit intensity

For large $N$ set
$$
X=\log N,\quad t=\log X,\quad U=t^4,\quad V=X/t^2,\qquad
m=\log(V/U)=t-6\log t.
$$
Take $h=b$ fixed. In the Poisson process on $(U,V]$ of intensity $dy/y$, let $K$ be the number of points. The tail $\Pr_1(K>5t)$ is $O(e^{-2t})$ by the Poisson Chernoff bound. On this interval the likelihood of the unit-intensity law relative to the $\lambda$ law is
$$
e^{-(1-\lambda)m}\lambda^{-K}=e^{-(1-\lambda)m}3^{sK}.
$$
On $K=i$ the support of $f_i$ has length at most $2iV+h$, so by Cauchy–Schwarz
$$
3^i\le Q_i(2iV+h)/h.
$$
Extend the tilted process independently past $V$ so that (7) applies to the first $i$ points without conditioning. Thus
$$
\begin{aligned}
\Pr_1(B_K,\ K\le5t)
&=e^{-(1-\lambda)m}\sum_{0\le i\le5t}
  \mathbb E_\lambda[1_{\{K=i\}}1_{B_i}3^{si}]\\
&\ll_b e^{-(1-\lambda)m}(tV)^s
   \sum_{0\le i\le5t}\mathbb E_\lambda[1_{B_i}Q_i^s]\\
&\ll_b X^{-\beta}t^{1+6(1-\lambda)-s}
\ll_b X^{-\beta}t^2 .
\end{aligned} \tag{8}
$$

## 3. Transfer to integers

Here are details to make the approximation error smaller than the exceptional probability being estimated. For $Y=e^V$ and uniform $n\le N$ let $n_{\le Y}$ denote the part supported on primes at most $Y$. Compare it to $D=\prod_{p\le Y}p^{V_p}$ with independent exponents satisfying $\Pr(V_p\ge j)=p^{-j}$. For any event $\mathcal E$ of the small-prime part,
$$
\Pr(n_{\le Y}\in\mathcal E)\ll \Pr(D\in\mathcal E)+e^{-t^2/2}. \tag{9}
$$
Indeed $\mathbb E n_{\le Y}^{1/V}\le\mathbb E D^{1/V}\ll1$: expand in nonnegative divisor weights and use $\Pr(d\mid n)\le1/d$. The log of the independent expectation is at most a constant times
$$
\sum_{p\le Y}\frac{p^{1/V}-1}p
\ll \frac1V\sum_{p\le Y}\frac{\log p}{p}\ll1 .
$$
Hence $\Pr(n_{\le Y}>\sqrt N)\ll e^{-t^2/2}$. For $d\le\sqrt N$ fixed, the number with $n_{\le Y}=d$ is at most $O(N/(d\log Y))$ by the elementary upper sieve, comparable as an upper bound to $N\Pr(D=d)$ for $Y$-smooth $d$ by Mertens' theorem.

For clarity, to sieve $Z=N/d\ge\sqrt N$ integers for the absence of primes $\le Y$, take $D_0=\sqrt Y$, $G=\sum_{j\le D_0}\mu^2(j)/\varphi(j)\gg\log D_0$ (even the squarefree harmonic sum has this order by the union bound over nontrivial square divisors). Use $a_j=\mu(j)/(\varphi(j)G)$ and $\lambda_f=f\sum_{f\mid j,\,j\le D_0}\mu(j/f)a_j$. Then $\lambda_1=1$, $|\lambda_f|\le f$ and $\sum_{j\mid f,\,f\le D_0}\lambda_f/f=a_j$. The sum of $(\sum_{f\mid n,\,f\le D_0}\lambda_f)^2$ over $n\le Z$ majorizes the sifted count and equals $Z\sum_j\varphi(j)a_j^2+O(D_0^4)=Z/G+O(Y^2)$ by expansion, proving the bound.

In the independent model mark $p$ when $V_p>0$. In $U<\log p\le V$ the marks can be realized by independent Poisson counts of means $\nu_p=-\log(1-1/p)$, marking if positive. The probability of any repeated point is $O(e^{-U})$. Couple these point logarithms to the Poisson process of intensity $dy/y$ in (8). Partition $(U,V]$ into cells of length $b/(20t)$, with a possible shorter last cell. The prime number theorem with the de la Vallée Poussin remainder gives by partial summation
$$
\sum_{\log p\le z}\nu_p=\log z+c_0+O(e^{-c\sqrt z}).
$$
Therefore at each cell the two mean counts differ by $O(e^{-c\sqrt U})$ uniformly. By coupling the smaller Poisson mean as a common part and adding an independent excess, the probability of any unequal cell counts is $O_b(tV e^{-c\sqrt U})=o(e^{-2t})$. On equal counts we may match the points within cells. If $K\le5t$, a signed sum of magnitude $\le b/2$ in the continuous process yields a signed sum of magnitude $\le3b/4$ using distinct marked primes, off the repeat event. A nonzero sign vector on distinct primes gives a nonunit ratio of two coprime divisors, so the corresponding integer is not exceptional. Combining (8)–(9) and the discarded probabilities proves the upper bound in (1).

## 4. A matching lower exponent

Let $k=\lfloor m/\log3\rfloor$. Use $k$ shells
$$
U3^{j-1}<\log p\le U3^j,\qquad 1\le j\le k.
$$
Select $k$ independent primes from their union with probabilities proportional to $1/p$, writing $W$ for the sum of these weights over the union. Each shell has weight $\log3+O(e^{-c\sqrt U})$. Thus $W=k\log3+O(k e^{-c\sqrt U})$, and the shell choices differ in total variation from $k$ uniform independent shell choices by $O(k e^{-c\sqrt U})$.

With probability $\gg1/k$ every initial sequence of $j$ shells has at most $j$ selected primes, counting repetitions. Indeed for uniform choices the count vector is cyclically invariant, and at least one rotation has this property: subtract one from each count, and start after a maximum of the zero-total partial sums. Transfer by the displayed error. Conditional on any such shell choices, list the labels in shell order, retaining original order within shells. For label $i$ in shell $j$ we have $i\le j$. The conditional probability that its logarithm lies in any given interval of length $2b$ is $O_b((U3^{j-1})^{-1})$ by the prime estimate just used, still valid conditioning on all other labels. There are $2\cdot3^{i-1}$ sign vectors with last nonzero sign at $i$. Thus by the union bound the probability of any nonzero signed sum in $[-b,b]$ is $O_b(k/U)=o(1)$ on these shell choices, including any possible repeated label.

For the resulting squarefree products $d$ with no close ratio and the indicated prefix property, summing the ordered sample weights gives
$$
\sum_d\frac1d\gg_b \frac{W^k}{k!\,k}
\gg_b k^{-3/2}\exp(k(1+\log\log3))
\gg_b X^{1-\beta}t^{-6(1-\beta)-3/2}
$$
by Stirling's formula and $k=\lambda m+O(1)$. Each $d$ satisfies $\log d\le kV=o(X)$. Adjoin a prime $p\in(N/(2d),N/d]$; there are $\gg N/(d X)$ choices uniformly by the prime number theorem. Since $p/d\to\infty$ uniformly, this introduces no close pair, and the resulting integers are distinct because $p$ is their largest prime. Summation proves the lower bound of (1).
