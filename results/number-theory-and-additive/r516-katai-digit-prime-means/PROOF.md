# Which digit products have a nonzero mean over the primes?

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r516.md). This is not peer review or formal verification.



## 1. Statement and source conventions

Let $q\ge2$ be any fixed integer, $e(t)=\exp(2\pi i t)$, and use the usual
definition of a $q$-multiplicative function:
$$
 g(0)=1,\qquad
 g(n)=\prod_{j\ge0}g_j(a_j),\qquad
 g_j(a)=g(aq^j),\qquad n=\sum_{j\ge0}a_jq^j,\quad 0\le a_j<q.
$$
Factors at zero digits are 1. For such a function $h$ put
$$
 K_0(h)=\frac1{\varphi(q)}\sum_{\substack{0\le a<q\\(a,q)=1}}h_0(a),
 \qquad K_j(h)=\frac1q\sum_{0\le a<q}h_j(a)\quad(j\ge1).
$$

**Theorem.** Suppose $|g|=1$. The limit
$$
 \lim_{x\to\infty}\frac1{\pi(x)}\sum_{p\le x}g(p)
$$
exists and is nonzero if and only if there is a reduced rational $a/r$
modulo 1, with $r$ squarefree and coprime to $q$ (allow $0/1$), such that
$h(n)=e(-an/r)g(n)$ satisfies
$$
 K_j(h)\ne0\quad(j\ge0),\qquad
 \sum_{j\ge1}(K_j(h)-1)\ \text{converges in }\mathbb C.                 \tag{1}
$$
Then the limit equals
$$
 \frac{\mu(r)}{\varphi(r)}\,K_0(h)\prod_{j\ge1}K_j(h).                \tag{2}
$$
Convergence in (1) need not be absolute. We do not assert that every
function failing this test has a prime mean, or that cancellation holds
at every scale in the absence of a rational resonance.

[Kátai, *Some old and new problems on arithmetical functions* (2023),
§6, Conjecture 5](https://ac.inf.elte.hu/Vol_055_2023/133_55.pdf#page=13)
proposes just the untwisted criterion. We read the word
$q$-multiplicative in its standard sense as in
[Kátai, Phong and Thanh (2014), p.254](https://ac.inf.elte.hu/Vol_043_2014/253_43.pdf#page=2);
the displayed sum instead of product on p.144 of the 2023 paper would
at $n=q$ imply $g(0)=0$, incompatible with modulus one.
Even with the product convention, for odd $q$ the function $(-1)^n$
has prime mean $-1$ and $K_0=0$. The main point here is necessity:
no further obstruction besides the rational twist is needed. Rational phases were already explicit in [Kátai (2006), §3, Conjecture 7](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1511-15.pdf#page=4), which asks a different all-scale zero-mean equivalence. The latter fails literally: for odd $q$, $g(n)=e(n/4)$ has zero prime mean but correlation at $-1/4$ on $(n,q)=1$ has density $\varphi(q)/q$. No general zero-mean equivalence is asserted here. His Conjecture 10 (p. 125) already poses the unit-valued fixed-prime consequence below.

**Fixed-value consequence (Kátai–Phong).** For arbitrary complex-valued
$q$-multiplicative $g$, if $g(p)=1$ for every prime, then $g(qm)=1$
for all $m$, $g(qm+b)=g(b)$ for $0\le b<q$, and $g(n)=1$ whenever
$(n,q)=1$. This is Conjecture 1 in
[Phong–Szeidl (2020), p.180](https://ac.inf.elte.hu/Vol_051_2020/179_51.pdf#page=2),
where Theorem 1 treats $2\le q\le50$ and the final remark (p. 190) says that the computation can be extended to $q\le591$. For context,
[Indlekofer–Kátai (2001)](https://doi.org/10.1023/A:1015240406001)
announce in the abstract a bounded-power conclusion for unit-valued
functions eventually constant at the primes.

Indeed, for $|g|=1$ prime mean 1 forces $\varphi(r)=1$ and equality
in all local triangle inequalities in (2). Thus $h_j(a)=1$ for
$j\ge1$ and $h_0$ is constant on units. If $r=2$ then $q$ is odd and
$h_0=-1$ on units, so $g(2)=-1$, impossible. For $r=1$ this proves
the assertion. In general every digit at a position $j\ge1$ occurs
in some prime (take the class $1+bq^j\bmod q^{j+1}$), and likewise
every units digit coprime to $q$, by Dirichlet's theorem. Those digit
factors cannot vanish. Replace any zero digit factors at position 0
by 1, which does not affect any prime. Apply the unit-valued assertion
to the products formed from the phases and, separately for each real
$t$, from the digit moduli raised to $it$. This proves the required
equalities, since the original nonunit last digits are unrestricted
except by the given prime data.

## 2. Resonance suffices for a formula

For $I=[b,b+\ell)$ an interval of digit indices define
$$
 P_I(\theta)=q^{-\ell}\sum_{0\le n<q^\ell}g(q^b n)e(-n\theta),
 \qquad D_I=\sup_{\theta\in\mathbb R/\mathbb Z}|P_I(\theta)|.
$$
By digit factorization $P_{I\cup I'}(\theta)=P_I(\theta)P_{I'}(q^\ell\theta)$
when $I'$ follows $I$ immediately. In particular $D_I\le1$.

Say there is resonance if for some rational $\alpha$,
$$
 \lim_{L\to\infty}|P_{[0,L)}(\alpha)|>0.                              \tag{3}
$$
The limit always exists by monotonicity. Remove the part of the
denominator supported on primes dividing $q$ by writing
$\alpha=a/r+c/q^b$ with $(r,q)=1$, $(a,r)=1$. Then $h(n)=g(n)e(-an/r)$
satisfies
$$
 \sum_{j\ge1}(1-|K_j(h)|)<\infty,                                    \tag{4}
$$
since for $j\ge\max(1,b)$ the local factors of (3) have precisely
these moduli. Condition (1) also implies (4), without using (3).
For short write $K_j=K_j(h)$. The identity
$1-|K_j|^2=(2q^2)^{-1}\sum_{a,b<q}|h_j(a)-h_j(b)|^2$
and $h_j(0)=1$ imply $\sum_{j\ge1}|K_j-1|^2<\infty$ under (4).

For every reduced $a/r$ with $(r,q)=1$ satisfying (4), if
$q^{L-1}\le x<q^L$, then
$$
 \frac1{\pi(x)}\sum_{p\le x}g(p)
 =\frac{\mu(r)}{\varphi(r)} K_0\prod_{1\le j<L} K_j+o(1).             \tag{5}
$$
Here and below $p$ runs over primes. To prove this fix a sufficiently
large $b$ and replace digit products of $h$ on $[b,L)$ by their
uniform means, splitting the interval at $\lfloor L/2\rfloor$.
For each of these two pieces the mean square error over uniform
digits is
$1-\prod |K_j|^2\le 2\sum_{j\ge b}(1-|K_j|)$.
The distribution of the lower half of the digits on primes $p\le x$
is bounded above by $O_q(1)$ times uniform measure by Brun–Titchmarsh
in classes modulo $q^{\lfloor L/2\rfloor}$, apart from the finitely many
primes dividing $q$. The analogous bound for the upper half follows
from Brun–Titchmarsh in intervals of length $q^{\lfloor L/2\rfloor}$
(use the full interval even for a partially used piece).
Thus the average absolute replacement error on primes is
$O_q((\sum_{j\ge b}(1-|K_j|))^{1/2})+o(1)$. For fixed $b$ the
remaining periodic average follows from the prime number theorem
in progressions modulo $rq^b$ and the Chinese remainder theorem:
the reduced-class mean of $e(an/r)$ is $\mu(r)/\varphi(r)$ and that
of the first $b$ digits of $h$ is $K_0\prod_{1\le j<b}K_j$.
Let $b\to\infty$ after $x\to\infty$.

Consequently (1) with $r$ as in the theorem implies (2) by the
logarithm expansion at 1. Conversely, if the limit is nonzero and
(3) holds, then (5) forces $\mu(r)\ne0$, all $K_j\ne0$, and convergence
of the product to a nonzero value. This implies convergence of the
series in (1): late partial products lie in a single small disk
avoiding 0, so successive differences of a continuous logarithm
equal the principal logarithms of the successive factors, and
the quadratic errors are summable. It remains to deduce (3) from
existence of a nonzero limit.

## 3. One central digit block suffices for prime cancellation

Take $X=q^{2J}$, $\rho=\lfloor J/10000\rfloor$, $R=q^\rho$,
$$
 d=q^J/R^3,\qquad D=q^J R^2,\qquad T=D/d=R^5,\qquad B=R^3,
 \qquad I=[J-3\rho,J).
$$
We prove that for every fixed $\delta>0$, along any subsequence with
$D_I\le X^{-\delta}$ we have
$$
 \sum_n \Lambda(n)g(n)w(n/X)=o(X)                                    \tag{6}
$$
for fixed smooth $w$ supported inside $(1/2,1)$. This is incompatible
with a nonzero limiting prime mean: take $w\ge0$ with positive integral,
use partial summation and discard prime powers of exponent at least two.

This step uses the digital carry and bilinear strategy of
[Mauduit–Rivat (2015), Definitions 1–2, Theorem 1 and §§5–6](https://ems.press/content/serial-article-files/32075).
Their Fourier condition concerns a family of shifted blocks. Here
we need only one block at the square-root scale: **both** differencing
shifts will act on the longer variable, and at different scales.

Use Vaughan's identity with $U=V=X^{1/16}$:
$$
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
 -(\mu_{\le U}*\Lambda_{\le V})*1+(\mu_{>U}*1)*\Lambda_{>V}.
$$
Subscripts restrict support and $*$ denotes Dirichlet convolution.
The first term contributes zero. All coefficients besides $g$ and
the smooth weight can be bounded by $X^{o(1)}$ by the divisor bound.

### 3a. Type I

For $m\le X^{1/8}$, expand $1_{m\mid k}$ into its $m$ additive
characters. Fourier inversion of $w(k/X)$ reduces the type I bound,
up to $X^{1+o(1)}$, to bounding uniformly in $\beta$
$$
 \sum_{m\le X^{1/8}}\frac1m\sum_{a\bmod m}|P_{[0,2J)}(a/m+\beta)|.
$$
The logarithm of $k/m$ is handled by the same argument with $w(u)$
and $w(u)\log u$. Reduce fractions and group denominators in
$[C,2C)$ dyadically, giving weight $O((\log X)/C)$ per reduced
fraction. Use the first $\ell$ digits with
$4C^2\le q^\ell<4q C^2$ and the disjoint block $I$, bounding all
other factors by 1. The low-digit polynomial has sum of squares
$O(1)$ on the shifted fractions by the additive large sieve
(spacing $\ge1/(4C^2)$, coefficient square sum $q^{-\ell}$).
The sum of its absolute values is therefore $O(C)$.
The block $I$ contributes $\le X^{-\delta}$ pointwise. This gives
a power saving after summing the denominator ranges.

### 3b. Type II: differencing

In the last convolution split the variables into dyadic intervals
$[M,2M),[N,2N)$, naming the shorter one $M$. We can restrict to
$$
 X/8\le MN\le X,\qquad X^{1/16}/2\le M\le N.
$$
Mellin inversion of $w(mn/X)$ separates the two variables with
integrable transform, so it suffices to save a fixed power over
$MN$ in $\sum_{m,n}a_m b_n g(mn)$, $|a_m|,|b_n|\le1$; the
$X^{o(1)}$ bounds above and dyadic splitting then cost negligibly.
Intervals may be kept full by extending coefficients by zero.

Set $K=q^{J-\lfloor\log_q M\rfloor}$, so $\sqrt X\le MK<q\sqrt X$.
First apply Cauchy in $m$ to remove $a_m$ and van der Corput in
$n$ with shifts $rK$, $1\le r\le R$. For fixed $r$ replace the pair
$$
 g(m(n+rK))\overline{g(mn)}
$$
by its digit factors below $D$. This costs $O_q(X^{o(1)}/R)$
in normalized average: the increment is at most $2q\sqrt X R$,
and a change in higher digits requires $mn$ to lie within that
distance below a multiple of $D$. There are $O_q(X/R)$ such integers
up to $4X$, each with $X^{o(1)}$ factorizations. Square using Cauchy
over the shifts and over $m$, and apply van der Corput in $n$ again,
this time with shifts $sd$, $1\le s\le R$. Both maximal shifts are
$o(N)$. In the four resulting factors, digits below $d$ now cancel
exactly because the second shift in the product is $msd$.

More explicitly, put $F_j=g(dj)$ for $0\le j<T$, extend periodically,
and write $F(z)=F_{\lfloor Tz\rfloor}$ and
$$
 G(z,u,v)=F(z)\overline{F(z+u)F(z+v)}F(z+u+v).
$$
The fourth power of the normalized bilinear sum in absolute value
is bounded up to constants by
$$
 \frac{X^{o(1)}}R+
 \frac1{R^2}\sum_{1\le r,s\le R}\frac1N\sum_{N\le n<2N}
 \left|\frac1M\sum_{M\le m<2M}
 G\left(\frac{mn}D,\frac{mrK}D,\frac{ms}T\right)\right|.              \tag{7}
$$
Indeed each differencing uses
$|N^{-1}\sum c_n|^2\ll R^{-1}+R^{-1}\sum_{t=1}^R
|N^{-1}\sum_n c_{n+tk}\overline{c_n}|$ for $|c_n|\le1$ supported
in the interval, $kR\le N$. The absolute values on shift correlations
can be taken **after** averaging in $m$, by retaining real parts and
the weights $1-t/(R+1)$ in the usual proof by shifted Cauchy.
After the second step the remaining $b$-factors, including any
boundary restrictions, depend only on $n,r,s$ and can be dropped
inside the triangle bound in (7).

### 3c. The long-variable average and the short autocorrelation

We approximate the inner $m$-average in (7). Outside an exceptional
set of $O(NR^{-60})$ integers $n$ we have
$$
 \|hn/d\|\ge R^{-100}\qquad(1\le h\le R^{30}).
$$
Indeed $N\ge d$, $d\ge R^{9997}$, and in a complete period the
exceptional proportion for a given $h$ is at most
$2R^{-100}+O((h,d)/d)$. For the remaining $n$, write
$A=MrK/D\in[r/R^2,qr/R^2]$.
Uniformly in $r,s$, the $m$-average equals
$$
 \frac1T\sum_{a\bmod T}\frac1A\int_A^{2A}\int_0^1
 G(z,u,as/T)\,dz\,du+O_q(R^{-5}).                                  \tag{8}
$$
Here is a discrepancy check. Split $m$ into classes $a\bmod T$,
and $u=mrK/D$ into intervals of length at most $R^{-20}$ on
$[A,2A]$ using $O_q(R^{20})$ intervals. Within a cell, $z=mn/D$
runs in a progression of step $n/d$; on $Y$ terms the discrepancy
in count on any interval is
$O(YR^{-30}+R^{100}\log R)$ by Erdős–Turán and geometric summation.
Freeze $u$ in its interval. The step function in $z$ then has $O(T)$
cuts, and moving $u$ changes its values only on $O(T)$ intervals
of total length $O(TR^{-20})$. Hence the total error after division
by $M$ is
$$
 \ll_q T R^{-20}+T R^{-30}
       +T^2 R^{20}R^{100}(\log R)/M.
$$
Replacing each cell count by $M/T$ times its $u$-length divided by
$A$ costs $O_q(TR^{20}/M)$ and unfreezing under the integral costs
$O(TR^{-20})$. These errors suffice since $M\ge R^{1249}$ for large $J$.

Set $b=(s,T)$. Averaging $as$ modulo $T$ gives the uniform measure
on multiples of $b$. For $u=(t+\xi)/T$ with $t$ integral and
$0\le\xi<1$, the averages over $z,a$ in (8) are
$(1-\xi)C_b(t)+\xi C_b(t+1)$, where
$$
 C_b(t)=\frac1b\sum_{c\bmod b}
 \left|\frac bT\sum_{\substack{0\le j<T\\j\equiv c\bmod b}}
                   F_j\overline{F_{j+t}}\right|^2
 =\sum_{\lambda\bmod b}\left|\frac1T\sum_{0\le j<T}
                 F_j\overline{F_{j+t}}e(\lambda j/b)\right|^2 .
$$
This follows by conditioning on the fractional part of $Tz$
and then on $\lfloor Tz\rfloor\bmod b$; the second equality is
finite Parseval. Since $AT\ge R^3=B$, the integral is at most
a constant times the average of $C_b(t)$ over a consecutive interval
of $H\ge B$ integers, $H\le AT+3$.

For any such interval, the average is $\ll b D_I^2$. In fact,
for each $\lambda$ split $j$ into the consecutive aligned blocks
of length $B$ and apply Cauchy to their average. On each block,
$F_{iB+k}=g(diB)g(dk)$ for $0\le k<B$. The Fourier polynomial
of this block with the additional exponential has supremum at
most $BD_I$. In the other factor keep only the at most $H+B$
indices $iB+k+t$ relevant to this block, using the periodic extension.
Extending the sum of squared correlations to all integer shifts
for these two finite strings, Parseval on the circle bounds it
by $(BD_I)^2(H+B)$. Divide by $B^2 H$ and sum over $\lambda$.
Finally
$$
 \frac1R\sum_{s=1}^R(s,T)\le\sum_{b\mid T}\frac bR\lfloor R/b\rfloor
 \le\tau(T)=X^{o(1)}.
$$
Thus (7) is $\ll_q X^{o(1)}(R^{-1}+D_I^2)$, proving the required
power saving and (6).

## 4. The alternative: small Fourier mass on selected scales

A nonzero prime mean now implies
$$
 -\log D_{[J-3\rho,J)}=o(J) \qquad(J\to\infty).                       \tag{9}
$$
For a digit interval $I$ of length $\ell$ and $Q=q^\ell$ put
$$
 W(I)=\sup_{\alpha\in[0,1]}\sum_{0\le k<Q}
             |P_I((k+\alpha)/Q)|.
$$
This is at most $\sqrt Q$ by Parseval and is submultiplicative
on adjacent blocks, by splitting the frequency index modulo the
size of the higher block first. Fix $\eta=1/1000$.

We claim that on an unbounded sequence of lengths $L$, **every**
prefix and suffix $I$ of $[0,L)$ satisfies
$$
 W(I)\ll_{q,g} q^{\eta |I|}.                                         \tag{10}
$$
To see this fix a sufficiently large block length $b$. For a block
of length $b$, if $D_I\ge1-\varepsilon$ then
$$
 W(I)\ll \log(2q^b)+q^{b/2}\sqrt{2\varepsilon}.
$$
Indeed its unit string is within normalized $L^2$ distance
$\sqrt{2\varepsilon}$ of a linear exponential times a unit constant.
Use the geometric sum bound on a shifted grid for this exponential
and Parseval and Cauchy for the error. Choose first $b$ large and then
$\varepsilon>0$ small so the good blocks have $W\le q^{\eta b/2}$.

Partition the digit indices starting at zero into $b$-blocks.
The bad blocks have density zero: in $[J-3\rho,J)$ there are
$o(J)$ complete bad blocks since each costs a factor at most
$1-\varepsilon$ in $D_{[J-3\rho,J)}$. For any fixed $\epsilon'>0$
finitely many such proportional intervals, with right endpoints
decreasing in a fixed geometric progression rounded to integers,
cover $[\epsilon' L,L)$ up to $O_{\epsilon'}(1)$ boundary blocks;
then let $\epsilon'\downarrow0$. Write $B(k)$ for the number of bad
blocks among the first $k$. Choose unbounded $k$ at running minima
of $B(k)-\eta k$, which tends to $-\infty$. Every suffix of the
first $k$ blocks has at most an $\eta$ fraction bad, and every
prefix of $m$ blocks has at most $\eta m+O_{q,g}(1)$ bad. The
trivial bound on bad or partial blocks and submultiplicativity
give (10) with $L=kb$.

## 5. Prime arcs force a fixed rational resonance

Take $X=q^L$ along (10), now with no evenness restriction.
Write $P=P_{[0,L)}$ and
$$
 V(\theta)=\frac1X\sum_{1\le n<X}\Lambda(n)e(n\theta).
$$
Fourier inversion gives
$$
 \frac1X\sum_{1\le n<X}\Lambda(n)g(n)
   =\sum_{k=0}^{X-1}P(k/X)V(k/X).                                    \tag{11}
$$
For $R\ge1$ let $\mathcal A(R)$ be the union of the arcs
$\|\theta-a/c\|\le R/X$ about reduced fractions $a/c$ of
denominator $c\le R$. For $1\le R\le X^{1/8}$ we have
$$
 \sum_{k/X\in\mathcal A(2R)} |P(k/X)|\ll_{q,g} R^{3\eta}\log(2R).     \tag{12}
$$
Indeed, retain low and high digit blocks of sizes $Q_1,Q_2$
(the sizes are powers of $q$, not lengths) chosen minimally above
or equal to $8R^2,8R$, respectively. They are disjoint for large
$X$. Drop the middle factors. On each arc the high polynomial is
sampled at $k/Q_2$ on a consecutive run of at most $Q_2$ points
cyclically, so its absolute sum is $\ll_{q,g}Q_2^\eta$ by (10).
Choose a sample maximizing the low factor in each nonempty arc.
These samples are spaced by at least $1/(4R^2)-4R/X\gg1/Q_1$.
Their absolute low-factor sum is $\ll Q_1^\eta\log(2Q_1)$ with the
same dependence of constants. For this last fact interpolate the
low polynomial from its $Q_1$ grid values by discrete Fourier inversion.
Each grid value has kernel bounded by
$\min(1,O(1/(Q_1\|\theta-j/Q_1\|)))$ at a sample $\theta$, whose sum
on separated samples is $O(\log(2Q_1))$. Apply (10) to the grid values.

We use two classical prime exponential sum estimates. On
$\mathcal A(2R)\setminus\mathcal A(R)$ with $1\le R\le(\log X)^{100}$,
Siegel–Walfisz and partial summation give
$$
 |V(a/c+\beta)|\ll\frac1{\varphi(c)(1+X|\beta|)}+(\log X)^{-200}
                 \ll R^{-1/2},
$$
where $c\le2R$, $|\beta|\le2R/X$ and either $c>R$ or $X|\beta|>R$.
Here the reduced-class sum is $\mu(c)$; one can discard the range
$n<X^{1/2}$ and use arbitrarily large fixed logarithmic savings on
the rest. Outside $\mathcal A(R)$ for
$(\log X)^{100}\le R\le X^{1/8}$, Dirichlet approximation with bound
$\lceil 2X/R\rceil$ gives a reduced fraction of denominator
$R<c\le\lceil2X/R\rceil$ within $c^{-2}$ of the frequency. The
Vinogradov–Vaughan bound (Vaughan, *The Hardy–Littlewood Method*,
2nd ed., Theorem 3.1) gives
$$
 |V(\theta)|\ll(\log X)^4(c^{-1/2}+X^{-1/5}+(c/X)^{1/2})\ll R^{-1/3}.
$$
Thus the total in (11) outside $\mathcal A(R_0)$ is uniformly small
as first $X\to\infty$ and then $R_0\to\infty$: apply (12) on dyadic
shells up to $X^{1/8}$, and on the final exterior use the last
estimate at $R=X^{1/8}$ with total absolute Fourier mass $\ll X^\eta$.

If there is no resonance (3), each fixed rational has
$|P_{[0,m)}(a/c)|\to0$ as $m\to\infty$. In an arc of radius $R_0/X$
there, the limsup of $|P(k/X)|$ as $X\to\infty$ is bounded by
$|P_{[0,m)}(a/c)|$ for every fixed $m$, by continuity and digit
factorization. There are only boundedly many grid points in
$\mathcal A(R_0)$ for fixed $R_0$, and $V$ is bounded. Therefore
(11) tends to zero along this subsequence. By partial summation a
nonzero limiting prime mean would instead give the same nonzero
limit in (11). This proves (3) and completes the theorem.
