# Majority does not maximize the probability of a linear social order

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r268.md)

## 1. Statement

Let $n$ voters independently choose uniform strict rankings of $k$ alternatives.
On each pair use the same odd Boolean function
$f:\{-1,1\}^n\to\{-1,1\}$ of the voters' comparisons. This gives
neutrality and independence of irrelevant alternatives. Write $p_{k,n}(f)$
for the probability that the resulting tournament is acyclic, i.e. is a
linear order. Call the rule **symmetric** if its invariance group acts
transitively on the voters. Full anonymity is not required.

[Kalai, Conjecture 8.1, p. 13](https://ma.huji.ac.il/~kalai/arr.pdf#page=13)
proposes that for odd $n$, majority maximizes this probability over
symmetric rules for any iid preference law. The meaning of symmetry is
on [p. 2](https://ma.huji.ac.il/~kalai/arr.pdf#page=2); see also
[Keller, Remark 3.9](https://arxiv.org/pdf/0905.4219#page=11).
We disprove the conjecture under the uniform law, even with monotonicity
and invariance under a cyclic shift of all voters.

**Theorem 1 (finite electorates).** For all sufficiently large $k$ and
**every odd** $n\ge C k\log k$ there is such a monotone rule with
$$
 p_{k,n}(f)\ \ge\ \exp(-C k\log k)
 \ >\ p_{k,n}(\mathrm{Maj}_n).
$$
In fact, for large $k,n$ with $n$ odd,
$$
 p_{k,n}(\mathrm{Maj}_n)
 \ \le\ \exp\big(-c k\min(k,n^{1/12})^{2/3}\big).
$$
Constants $c,C>0$ are absolute and may change between occurrences.

**Theorem 2 (optimal scale).** Let $\mathcal A_k$ be any nonempty family of
labelled tournaments with $\log|\mathcal A_k|=O(k\log k)$, for instance the
$k!$ linear orders or any single prescribed tournament. For odd $n$, let
$P_{k,n}$ be the maximum probability of membership in $\mathcal A_k$ over
symmetric rules. Then as $k\to\infty$,
$$
 e^{-Ck\log k}\ \le\ \liminf_{n\to\infty} P_{k,n}
 \ \le\ \limsup_{n\to\infty}P_{k,n}
 \ \le\ \exp\big(-(1/2-o(1))k\log k\big).
$$
The limits here are along odd $n$. The lower bound still holds with
monotonicity and cyclic symmetry. The upper bound also holds if instead
of symmetry one requires vanishing maximum influence as $n\to\infty$
for fixed $k$. We do not determine the sharp constant for the optimum.

**Theorem 3 (majority).** Let $\Phi$ be the standard normal cdf, and put
$$
 a=\int_0^\infty-\log\Phi(u)\,du,\qquad
 b=\frac3{10}(3a)^{2/3}.
$$
Uniformly for odd $n\ge k^{12}$, and also in the limit $n\to\infty$ first,
$$
 \log p_{k,n}(\mathrm{Maj}_n)
 =-b k^{5/3}+\frac23 k\log k+O(k).
$$

For the disproof **alone** one needs only the construction in Section 2
and [Mossel, Proposition 1.6](https://arxiv.org/pdf/math/0703683#page=5),
which gives $\exp(-\Theta(k^{5/3}))$ for majority in the iterated limit.
The further arguments give the sharp order for the optimum, a finite
range of counterexamples and the two leading terms for majority.

The event here differs from existence of a single Condorcet winner.
For that event, majority is asymptotically optimal among low-influence
rules by [Isaksson and Mossel, Theorem 1.6](https://arxiv.org/pdf/0903.3362#page=4).
For three alternatives the two events coincide; the separation here is
for many alternatives.

## 2. A cyclic rule and a change of measure

The rule uses only the pattern of strong positive and negative margins
in short windows of voters. An auxiliary tournament on the **window
locations** decides which sign prevails. Under a suitable rare event,
each alternative has its own window, uniformly across all pairwise
comparisons. The rule itself never sees the alternative labels.

### 2.1. Locations

Identify the voters with $\mathbb Z/n\mathbb Z$. Fix a target tournament
$T$ on labels $i=0,\ldots,k-1$. Choose integers $r_i\in[0,M/2)$.

* For the target order in which earlier indices win, take $r_i=i$,
  $M=2k+1$.
* For arbitrary $T$, take $r_i=2k^2i+i^2$, $M=4k^3+1$.
  The positive differences are distinct: division by $2k^2$
  recovers $j-i$ and $j^2-i^2$ from $r_j-r_i$ for $j>i$, determining
  both indices.

Set $L=\lfloor n/(5M)\rfloor$ and $a_i=5Lr_i$. We assume
$L\ge 1000^2\log k$. Put $B_t=\{t,\ldots,t+L-1\}$ cyclically.
There is a translation-invariant tournament on the $n$ locations such
that every location within circular distance $L$ of $a_i$ beats every
location within $L$ of $a_j$ whenever $i$ beats $j$ in $T$.

Indeed, prescribe the comparison from $s$ to $t$ by the residue $t-s$.
For each target pair $i,j$ prescribe the sign on the radius-$2L$
neighbourhood of $a_j-a_i$, with the opposite prescription on its
negative. All distinct centres, including the opposite centres and
zero, are separated by at least $5L$ in circular distance: the
nonzero absolute differences are multiples of $5L$ at most
$5L(M-1)/2\le(n-5L)/2$. In the order case repeated centres have
consistent signs. Complete each unused pair of opposite nonzero
residues arbitrarily, possible since $n$ is odd.

### 2.2. The Boolean rule

Set $\beta=1000\sqrt{(\log k)/L}\le1$ and $u=\beta L/6$. On input
$x\in\{-1,1\}^n$ put
$$
 P=\{t:\sum_{\ell\in B_t}x_\ell>u\},\qquad
 N=\{t:\sum_{\ell\in B_t}x_\ell<-u\}.
$$
Output $+1$ if some member of $P$ beats **all** members of $N$ in
the location tournament. Output $-1$ if some member of $N$ beats all
members of $P$. Otherwise output the ordinary majority of all the votes.
The two tests cannot both succeed, since their witnesses would beat
one another. The first test is increasing and the second decreasing:
increasing a vote enlarges $P$ and shrinks $N$. The fallback majority
is increasing, so the entire rule is monotone. Negating the input
swaps the tests and negates the fallback. Translation invariance of
the location tournament gives cyclic invariance. The rule is also
unanimous.

### 2.3. Simultaneous forcing at cost $\exp(-O(k\log k))$

Generate the rankings under the original probability $\mathbb P$
by independent uniform scores $U_{\ell i}$ on $(0,1)$, larger preferred.
Under a new law $\mathbb Q$ keep all scores independent but, for
$\ell\in B_{a_i}$, change the density of $U_{\ell i}$ to
$1+\beta(2v-1)$ at $v\in(0,1)$. The distinguished blocks are disjoint.
For a pair $i,j$ the signed comparison $X_\ell$ now has mean
$\beta/3$ on $B_{a_i}$, $-\beta/3$ on $B_{a_j}$ and zero elsewhere,
by integrating $2v-1$ against the tilted density.

With $\mathbb Q$-probability at least $1/2$, simultaneously on all pairs
and all windows,
$$
 \left|\sum_{\ell\in B_t}(X_\ell-\mathbb E_{\mathbb Q}X_\ell)\right|<u.
 \tag{1}
$$
To see this, cut the cyclic list into blocks of length $L$ and at most
one shorter block. There are at most $10M+1$ blocks. On a given block,
the probability that any centred prefix sum has absolute value at least
$u/6$ is at most $2\exp(-u^2/(72L))$, by the exponential maximal
inequality for independent increments of range length two (use
$\mathbb E e^{\lambda(X_\ell-\mathbb E X_\ell)}\le e^{\lambda^2/2}$
and optimize). A length-$L$ window meets at most three blocks, each
portion a difference of two prefixes. The union bound proves (1),
since $u^2/(72L)=10^6\log k/2592$ and $M=O(k^3)$.

On (1), $a_i\in P$ and $a_j\in N$ for the comparison of $i$ against
$j$. Every member of $P$ must overlap $B_{a_i}$ and hence be within
distance $L$ of $a_i$; likewise every member of $N$ is within $L$ of
$a_j$. Thus the output tournament is exactly $T$.

Finally $\mathbb E_{\mathbb P}(d\mathbb Q/d\mathbb P)^2
=(1+\beta^2/3)^{kL}$. Cauchy–Schwarz gives
$$
 \mathbb P(\text{output}=T)\ge\tfrac14(1+\beta^2/3)^{-kL}
 \ge \tfrac14\exp\big(-10^6 k\log k/3\big).
 \tag{2}
$$
This holds for all odd $n\ge C M\log k$. In particular, the order
case needs only $n\ge C k\log k$. The construction targets just one
labelled tournament at a time; it does not assert that a single rule
gives (2) to every tournament.

For fixed $k$ the rules also have vanishing maximum influence.
Indeed monotonicity gives $\operatorname{Inf}_i(f)=\mathbb E[f(X)X_i]$
on a uniform sign vector $X$, all influences are equal by cyclic
symmetry, and the sum of their squares is at most one by Parseval.

## 3. No symmetric rule can improve the order of the exponent

### 3.1. Gaussian approximation for fixed $k$

Here are details of the low-degree replacement argument, in the spirit
of [Mossel's Gaussian bounds](https://arxiv.org/abs/math/0703683).
Write $X_e\in\{-1,1\}^n$ for the column of voter comparisons on edge
$e=(i,j)$, $i<j$. Use independent standard Gaussian vectors $Z_i,W_{ij}$
in $\mathbb R^n$ and set
$$
 G_{ij}=(Z_i-Z_j+W_{ij})/\sqrt3 .
$$
Their covariance agrees with the comparisons: different voters are
independent, disjoint pairs have zero covariance, and distinct pairs
sharing one endpoint have covariance $1/3$ or $-1/3$ according as the
common endpoint has the same or opposite role. The last identity
follows by counting the six orders of three labels.

For fixed $k$, up to an arbitrarily small additive error for all
sufficiently large $n$, the tournament law can be generated by using
one measurable function $g:\mathbb R^n\to[0,1]$ satisfying
$g(-x)=1-g(x)$ and, given the $G_e$, choosing the edges independently
with positive probabilities $g(G_e)$. Here the function may depend on
$n$, the rule and the desired error. This assertion is uniform over
symmetric rules. It also holds along sequences of rules with maximum
influence tending to zero.

To prove it, put $h=(1+f)/2$, expand $h=\sum_S\widehat h(S)x_S$
in sign monomials, and consider a particular tournament probability
$\mathbb E\prod_e h_e(X_e)$, where $h_e=h$ or $1-h$. Smooth each
factor in turn by multiplying its coefficients by $\rho^{|S|}$ for
$0<\rho<1$. This preserves the range $[0,1]$ on the cube, as it
corresponds to independently retaining or resampling each sign.
For one voter, conditional on all other pairs, the comparison on $e$
has conditional mean zero if the two endpoints are adjacent in the
ranking, otherwise it is determined. Its conditional mean therefore
has mean zero and squared norm $1-2/k$. Across voters these conditional
means are independent, so products for different sets $S$ are
orthogonal. Conditioning on the remaining columns and applying
Cauchy–Schwarz bounds the change per factor by
$$
 \sup_{s\ge1}(1-\rho^s)(1-2/k)^{s/2},
$$
which tends to zero as $\rho\uparrow1$.

Truncate the smoothed $h$ at degree $D$ to get a multilinear polynomial
$P$. Compose with a smooth map $c:\mathbb R\to[0,1]$ uniformly within
$\eta$ of clipping to $[0,1]$, with bounded derivatives through order
three and $c(1-x)=1-c(x)$, obtained by convolution with a smooth even
probability density supported on $[-\eta,\eta]$. On the cube the error
from truncating and clipping is at most $\rho^{D+1}+\eta$ in $L^1$
per factor by Parseval. Set $g=c\circ P$; the symmetry follows since
$P-1/2$ has only odd monomials.

For completeness, replace one voter row at a time by the corresponding
Gaussian row. Conditional on the other rows, $P$ on column $e$ is
$A_e+B_e x_e$ in the new row. Taylor expansion of the smooth product
of clipped factors in the increments $B_e x_e$ cancels through degree
two by matching moments. The absolute expected remainder is at most
$C_{k,\eta}\sum_e\mathbb E|B_e|^3$ since the third derivatives are
bounded and the row coordinates have bounded third absolute moments.
Within an individual column the variables are independent signs or
standard normals, so
$$
 \|B_e\|_2^2=I_\ell:=\sum_{S\ni\ell,\, |S|\le D}
       \rho^{2|S|}\widehat h(S)^2,\qquad
 \|B_e\|_4\le 3^{(D-1)/2}\|B_e\|_2
$$
for row $\ell$. The latter inequality follows by induction: for a
multilinear polynomial $A+x B$ in a last coordinate, expansion of the
fourth moment and Cauchy–Schwarz give
$\|A+x B\|_4^2\le\|A\|_4^2+3\|B\|_4^2$.
Thus the total replacement error is at most
$C_{k,\eta,D}\sum_\ell I_\ell^{3/2}\le
C_{k,\eta,D}D\sqrt{\max_\ell I_\ell}$.
In the symmetric case $I_\ell$ is independent of $\ell$ and at most
$D/n$; otherwise $I_\ell\le\operatorname{Inf}_\ell(f)/4$ by expanding
the discrete derivative. Choose first $\rho$, then $D,\eta$, then $n$.
Since there are only finitely many tournaments for fixed $k$, this
proves the approximation in total variation.

### 3.2. A dimension-free bound in the Gaussian model

Given $Z=(Z_i)$, all edges are independent and the probability of a
positive edge $ij$ is $\Phi(H(Z_i-Z_j))$, where
$$
 H(y)=\Phi^{-1}\left(\mathbb E_W g((y+W)/\sqrt3)\right).
$$
The expectation lies strictly between zero and one by symmetry and
the positive Gaussian density. The function $H$ is odd and
$1$-Lipschitz. Indeed, the derivative of the inner expectation in
a unit direction $v$ is
$\mathbb E[(v\cdot W)g((y+W)/\sqrt3)]$. At a fixed mean $p$ of
the $[0,1]$-valued factor, the largest value is obtained by taking
the upper $p$-tail indicator of $v\cdot W$ (subtract the threshold
before comparing). This value is $\Phi'(\Phi^{-1}(p))$. The opposite
direction gives the other bound, proving the Lipschitz claim.

Let $F(Z)=(\sum_{i<j} H(Z_i-Z_j)^2)^{1/2}$. The standard Gaussian
Poincaré inequality and oddness give $\mathbb E H(Z_i-Z_j)^2\le2$,
so $\mathbb E F\le k$. The Lipschitz constant of $F$ is at most
$\sqrt k$ since
$\sum_{i<j}\|v_i-v_j\|^2=k\sum_i\|v_i\|^2-\|\sum_i v_i\|^2$.
For any fixed $0<\delta<1/2$, Gaussian concentration about the mean gives
$$
 \Pr\big(F>(1-\delta)k\sqrt{\log k}\big)
 \le \exp\left(-\frac{((1-\delta)k\sqrt{\log k}-k)^2}{2k}\right)
 \tag{3}
$$
for large $k$.

On the complementary event at least $c_\delta k^2$ edges satisfy
$|H(Z_i-Z_j)|\le \sqrt{2(1-\delta)\log k}$, by summing squares.
On each such edge the smaller conditional probability is at least
$c k^{-1+\delta}/\sqrt{\log k}$ by the normal tail bound. Thus
conditional independence bounds the probability of any particular
tournament by $\exp(-c_\delta k^{1+\delta}/\sqrt{\log k})$.
A union bound over $\mathcal A_k$ is still negligible compared to
(3). The Gaussian estimate does not depend on dimension. Take first
the large-electorate limit, using Section 3.1, then $k\to\infty$ and
finally $\delta\downarrow0$. This proves Theorem 2 together with (2).

## 4. Majority in the Gaussian limit

In this section $Z_i,W_{ij}$ are independent **scalar** standard
normals. The multivariate central limit theorem applied to the
normalized comparison sums gives $G_{ij}=(Z_i-Z_j+W_{ij})/\sqrt3$
for fixed $k$. Thus the limiting probability $q_k$ of acyclicity
under majority is
$$
 q_k=k!\Pr(G_{ij}>0\text{ for all }i<j)
 =k!(2\pi)^{-k/2}\int_{\mathbb R^k} e^{-E(z)}\,dz ,
$$
where
$$
 V(t)=-\log\Phi(t),\qquad
 E(z)=\tfrac12\sum_i z_i^2 + \sum_{i<j} V(z_i-z_j).
$$
This is the Gaussian representation in
[Mossel, §7.5.3](https://arxiv.org/pdf/math/0703683#page=38).
The factor $k!$ is exact since the orders are disjoint and equiprobable.

### 4.1. Energy to order $O(k)$

The function $V$ is strictly decreasing and strictly convex:
$V''(t)=r(t)(t+r(t))$ where $r=\Phi'/\Phi$ and
$t\Phi(t)+\Phi'(t)=\int_{-\infty}^t(t-s)\Phi'(s)\,ds>0$.
On $[0,\infty)$, $V$ and its first two derivatives decay at least
as fast as $C(1+t)e^{-t^2/2}$. The even kernel $K(t)=V(|t|)$
is positive semidefinite on finite signed measures because
$$
 K(t)=\int_0^\infty(u-|t|)_+ V''(u)\,du,
$$
and each triangular kernel is the autocorrelation of the indicator
of $[0,u]$. These integrals are absolutely convergent against finite
signed measures by the finite value at zero.

The energy has a unique minimizer $z^*$ by strict convexity and
coercivity. It is decreasing in index (nonincreasing suffices)
since sorting to descending order minimizes every pair contribution
for a fixed multiset of values. Let
$$
 R=(3ak)^{1/3},\qquad w(t)=\frac{(R^2-t^2)_+}{4a}.
$$
Direct integration gives $\int w=k$, $a\int w^2=kR^2/5$ and
$\int(t^2/2)w(t)\,dt=kR^2/10$.
As $\int K=2a$, Cauchy–Schwarz gives
$\int w(K*w)\le 2a\int w^2$. Also
$$
 (K*w)(x)\ge (R^2-x^2)/2 -\frac{1}{4a}\int t^2K(t)\,dt
$$
by dropping the positive part in $w$.

Apply positivity to $\mu-w\,dt$ with $\mu=\sum_i\delta_{z_i}$.
Using $V(t)\ge K(t)$ and removing the diagonal yields
$$
 E(z)\ge\int\left(x^2/2+(K*w)(x)\right)d\mu(x)
 -\tfrac12\int w(K*w)-kK(0)/2
 \ge 3 k R^2/10-O(k).
$$
Conversely draw $k$ iid values with density $w/k$, then sort them.
Their expected energy is at most $kR^2/10+a\int w^2=3kR^2/10$.
It follows that
$$
 E(z^*)=b k^{5/3}+O(k). \tag{4}
$$

### 4.2. The integration volume

For integer $j$ let $m_j$ count indices with
$z_i^*\in[j,j+1)$. By (4), positivity of $V(1)$ and the quadratic
term in the energy,
$$
 \sum_j m_j^2=O(k^{5/3}),\qquad
 \sum_j j^2m_j=O(k^{5/3}). \tag{5}
$$
In the cube $\max_i|v_i|\le k^{-1/3}$,
$$
 E(z^*+v)\le E(z^*)+O(k).
$$
Indeed, the gradient at $z^*$ vanishes. For a pair of bins separated
by $r$ the supremum of the relevant second derivative of $V$
along this segment is at most
$c_r=\sup_{t\ge\max(0,r-1)-2}V''(t)$, since $z^*$ is sorted.
These constants are summable for $r\ge0$. The sum of the derivative
bounds over all pairs is $O(\sum_jm_j^2)$ by
$\sum_jm_jm_{j+r}\le\sum_jm_j^2$. Taylor's formula and (5) prove the
claim. The volume of this cube gives the lower bound in
$$
 \log\int e^{-E(z)}\,dz=-E(z^*)-\tfrac13 k\log k+O(k). \tag{6}
$$

For the upper bound put $\psi(t)=\min(t^2,|t|)$. For $s\in[0,1]$,
$$
 V(s+t)-V(s)-tV'(s)\ge c\psi(t)
$$
by the positive minimum of $V''$ on $[-1,2]$ for $|t|\le1$ and
convexity from zero on each ray for larger $|t|$. Other pairs have
nonnegative Taylor remainder. Consequently
$$
 E(z^*+v)\ge E(z^*)+\tfrac12\sum_i v_i^2+
 c\sum_j\sum_{i<\ell\text{ in bin } j}\psi(v_i-v_\ell).
$$
For $m\ge1$ independent standard normal variables $Y_i$, Hölder
applied to the $m$ stars gives
$$
 \mathbb E\exp\left(-c\sum_{i<\ell}\psi(Y_i-Y_\ell)\right)
 \le\mathbb E\exp\left(-\tfrac{cm}2
                   \sum_{\ell=2}^m\psi(Y_1-Y_\ell)\right)
 \le(C/\sqrt m)^{m-1}.
$$
For the first inequality the integrand is the geometric mean of
the corresponding expressions rooted at each $i$. For the second,
condition on $Y_1$, bound each remaining density by its supremum and
integrate $e^{-cm\psi(t)/2}$ over the real line.

Finally $\sum_{j:m_j>0} m_j\log m_j\ge(2/3)k\log k-O(k)$.
Indeed the entropy of $(m_j/k)_j$ is at most
$\log\sum_{j\in\mathbb Z} e^{-j^2/k^{2/3}}+
k^{-5/3}\sum_j j^2m_j\le\tfrac13\log k+O(1)$ by comparison with
the indicated discrete Gaussian. Also
$\sum_{m_j>0}\log m_j\le k$. Multiplying the star bounds across bins
proves the upper half of (6), absorbing $(2\pi)^{k/2}$ into $\exp(O(k))$.
Equations (4), (6) and Stirling's formula yield
$$
 \log q_k=-b k^{5/3}+\tfrac23 k\log k+O(k). \tag{7}
$$

## 5. Transferring the small probability to finite electorates

An additive central limit estimate does not suffice when $k$ grows.
We compare smooth probabilities multiplicatively. Let $d=\binom k2$,
let $Y$ be the vector of all comparison sums divided by $\sqrt n$,
and let $G$ be its Gaussian counterpart in Section 4. Set
$\lambda=k^3$, $\eta=k^{-1}$ and define for real $s$
$$
 F_s(y)=\left(1+\sum_{e=1}^d e^{-\lambda(y_e-s)}\right)^{-1}.
$$
For $n\ge k^{12}$ we claim uniformly in $s$ that
$$
 \log\mathbb E F_s(Y)=\log\mathbb E F_s(G)+O(\log^2 k).
 \tag{8}
$$

Replace one of the $n$ independent voter rows at a time by a centred
Gaussian row with the same covariance, always scaled by $1/\sqrt n$.
For any base point $y$ and increment $v$, the function
$f(t)=F_s(y+tv)$ satisfies
$$
 f(t)\le e^{|t|h} f(0),\qquad
 |f^{(j)}(t)|\le C_j h^j f(t)\quad(1\le j\le4),
 \qquad h=\lambda\|v\|_\infty .
$$
Indeed $D=1/f$ is a sum of exponentials with slopes bounded in
absolute value by $h$, so $|D^{(j)}|\le h^jD$; differentiate $fD=1$
inductively. The two rows match through degree three, since each is
centrally symmetric (reverse the entire ranking). Taylor expansion at
zero therefore bounds the absolute difference of the two one-row
expectations, given all other rows, by
$$
 C F_s(y)\,\frac{\lambda^4}{n^2}\log^2 k .
$$
Here the normalized increment is $v=X/\sqrt n$ for an unscaled row
$X$. For the sign row $\|X\|_\infty=1$. For the Gaussian row,
$\Pr(\|X\|_\infty>u)\le 2d e^{-u^2/2}$, so
$\mathbb E[\|X\|_\infty^4 e^{\lambda\|X\|_\infty/\sqrt n}]
=O(\log^2 k)$: above $\sqrt{2\log(2d)}$ the excess has a tail bounded
by $e^{-t^2/2}$ and $\lambda/\sqrt n\le k^{-3}$. Both row expectations
are at least $F_s(y)\mathbb E e^{-h}\ge F_s(y)/2$ for large $k$.
Thus the bound is relative as well as absolute after dividing by
$F_s(y)$. Integrating over the other rows and summing the logarithmic
errors over $n$ replacements proves (8).

Write $A_t=\{y:y_e>t\ \forall e\}$. Pointwise,
$$
 (1+d e^{-k^2})^{-1}\mathbf1_{A_{s+\eta}}(y)
 \le F_s(y)\le\mathbf1_{A_{s-\eta}}(y)+ e^{-k^2}.
$$
For $|t|\le2\eta$, the Gaussian probabilities $\Pr(G\in A_t)$
have logarithms within $O(k^{5/6})$ of
$\log\Pr(G\in A_0)=-b k^{5/3}+O(k\log k)$ by (7).
Indeed, shifting the independent $W_{ij}$ by $-\sqrt3\,t$ changes
the joint standard normal by a translation of norm $O(1)$. For an
event of probability $p$ a shift of norm $u$ puts its new probability
between $\Phi(\Phi^{-1}(p)-u)$ and $\Phi(\Phi^{-1}(p)+u)$ by sorting
the likelihood ratio along the shift direction. The normal tail
estimates give the stated logarithmic change.

Use (8) with $s=-\eta$ for an upper bound on $\Pr(Y\in A_0)$ and
$s=\eta$ for the lower bound. The additive $e^{-k^2}$ errors are
negligible compared with the shifted Gaussian probabilities even
after multiplication by $\exp(O(\log^2 k))$. Thus the logarithm
differs from its Gaussian value by $O(k^{5/6}+\log^2 k)$. Multiply
both probabilities by $k!$ to complete Theorem 3.

For general large $n,k$ put $r=\min(k,\lfloor n^{1/12}\rfloor)$.
Partition the alternatives into $\lfloor k/r\rfloor$ disjoint groups
of size $r$, discarding leftovers. Acyclicity implies acyclicity
within each group. Those restrictions are independent under uniform
rankings, as is immediate from the independent score construction.
Since $n\ge r^{12}$, Theorem 3 bounds the probability by
$\exp(-c\lfloor k/r\rfloor r^{5/3})$. This proves the majority bound
in Theorem 1. Its exponent dominates $k\log k$ for
$n\ge C k\log k$, completing the proof.

## Scope and related work

* [G. Kalai, 2002](https://ma.huji.ac.il/~kalai/arr.pdf), pp. 2 and
  13, defines symmetry and states Conjecture 8.1. The conclusion above
  concerns that conjecture, **not** the three-alternative noise-stability
  conjecture.
* [N. Keller, 2009 preprint](https://arxiv.org/abs/0905.4219),
  Corollary 3.7 and Remark 3.9, discusses three alternatives and explains
  the broader conjecture.
* [E. Mossel, 2007 preprint](https://arxiv.org/abs/math/0703683),
  Theorem 1.5, Proposition 1.6 and §7.5.3, separates a Condorcet winner
  from acyclicity, obtains the Gaussian representation, and proves
  the iterated $\exp(-\Theta(k^{5/3}))$ estimate for majority.
* [Evidence Press, 2026, Theorems 3.1 and 6.1](https://www.evidencepress.org/releases/majority-tournament-cyclic-reversal/)
  bounds the log probability of a prescribed majority tournament by a
  variational optimum with an $O(k\log k)$ window in the voter limit,
  and maximizes over target tournaments in a fixed latent-strength
  model. It does not optimize the voting rule, and that error window
  is as large as the second term of Theorem 3.
* [M. Isaksson and E. Mossel, 2009 preprint](https://arxiv.org/abs/0903.3362),
  Theorem 1.6, treats a unique best candidate, not an entire order.
* [A. Shapira and R. Yuster, 2026](https://arxiv.org/abs/2603.04174),
  §1, discusses transitive subsets in random majority tournaments.
  The present argument does not address their fixed-number-of-voters
  exponent conjecture.
* The construction is under impartial culture. We make no priority
  claim for defeating majority with a nonuniform distribution. We use
  no computational claims or unchecked finite searches.

## Appendix: a seven-voter check for the unrestricted law

For the version allowing nonuniform preferences, the following small
counterexample is useful for checking the distinction between the two
events in Section 1. It is not needed for the uniform theorem.

Take seven voters indexed by $\mathbb Z/7\mathbb Z$. The seven translates
of $\{0,1,3\}$ are the Fano lines. A side wins a pairwise contest if its
supporters contain a line. Each pair of points lies on just one line
and two distinct lines meet in one point, since the nonzero ordered
differences of $0,1,3$ exhaust the six nonzero residues once. Thus at
most one side wins. At least one wins: a four-set contains a line
unless it is the complement of a line, since the $7\cdot4=28$ four-sets
containing a line are distinct and disjoint from the seven complements.
A five-set contains a line since its complement meets at most six.
This proves self-duality; monotonicity and cyclic symmetry are immediate.

Each voter independently chooses one of $abc,bca,cab$ with probability
$1/3$ each, best first. For the directed cycle $a>b>c>a$, each of its
edges has as dissenters exactly one of the three ballot classes. For
either rule, at most one class can win, and the outcome is rational
exactly when one does. For a fixed class, membership is iid Bernoulli
with parameter $p=1/3$. Compared with majority, the Fano rule wins
also for seven triples, but loses for seven four-sets. Thus its
rationality probability exceeds that of majority by
$$
 3\cdot7\big(p^3(1-p)^4-p^4(1-p)^3\big)
 =\frac{56}{729}.
$$
The two probabilities are $435/729$ and $379/729$, respectively.
By continuity the strict inequality persists for small mixtures with
the uniform law, giving full support. This three-alternative example
is **not** under impartial culture. The accompanying [optional script](check.py)
enumerates its entire finite sample space.
