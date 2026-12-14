# Karlin's endpoint conjecture in all sufficiently large orders

Research draft, 14 December 2026.

## 1. Result and strategy

For $n\ge2$, $1\le k<n$ and $\sigma>0$ put
$$
 m_k(x,\sigma)=\sup\{|f^{(k)}(x)|:\ f\in W^{n,\infty}[-1,1],\quad
              \|f\|_\infty\le1,\ \|f^{(n)}\|_\infty\le\sigma\}.
$$
We use real functions, their $C^{n-1,1}$ representatives and the essential supremum for the last derivative. A phased real part gives the same pointwise bounds for complex functions. Write $\sigma_n=2^{n-1}n!$.

**Theorem.** There is an absolute $n_0$ such that for every $n\ge n_0$, every $1\le k<n$ and every $\sigma>0$,
$$
 \max_{x\in[-1,1]} m_k(x,\sigma)=m_k(1,\sigma)=m_k(-1,\sigma).
 \tag{1}
$$
For $\sigma\ge\sigma_n$ and $k\ge3$, for these $n$ the comparison with each interior point is strict.

This is Karlin's conjecture in the formulation of A. Shadrin, [*Landau–Kolmogorov inequality revisited*, Conjecture 1.1, pp. 1–2](https://arxiv.org/pdf/1210.7708), [published version](https://doi.org/10.3934/dcds.2014.34.1183). Shadrin cites S. Karlin, *Oscillatory perfect splines and related extremal problems*, in *Studies in Spline Functions and Approximation Theory* (1976), 371–460. The characterization of the endpoint optimizer by a Zolotarev polynomial or spline is prior work. Shadrin's Theorems 1.3 and 1.4 already give (1) for $\sigma\le\sigma_n$ and for $k=1,2$, respectively; his introduction and Theorem 1.5 detail small-order results. The present theorem is uniform in **all** $k$ and $\sigma$ as $n$ grows. It is not a resolution for every finite $n$: no numerical cutoff $n_0$ or verification of all remaining small orders is provided.

We use [the half-line order estimate](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/stechkin-half-line/PROOF.md), referred to as M, but not the ratio asymptotics. Two main ingredients here are a polynomial barrier for spline interpolation near the endpoint, and an exponential comparison away from it. For the latter the constants matter: if $\alpha=k/n$ and $H=k(1-\alpha^2)$ tends to infinity, the loss in the half-line lower bound relative to the Chebyshev endpoint is at most $\exp((0.0724+o(1))H)$, whereas the interior decay obtained below is at least $\exp((0.0775-o(1))H)$. The two fixed-order edges are handled separately.

For $\sigma\ge\sigma_n$, change variables to $[0,L]$, $L=2(\sigma/\sigma_n)^{1/n}\ge2$, by $F(t)=f(-1+2t/L)$. The new class has
$$
 \|F\|_\infty\le1,\qquad \|F^{(n)}\|_\infty\le\sigma_n .
 \tag{2}
$$
All derivatives of the same order scale by the same factor. Set
$$
 E_k=\sup_{(2)} |F^{(k)}(0)|,\qquad
 D_k=T_n^{(k)}(1),\qquad T_n(\cos\theta)=\cos n\theta,\qquad r=n-k .
$$
It suffices to consider $0<d\le L/2$, reflecting the interval if necessary. By the known Chebyshev case on $[0,2]$ and by restricting rescaled half-line functions,
$$
 C_{n,k}\sigma_n^{k/n}\le E_k\le D_k ,
 \tag{3}
$$
where $C_{n,k}$ is (M1). Compactness in $C^{n-1}$ holds for each fixed $n,L$: values at $n$ fixed distinct points and the bounded Taylor remainder bound the initial Taylor coefficients, and the last Lipschitz bound is preserved in the limit.

## 2. A common alternating interpolation system

Here we obtain the contact and knot information needed later. We include the construction to specify the precise interlacing, orientation and first-knot control; it does not require an explicit solution for the knots of a perfect spline.

Take $F$ attaining $F^{(n-1)}(0)=E_{n-1}$. There is a signed measure $\mu$ on $[0,L]$ such that
$$
 \begin{aligned}
 G^{(n-1)}(0)&=\int G\,d\mu-\int_0^L K(t)G^{(n)}(t)\,dt,\\
 K(t)&=\int\frac{(y-t)_+^{n-1}}{(n-1)!}\,d\mu(y),\\
 E_{n-1}&=\|\mu\|_{\rm TV}+\sigma_n\int_0^L|K(t)|\,dt .
 \end{aligned}
 \tag{4}
$$
Indeed extend the endpoint functional by Hahn–Banach on the embedding $G\mapsto(G,G^{(n)}/\sigma_n)$ into $C[0,L]\oplus_\infty L^\infty[0,L]$. The first component is given by $\mu$; testing polynomials gives the moments
$\int y^j\,d\mu=(n-1)!\mathbf1_{\{j=n-1\}}$ for $0\le j<n$. Taylor integration identifies the second component on **all** of $L^\infty$, since every bounded function occurs there for some $G$ in the linear space. These arguments also show that any measure with these moments gives the identity and hence an upper bound by the sum of norms.

Thus $K=1$ on $t\le0$ and $K=0$ on $t\ge l=\max\operatorname{supp}\mu$. The positive and negative parts of $\mu$ are supported where $F$ is $1$ and $-1$, respectively, and $F^{(n)}=-\sigma_n\operatorname{sgn}K$ a.e. where $K\ne0$ on the interval. The two sign supports are compact and separated, so the support of $\mu$ has finitely many consecutive sign blocks (maximal successive runs of a common sign). Write $N$ for the number of sign changes, so there are $N+1$ blocks.

There is no open interval of zeros of $K$ before $l$. Otherwise, since $K^{(n)}=(-1)^n\mu$ distributionally, there is no measure on that interval. The part of $\mu$ to its right has all moments through degree $n-1$ zero, by the polynomial formula for $K$ on the interval. Deleting that part keeps the required moments, leaves $K$ unchanged to the left and zeroes it to the right, strictly decreasing the norm sum in (4), a contradiction.

In fact $K$ has only finitely many zeros before $l$. Within any interval on which $\mu$ has one sign, $n+1$ distinct zeros would imply that $\mu$ vanishes strictly between the first and last: the divided difference on the zeros of order $n$ integrates against $\mu$ a kernel of one strict sign in the open span and zero outside it. This is the elementary positivity of the divided difference of $(y-t)_+^{n-1}$ in $t$ up to sign. For instance the usual kernel $[x_0,\ldots,x_n] (x-y)_+^{n-1}$ for ordered nodes is positive inside by the recursion expressing it as
$$
 \frac{y-x_0}{x_n-x_0}[x_0,\ldots,x_{n-1}] (x-y)_+^{n-2}
 +\frac{x_n-y}{x_n-x_0}[x_1,\ldots,x_n] (x-y)_+^{n-2}.
$$
Start with the triangular kernel at $n=2$ and use continuity; the reversed power gives the same assertion up to sign since their signed difference is a polynomial of degree $n-1$. The absence of measure would make $K$ a polynomial on the span and hence identically zero there. Partitioning at the finitely many sign gaps proves finiteness.

Let $\tau_1<\cdots<\tau_m$ be the sign-changing zeros of $K$ before $l$. We claim that there are $n+m$ points $y_0<\cdots<y_{n+m-1}$ in $[0,l]$ such that, with $Z=(-1)^{n-1}F$,
$$
 \begin{gathered}
 Z(y_i)=(-1)^i,\qquad
 Z^{(n)}(t)=(-1)^{n+j}\sigma_n
 \quad\text{a.e. on }(\tau_j,\tau_{j+1}),\\
 \tau_0=0,\quad\tau_{m+1}=l,\qquad
 y_{j-1}<\tau_j<y_{n+j-1}\quad (1\le j\le m).
 \end{gathered}
 \tag{5}
$$

Here are the sign counts. In passing from $p$ alternating nonzero values to a derivative one gets $p-1$ alternating signs starting with the opposite sign, by successive differences. Including a zero value before or after the list adds one more difference on that side. For absolutely continuous functions the signs can be sampled on sets of positive measure. For differentiating $K$ all the way to its measure derivative we may first convolve with a nonnegative smooth compact mollifier of sufficiently small radius: strict signs and strict differences at finitely many samples persist and the sign blocks of the measure cannot increase, since their supports are separated.

* Starting with the $m+1$ alternating signs of $K$ and a final zero past $l$ gives $m+1$ alternating signs of $K'$ starting negative. Each further differentiation gives one extra sign by compact support of the derivatives, retaining the starting sign. Therefore $(-1)^n\mu$ has at least $n+m$ alternating signs starting negative. If $\mu$ starts with sign $(-1)^n$, there must be at least $n+m+1$ blocks.
* The $N+1$ alternating contacts of $F$ force $N+1-n$ alternating signs of $F^{(n)}$ on $(0,l)$, starting with $(-1)^n$ times the first contact sign if the count is positive. Only $m+1$ signs are available, starting negative. Hence $N\le n+m$, and if the initial sign of $\mu$ were $(-1)^n$ the required $m+1$ signs would start positive, impossible. Thus it starts with $(-1)^{n-1}$.
* Choose $y_i$ to be the **last** point of each of the first $n+m$ sign blocks. If $y_{j-1}\ge\tau_j$, the remaining contacts starting there require $m-j+1$ alternating signs of $Z^{(n)}$ starting with $(-1)^{n+j-1}$, opposite to the first available sign. This proves the left inequality in (5).
* Strictly after $\tau_j$, the measure must have at least $m-j+2$ sign blocks meeting that open ray. Indeed start just after the zero where $|K|$ is small, take $m-j+1$ alternating values with the first larger in absolute value, and end with zero beyond $l$. The first derivative has at least $m-j+2$ alternating signs there, and subsequent derivatives retain this many using the final compact-support zero only. Mollification can be restricted to radius less than the distance of the starting sample from $\tau_j$. If $y_{n+j-1}\le\tau_j$, at most $N-(n+j-1)\le m-j+1$ blocks would remain. This proves (5).

Finally $K$ has no zero on $[0,0.48]$ for all sufficiently large $n$, uniformly in $L$. Indeed the moment formula for the untruncated power gives
$$
 |1-K(t)|\le \frac{\|\mu\|_{\rm TV}t^{n-1}}{(n-1)!}
 \le n(2t)^{n-1}\qquad (t\ge0)
$$
by (3), since $D_{n-1}=\sigma_n$. Also the contact spacing obeys
$$
 y_i\ge \xi_i:=1-\cos(i\pi/n)\qquad (0\le i\le n,\ i<n+m).
 \tag{6}
$$
Otherwise take $y_i/\xi_i<\gamma<1$. The function $Z(\gamma t)-T_n(1-t)$ has weakly alternating signs at the $n+2$ ordered points
$y_0/\gamma,\ldots,y_i/\gamma,\xi_i,\ldots,\xi_n$.
This contradicts its strictly one-signed $n$th derivative: the first and last $n+1$ points give opposite weak signs of the $n$th divided difference. The strict derivative assertion holds a.e. with a uniform margin, so the divided differences are strict by the integral formula.

## 3. A barrier for spline interpolation

Interpolate at the $n+m$ contacts in (5) using the space with ordered basis
$$
 1,x,\ldots,x^{n-1},\quad (x-\tau_1)_+^{n-1},\ldots,(x-\tau_m)_+^{n-1}.
$$
Write $I$ for this interpolation operator, $L_i$ for the cardinal functions and, for $t\ge0$,
$$
 P_t(x)=\frac{(x-t)_+^{n-1}}{(n-1)!},\qquad S_t=P_t-I P_t .
$$

We recall the elementary determinant facts needed here. On nonnegative ordered nodes, the collocation matrix of
$1,x,\ldots,x^p,(x-u_1)_+^p,\ldots,(x-u_s)_+^p$
with strictly ordered nonnegative knots has all minors nonnegative. To see this, induct on $p$; for $p=0$ the matrix of steps (initial constant followed by threshold columns) has the assertion directly. For a selected minor, subtract successive rows, starting at the bottom. If the constant column occurs, expand along it; otherwise treat the first row also as a difference from zero at $x=0$. The remaining difference rows integrate the derivative columns on successive ordered intervals, and these columns belong to the preceding system up to positive factors. This proves the assertion by multilinearity. The full square determinant for nodes $x_0<\cdots<x_{p+s}$ is strictly positive if
$x_{j-1}<u_j<x_{j+p}$ for $1\le j\le s$. Indeed the intermediate derivative nodes $z_i\in(x_i,x_{i+1})$ can satisfy $z_{j-1}<u_j<z_{j+p-1}$ simultaneously on an open set: where present the extra lower and upper constraints on $z_i$ are $u_{i-p+1}<z_i<u_{i+1}$, compatible by the assumed inequalities. The step case is immediate. This proves invertibility here by (5). The full determinant is also nonnegative if the first node is negative and all knots are nonnegative, by translating nodes and knots together (the polynomial basis change has determinant one).

For $0<b\le0.48$ suppose the knots exceed $b$. For $u>0$ put
$$
 \Psi(u,b)=\frac{n-1}{u+b}+
 \sum_{j=0}^{n-1}\left(\frac1{u+\xi_j}-\frac1{u+b}\right)_+ .
 \tag{7}
$$
We prove that if
$$
 0\le d<b,\qquad d<k/\Psi(u,b)-u,
 \tag{8}
$$
then for $0\le x\le d$ we have
$$
 \begin{aligned}
 0&\le (-1)^{i+k}L_i^{(k)}(x)\le |L_i^{(k)}(0)|,\\
 0&\le (-1)^{n+j+k} S_t^{(k)}(x)\le |S_t^{(k)}(0)|
 \quad (t\ge b,\ \tau_j<t<\tau_{j+1}).
 \end{aligned}
 \tag{9}
$$
For $t\ge y_{n+m-1}$ the latter functions are zero on $x<b$. Sign at $x=0$ holds without (8) for all $t>0$ off the knots by choosing $b$ smaller than $t$.

### The first polynomial piece

For $L_i$ consider the homogeneous collocation conditions on all contacts other than $y_i$; for $S_t$ consider those on all contacts, inserting $t$ as an additional knot, distinct from the others. In either case there is one more column than row and full row rank by invertibility above. Denote by $z_1,\ldots,z_q$ the imposed zeros below $b$, so $q\le n-1$ by (6) for large $n$. On $x<b$ the spline is a polynomial of the form
$$
 \prod_{\nu=1}^q(x-z_\nu)\ Q(x-b),\qquad \deg Q\le n-1-q .
 \tag{10}
$$
The coefficients of $Q$ alternate weakly. In fact in the variable $v=x-b$ the remaining collocation matrix on nodes $v\ge0$ uses the polynomial columns
$$
 \prod_{\nu=1}^q(v+b-z_\nu)\ v^i,\qquad 0\le i\le n-1-q,
$$
followed by the appropriately translated truncated powers. This matrix has nonnegative minors: the change from the ordinary polynomial columns is a product of rectangular bidiagonal matrices with nonnegative entries, one multiplication by $v+b-z_\nu$ at a time, with identity on the truncated-power columns. Apply Cauchy–Binet. The new matrix still has a one-dimensional nullspace, since we have simply imposed the first $q$ zero conditions exactly. The alternating vector of maximal minors therefore gives the claimed signs, allowing a common factor.

Thus (10) is a sum of terms of the form
$$
 \prod_{\nu=1}^q(z_\nu-x)\ (b-x)^h
 \tag{11}
$$
with coefficients all of one sign. For $L_i$ this sign, if nonzero, is $(-1)^i$: evaluate at $x<0$ using the cardinal determinant with row $i$ replaced by evaluation at $x$ and moved to the top. For $S_t$ the sign is $(-1)^{n+j}$: in the reduced matrix the positive coefficient of the extra truncated power is in column $n-q+j$ counting from zero, and (10) contributes $(-1)^q$ upon passage to (11).

### Differentiating the pieces

For a nonconstant polynomial with real roots $z_i$ counted with multiplicity write $\psi(x)=\sum_i1/(z_i-x)$ to the left of all its roots. The first root of its $k$th derivative, if there is one, is at least $x+k/\psi(x)$. Here is the usual barrier argument. For a degree at least two take $0<h\le1/\psi(x)$, so $x+h$ is strictly left of all roots. Put $a_i=1/(z_i-x-h)$ and $b_i=1/(z_i-x)$. Then the derivative polynomial has barrier at $x+h$ equal to
$$
 \sum a_i-\frac{\sum a_i^2}{\sum a_i}\le\sum b_i .
$$
Indeed $\sum(a_i-b_i)=h\sum a_i b_i\le\sum a_i b_i/\sum b_i\le\sum a_i^2/\sum a_i$, the last by ordering since $a_i/b_i=1+h a_i$ is increasing in $a_i$. Iterate with the same step and use Rolle interlacing.

For every term (11) its barrier at $-u$ is at most (7) by (6) and the degree cap. Thus under (8) the derivatives of orders $k,k+1$ of these terms on $[0,d]$ have weak signs $(-1)^k,(-1)^{k+1}$, respectively (including constant and zero derivatives). This proves (9). At zero the signs follow directly from (11).

## 4. The endpoint neighborhood

Taylor integration and exactness on polynomials give
$$
 F^{(k)}(x)=\sum_i L_i^{(k)}(x)F(y_i)+
               \int_0^L S_t^{(k)}(x)F^{(n)}(t)\,dt.
 \tag{12}
$$
For $k=n-1$ the integrand at $t=x$ is immaterial. At $x=0$ the corresponding triangle bound is an equality for $F=Z$ by (5) and (9), since the error kernel vanishes beyond the last contact. In particular
$$
 E_k=\sum_i|L_i^{(k)}(0)|+\sigma_n\int_0^L|S_t^{(k)}(0)|\,dt .
 \tag{13}
$$
Thus if (8) holds, all contact and $t\ge b$ terms of the triangle bound at $d$ are no larger than their counterparts at zero.

For $0<t<b$ use the full polynomial $(x-t)^{n-1}/(n-1)!$ in the interpolation formula for $P_t$. For $x=0,d$ this gives
$$
 \left|\ |S_t^{(k)}(x)|-\frac{(t-x)_+^{r-1}}{(r-1)!}\ \right|
 \le \sum_{y_i<t}|L_i^{(k)}(x)|\frac{(t-y_i)^{n-1}}{(n-1)!}.
$$
For $r=1$ the power means the indicator $t>x$. By (3), (9) and (13) the integral of the right side is at most $D_k b^n/n!$. Hence $|F^{(k)}(d)|<E_k$ uniformly over (2) as soon as (8) and
$$
 2 b^k\frac{r!D_k}{n!}<1-(1-d/b)^r
 \tag{14}
$$
hold. Here we used the difference of the leading integrals $[b^r-(b-d)^r]/r!$. If (8), (14) hold for $d=d_0>0$, they hold for every smaller positive $d$ upon multiplying $b,u$ by $d/d_0$. Indeed the barrier with all real roots capped at $b$ increases by at most the reciprocal scaling: (7) is the sum over the capped $\xi_j$ minus $1/(u+b)$, and $\xi_{n-1}\ge b$ for the orders considered.

We now verify two explicit ranges for all sufficiently large $n$:
$$
 \begin{array}{ll}
 k\ge50: & d_0=0.155\,\alpha^2,\quad \alpha=k/n;\\
 r\ \text{fixed}: & d_0=0.30 .
 \end{array}
 \tag{15}
$$
For the first use $b=0.70\,\alpha/(1+\alpha/2)$ and $u=0.08\,\alpha^2$. From the decreasing sum in (7),
$$
 \Psi(u,b)\le
 \frac1u+\frac{n}{\sqrt{u(u+2)}}+
 \frac{n(1-\sqrt{2b}/\pi)}{u+b}.
$$
Indeed $\sum_{j=0}^{n-1}(u+\xi_j)^{-1}$ is bounded by its first term plus $n$ times the mean integral on $[0,\pi]$, evaluated by the half-angle substitution. At least $n\sqrt{2b}/\pi$ terms have $\xi_j<b$ by $1-\cos t\le t^2/2$. The last summand after multiplication by $\alpha/n$ is at most $1/0.70$: equivalently it suffices that
$$
 \sqrt\alpha\left(\frac{0.70}{2+\alpha}-0.08\right)
 \le \frac{0.70}{\pi}\sqrt{\frac{1.4}{1+\alpha/2}} .
$$
The left is at most $0.20$ by splitting at $\alpha=1/2$, and the right exceeds $0.21$. Thus
$\alpha\Psi/n\le1/(0.08k)+2.5+1/0.70\le 0.25+2.5+1/0.70$,
which yields (8).

The Chebyshev derivative product gives
$$
 \frac{r!D_k}{n!}=\frac{n(n+1)\cdots(n+k-1)}{(2k-1)!!}
 \le\left(\frac{e(n+k/2)}{2k}\right)^k .
$$
Use the arithmetic-geometric mean and $(2k-1)!!\ge(2k/e)^k$ by midpoint integration of $\log t$. Thus the left side of (14) is at most $2(0.35 e)^k<0.18$ for $k\ge50$. Its right side is at least $1-\exp[-(0.155/0.70)r\alpha]>0.19$ since $r\alpha=kr/(k+r)\ge50/51$. This proves the first range.

For the second take $b=0.48$, $u=10$. At most $n/3+1$ of the $\xi_i$ are below $b$. Therefore
$$
 \limsup \Psi(u,b)/n\le 1/30+(2/3)/10.48<1/10.30 .
$$
Since $\alpha\to1$, this proves (8). The left side of (14) tends to zero since $0.48\cdot3e/4<1$, proving (15).

## 5. Interior estimates on a Chebyshev interval

For $0<d\le L/2$ put $c=\max(0,d-1)$, so $[c,c+2]\subset[0,L]$. Use $x=1+c-d=(1-d)_+$, and consider $f(x)=F(1+c-x)$ on $[-1,1]$. We need bounds for $|f^{(k)}(x)|/D_k$ at $0\le x\le1-d_0$.

We use the prior nodal comparison
$$
 |f^{(k)}(x)|\le |T_n^{(k)}(x)|\quad
 \text{at }x=1\text{ and at zeros of }T_n^{(k+1)}
 \tag{16}
$$
under (2), see [Shadrin, proof of Lemma 7.3, p. 17](https://arxiv.org/pdf/1210.7708#page=17) and the endpoint theorem there. Suppose $r\ge2$. Write
$$
 B_s=\frac{D_{s+1}}{D_s}=\frac{n^2-s^2}{2s+1},\quad
 B=B_k,\quad t=B(1-x),\quad
 Y(t)=f^{(k)}(x)/D_k,\quad Q(t)=T_n^{(k+1)}(x)/D_{k+1}.
$$
Let $t_j$ be the $r-1$ positive simple roots of $Q$ and $Q_j(t)=Q(t)/(1-t/t_j)$. Interpolation at $0,t_1,\dots,t_{r-1}$ gives
$$
 |Y(t)|\le (1+t/r)|Q(t)|
       +\frac{2t}{2k+1}\sum_j\frac{|Q_j(t)|}{t_j}.
 \tag{17}
$$
Indeed the cardinal at zero is $Q$. For the other terms put $V=T_n^{(k)}(x)/D_k$, so $V'=-Q$ in the $t$ coordinate. The differentiated Chebyshev equation
$$
 (1-x^2)Z''-(2s+1)x Z'+(n^2-s^2)Z=0,\qquad Z=T_n^{(s)}
 \tag{18}
$$
in $x$ gives $V(t_j)=t_j(2-t_j/B)Q'(t_j)/(2k+1)$. Using (16) bounds the corresponding cardinal contributions by $t(2-t_j/B)|Q_j(t)|/((2k+1)t_j)$. The divided-difference remainder is bounded by the absolute value of the one for $V$, since $|Y^{(r)}|\le|V^{(r)}|$ a.e., with $V^{(r)}$ constant. The remainder for $V$ is $-tQ(t)/r$ by the leading coefficient. These facts prove (17).

Put $H=k(1-\alpha^2)$ as before, and now assume $k\ge50$, $r\to\infty$. We need two versions of the interior estimate:
$$
 \begin{array}{ll}
 k\to\infty:&
 \displaystyle\sup_{t\in[Bd_0,B]} |Y(t)|
 \le \exp[-(0.0775-o(1))H];\\[1mm]
 k\ \text{fixed}:&
 \displaystyle\limsup_{n\to\infty}\sup_{t\in[Bd_0,B]} |Y(t)|
 < (8/(\pi e))^k ,
 \end{array}
 \qquad d_0=0.155\,\alpha^2 .
 \tag{19}
$$
All estimates are uniform over admissible functions. We may take $r\ge1000$. In the first case $H\to\infty$.

**Before $t_*=0.2H$.** For $s=k+1,\dots,k+4$, $T_n^{(s)}$ has no zero up to $t_*$ from the endpoint. Indeed for $x=\cos v$ the function $(\sin v)^s T_n^{(s)}(\cos v)$ solves by (18)
$$
 z''+[n^2-s(s-1)\csc^2 v]z=0 .
$$
It starts positive and increasing near $0$, and stays positive up to $\sin v=\sqrt{s(s-1)}/n$ in the first quadrant by convexity while positive. In the $t$ coordinate this goes at least to $B k(k+1)/(2n^2)\ge H/4$. The product over the real roots then gives
$$
 0\le T_n^{(s)}(1-t/B)/D_s\le e^{-(B_s/B)t}
 \qquad(0\le t\le t_*).
$$
We have
$$
 \frac{B_{k+i}}{B}=(1-i/r)(1+i/(n+k))\frac{2k+1}{2k+2i+1},
 \tag{20}
$$
which is at least $0.94$ for $1\le i\le2$, at least $0.92$ for $1\le i\le4$, and tends to one if both $k,r\to\infty$. Also $B_s$ decreases with $s$. In (17) the sum equals $-Q'$ up to $t_*$. With $\beta=B_{k+2}/B$ this yields
$$
 |Y(t)|\le (1+t/r+2t/(2k+1))e^{-\beta t}.
$$
Now $Bd_0=0.155\,kH/(2k+1)$ and $H/r\le2$. This proves the first line of (19) on this range. For fixed $k\ge50$, $H\to k$, $t/r\to0$ uniformly up to $t_*$, and
$0.94\cdot0.155\cdot50/101>0.072$. Thus the limsup here is at most $1.2e^{-0.072k}<(8/(\pi e))^k$.

**From $t_*$ to $4H$.** For $s=k+1,k+2,k+3$, the quantity
$$
 Z^2+\frac{1-x^2}{n^2-s^2}(Z')^2,\qquad Z=T_n^{(s)}(x)/D_s
$$
is nondecreasing in $x\in[0,1]$: its derivative by (18) is $4sx(Z')^2/(n^2-s^2)$. At $t_*$ the bound for $Z$ and $Z'=B_s T_n^{(s+1)}/D_{s+1}$ gives an upper bound $(1+2t_*/(2s+1))e^{-0.368H}$ for this quantity. Therefore for $t_*\le t\le B$,
$$
 |Q|,\ |Q'|,\ |Q''|\le 1.1 e^{-0.184H}.
$$
For all $t\ge0$, by Cauchy–Schwarz and $\sum 1/t_j=B_{k+1}/B\le1$,
$$
 \left(\sum_j |Q_j|/t_j\right)^2
 \le\sum_j Q_j^2/t_j
 =-QQ'+t((Q')^2-QQ'') .
 \tag{21}
$$
The identity follows by logarithmic differentiation and continuation at the roots. Hence on the indicated middle range (17) gives
$$
 |Y|\le 1.1(9+4\sqrt{1+8H}) e^{-0.184H}.
$$
This suffices in (19): for fixed $k\ge50$ the limiting bound is at most $17\sqrt k\,e^{-0.184k}<(8/(\pi e))^k$.

**From $4H$ to $B$ if nonempty.** In this case $\alpha\le1/\sqrt8$ and $4H\ge3.5 k$. For $s=k+1,k+2,k+3$ we use the normalized Gegenbauer representation
$$
 \frac{T_n^{(s)}(x)}{D_s}=
 c_s\int_{-1}^1 (x+i\sqrt{1-x^2}v)^{n-s}(1-v^2)^{s-1}\,dv,
$$
with $c_s$ making the density have mass one. For instance, integrating the generating series $(1-z(x+i\sqrt{1-x^2}v))^{-2s}$ gives $(1-2xz+z^2)^{-s}$ by the beta moments $(1/2)_j/(s+1/2)_j$ for $v^{2j}$ (rising factorials). The degree $n-s$ coefficient solves (18) by differentiation of that generating function, so normalization at one gives the representation.

Integrate by parts $s-1$ times taking antiderivatives of the power; boundary terms vanish and the differentiated weight is up to sign $2^{s-1}(s-1)!$ times the Legendre polynomial of degree $s-1$, bounded by one. Hence
$$
 \left|\frac{T_n^{(s)}(x)}{D_s}\right|
 \le\frac{2c_s\,2^{s-1}(s-1)!}
           {((n-s+1)\sqrt{t/B})^{s-1}}
 \le 2s (k/t)^{k/2}.
 \tag{22}
$$
For the last inequality $2c_s\le s$ by comparing the weight with $(1-|v|)^{s-1}$, and $m!\le (me^{-0.9})^m$ for $m\ge50$ by the integral upper bound $m\log m-m+1+\log m$. Use $s-1\le1.04 k$, $B\le n^2/(2k)$ and $(n-s+1)/n\ge 1-1/\sqrt8-2/1000$, so the resulting factor before $\sqrt{k/t}$ is less than one. We used the classical Legendre Rodrigues formula and sup bound here; the latter also follows by averaging $(x+i\sqrt{1-x^2}v)^m$ with arcsine density as in the generating-series argument.

By (20) the common bound $2(k+3)(k/t)^{k/2}$ applies to $Q,Q',Q''$. Thus (17) and (21) give
$$
 |Y|\le 12 k^{3/2}(k/t)^{(k-3)/2}
 \le 12 k^{3/2}(2/7)^{(k-3)/2}< e^{-0.1k}
$$
using $r\ge k$, $t\ge k$, $k\ge50$ (check at $50$ and then use logarithmic differentiation). This finishes (19).

## 6. The large-order comparison

Suppose $k,r\to\infty$. We prove
$$
 \log(D_k/E_k)\le \left(\frac{\log\pi-1}{2}+o(1)\right)H .
 \tag{23}
$$
This is where control near **both** ends of the half-line estimate matters. Write
$$
 J(x)=\int_0^x\log\cot(\pi t/2)\,dt,\qquad
 \omega=\begin{cases}1,&k\le n/2,\\ r^{-1/2},&k>n/2.\end{cases}
$$
From (3) and (M2) we may use $E_k\gtrsim \sigma_n^{k/n}\omega\, e^{nJ(\alpha)}$ with an absolute comparison constant.

The derivative product and Stirling give
$$
 \log\frac{D_k}{\sigma_n^{k/n}\omega\,e^{nJ(\alpha)}}
 = n\int_0^\alpha \ell(t)\,dt
 -\tfrac12\log(1-\alpha^2)-\tfrac{\alpha}{2}\log n
 -\log\omega+O(1),
 \quad
 \ell(t)=1-\log4+\log\frac{1-t^2}{t\cot(\pi t/2)} .
 \tag{24}
$$
Indeed $D_k=\prod_{i=0}^{k-1}(n^2-i^2)/(2i+1)$. In the logarithm of the numerator the left sum of $\log(1-t^2)$ differs from $n$ times the integral by $-\frac12\log(1-\alpha^2)+O(1)$: the trapezoid error after scaling is bounded by $C/n$ times the integral of the absolute second derivative, $O(1/r)$. For the denominator use $\log((2k-1)!!)=k\log(2k)-k+O(1)$, and $\log\sigma_n=n\log(2n/e)+\frac12\log n+O(1)$. For $k\le n/2$ the terms outside the integral in (24) are bounded above by a constant. For $k>n/2$ they are at most $\frac12(r/n)\log n+O(1)=o(H)$, even if $r$ grows very slowly.

We have $\int_0^1\ell=0$ by direct integration. The Euler products for sine and cosine yield
$$
 \ell(t)=1+\log(\pi/8)+
 \sum_{j\ge1}\log\frac{1-t^2/(2j)^2}{1-t^2/(2j+1)^2}
 =1+\log(\pi/8)-\sum_{i\ge1}a_i t^{2i},\qquad a_i>0 .
$$
These series converge absolutely through $t=1$, where $\ell(1)=1-\log\pi$. Thus
$$
 \frac{\int_0^\alpha\ell(t)\,dt}{\alpha(1-\alpha^2)}
 =\sum_{i\ge1}\frac{a_i}{2i+1}
   (1+\alpha^2+\cdots+\alpha^{2i-2})
 \le\sum_{i\ge1}\frac{i a_i}{2i+1}
 =-\ell(1)/2 .
$$
This proves (23). Since $(\log\pi-1)/2<0.0724<0.0775$, the first line of (19) contradicts $|F^{(k)}(d)|\ge E_k$ outside the first range of (15) for both $k,r$ tending to infinity. Inside that range strict comparison was already proved.

## 7. Fixed orders at the two ends

We give the needed half-line lower tests explicitly. Only lower bounds are needed, not sharpness of any fixed-order asymptotics. Use $p,b_j,G,H_0$ as in (M3), (M15), writing $H_0=G^{(n)}$ to distinguish it from our exponent scale. Recall
$$
 p(iv)p(-iv)=1+v^{2n},\qquad p(z)=z^n p(1/z),\qquad
 p(z/n)\to e^{az},\quad a=2/\pi .
 \tag{25}
$$
The last convergence is locally uniform by the product in M and $\sum\omega_j=\csc(\pi/(2n))$. For a real continuous weight $w$ supported on $[0,\infty)$ with $w(0)=0$ and $w,\widehat w$ integrable, take $\lambda>0$ and
$$
 f(t)=\frac{(-1)^{n+1}}{\lambda}\int w(y)H_0(t+y/\lambda)\,dy .
$$
By (M15) and Fourier inversion as in (M19), on $t\ge0$,
$$
 \begin{aligned}
 f(t)&=\frac{(-1)^{n+1}}{2\pi}\int e^{iv\lambda t}
          \frac{(i\lambda v)^n\widehat w(-v)}{p(i\lambda v)}\,dv,\\
 f^{(n)}(t)&=\frac1{2\pi}\int e^{iv\lambda t}
          \frac{\widehat w(-v)}{p(i\lambda v)}\,dv .
 \end{aligned}
 \tag{26}
$$
Here $\widehat w(v)=\int e^{-ivy}w(y)\,dy$. The constant subtracted in the transform of $H_0$ extended by zero contributes $w(-\lambda t)=0$ also at $t=0$.

### Fixed $r=n-k\ge1$

Choose $\lambda=1/n$ and $w\in C_c^\infty((0,a))$ with $0\le w\le1$. By (25) and dominated convergence on the Fourier side we have uniformly in $t\ge0$
$$
 f(t)=o(1),\qquad f^{(n)}(t)=w(a-t/n)+o(1).
$$
We claim that
$$
 (-1)^r n^{-r} f^{(n-r)}(0)
 \longrightarrow
 \int_0^a w(y)\frac{(a-y)^{r-1}}{(r-1)!}\,dy .
 \tag{27}
$$
Indeed Taylor expand $H_0^{(n-r)}(ny)$ at zero through degree $r-1$, with integral remainder. By (M15) the polynomial part after the prefactors in (27) becomes
$$
 \sum_{j=0}^{r-1}(-1)^j\frac{b_{r-1-j}}{n^{r-1-j}}\frac{y^j}{j!},
$$
which tends to $(a-y)^{r-1}/(r-1)!$ by (25). The integrated remainder, up to sign, pairs $n G(nz)$ extended by zero with
$\int_z^\infty w(y)(y-z)^{r-1}\,dy/(r-1)!$ on $z\ge0$. This test can be extended smoothly with compact support by cutting it off far to the left. Its value at $a$ is zero, and $nG(nz)\to\delta_a$ on Schwartz tests because its Fourier transform $1/p(iv/n)$ tends boundedly to $e^{-iav}$. This proves (27).

Taking $w$ approaching one inside $(0,a)$ yields
$\liminf C_{n,n-r}/n^r\ge a^r/r!$. Since $\sigma_n^{1/n}\sim2n/e$ and $D_{n-r}/\sigma_n\to1/r!$ (multiply the final $r$ inverse ratios $1/B_s$), (3) gives
$$
 \liminf E_{n-r}/D_{n-r}\ge(e/\pi)^r .
 \tag{28}
$$

By (15) it suffices to consider $0\le x\le0.70$. For fixed $r\ge3$, (17) gives
$$
 |Y|\le (2-x)x^{r-1}+o(1)\le1.30\cdot0.70^{r-1}+o(1).
$$
Indeed $B_{n-r}\to r$ and $T_n^{(n-r+1)}(x)/D_{n-r+1}\to x^{r-1}$ uniformly by the derivative ratios at $1$ and finite Taylor expansion. The sum in (17) is bounded for fixed $r$ since $\sum 1/t_j\le1$ and $t$ stays bounded, so its prefactor forces decay. The displayed upper bound is strictly smaller in the limit than (28), already at $r=3$, and the ratio decreases thereafter.

For $r=1,2$ we include a short direct argument. If strict comparison fails, compactness gives a function attaining the class-wide maximal derivative magnitude at an interior point, since the endpoint value either falls short of that maximum or is equalled at an interior point. For $r=2$ the next derivative vanishes at this stationary point. Take $U$ a random convex combination of $\cos(j\pi/k)$, $0\le j\le k$, with weights uniform on the simplex. The divided-difference formula gives
$$
 |\mathbb E f^{(k)}(U)|\le 2^{k-1}k!,
$$
by alternating the samples as for $T_k$; here $f(x)=F(1+c-x)$ as in §5. We have $\mathbb E U=0$ and $\mathbb E U^2=1/(2(k+1))$ for $k\ge2$, by the simplex moments. Taylor's bound (using stationarity when $r=2$) therefore gives
$$
 |f^{(k)}(x)|\le 2^{k-1}k!+\sigma_n\,\mathbb E|U-x|^r/r! .
$$
Dividing by $D_k$ gives at most $0.70^r+o(1)$, contradicting (28).

### Fixed $k\ge3$

Here we show
$$
 \liminf E_k/D_k\ge (8/(\pi e))^k .
 \tag{29}
$$
In (26) take $\lambda=n$ and the weight
$w(y)=y^{1/2}e^{-\epsilon y}/\Gamma(3/2)$ for $y>0$, zero otherwise, for fixed $\epsilon>0$. Its transform is $(\epsilon+iv)^{-3/2}$. The two multipliers in (26) have modulus at most one. By reciprocity in (25) and dominated convergence,
$$
 \|f^{(n)}\|_\infty=o(1),\qquad
 (-1)^{n+1}f(x/n)=I_\epsilon(x)+o(1)
 \quad\text{uniformly for }x\ge0,
$$
where
$$
 I_\epsilon(x)=\frac1\pi\operatorname{Re}
 \int_0^\infty e^{i(vx+a/v)}(\epsilon-iv)^{-3/2}\,dv .
$$
This convergence also gives convergence of each fixed derivative at $x=0$. Indeed for any fixed $j$ the half-line bound (M2) gives $C_{n,j}=O_j(n^j)$, so on the rescaled functions derivatives up to $j+1$ are uniformly bounded for fixed $\epsilon$. Compactness on $[0,1]$ then suffices.

A positive mixture avoids any sup-norm loss from oscillations. If $Y$ has gamma distribution of shape $3/2$ and scale $\epsilon$, then
$$
 I_\epsilon(x)=-\frac1{\sqrt\pi}
 \mathbb E\left[
 \mathbf1_{\{Y<a\}}\frac{\cos(2\sqrt{(a-Y)x})}{\sqrt{a-Y}}
 \right].
 \tag{30}
$$
Indeed insert damping $e^{-\delta/v}$ in the integral and use
$(\epsilon-iv)^{-3/2}=e^{3\pi i/4}v^{-3/2}\mathbb E e^{-iY/v}$.
With $s=1/v$ the inner integral becomes
$$
 \int_0^\infty s^{-1/2}e^{-p s-q/s}\,ds
 =\sqrt{\pi}\,p^{-1/2} e^{-2\sqrt p\sqrt q},
 \quad p=\delta-i(a-Y),\quad q=-ix ,
$$
using principal square roots. For positive parameters this identity follows by differentiating in $q$, substituting $s\mapsto q/(ps)$ to get the first-order equation and using the value at zero. Analytic continuation and dominated convergence give the displayed range. Fubini with damping is legitimate, and as $\delta\downarrow0$ the last expression is bounded by $\sqrt\pi\,|a-Y|^{-1/2}$, integrable against the gamma density. Multiplication by $e^{3\pi i/4}$ gives a purely imaginary limit for $Y>a$ and yields (30) otherwise.

Thus $\|I_\epsilon\|_\infty=|I_\epsilon(0)|>0$ and
$$
 \lim_{\epsilon\downarrow0}
 \frac{|I_\epsilon^{(k)}(0)|}{|I_\epsilon(0)|}
 =(4a)^k\frac{k!}{(2k)!}.
$$
This follows by expanding the cosine and using concentration at $Y=0$; on $[a/2,a]$ the density tends uniformly to zero despite the integrable weight in (30). Normalize (26) by the larger of the two sup norms, first let $n\to\infty$ and then $\epsilon\downarrow0$. This gives
$\liminf C_{n,k}/n^k\ge(4a)^k k!/(2k)!$.
Since $D_k\sim n^{2k}2^k k!/(2k)!$, (3) proves (29).

For fixed $k\ge50$ this contradicts the second line of (19) if the interior value is at least $E_k$, once (15) has excluded the endpoint neighborhood. For $3\le k\le49$ use [Shadrin, Proposition 2.5 and Corollary 7.2, pp. 5 and 17](https://arxiv.org/pdf/1210.7708#page=5) on the same subinterval as in §5. If strict comparison fails use an interior global maximizer as above, so $f^{(k+1)}(x)=0$. For $n$ large these estimates apply with $2\le k\le n-3$ and the cap $\sigma_n$. They give
$$
 \frac{|f^{(k)}(x)|}{D_k}\le
 \max\left\{\frac3{2k+1},\
 \frac{n-1}{(k+1)(n-1+k)}
 \left(4+\frac{2(k+1)}{n-k-1}\right)^{k/n}\right\},
$$
using the first bound up to the largest zero of $T_n^{(k+1)}$, the stationary bound beyond it. The limit $3/(2k+1)$ is strictly below $(8/(\pi e))^k$ in this range: the logarithm of $(2k+1)(8/(\pi e))^k/3$ is concave in $k$ and positive at both ends (use $\pi<22/7$, $e<2.719$). This contradicts (29).

## 8. Conclusion

If strict endpoint comparison in the claimed range failed for arbitrarily large $n$, take a sequence of such orders with the corresponding $k\ge3$ and lengths $L\ge2$. A subsequence either has $k,r\to\infty$, or one of them fixed. The three cases have been excluded in §§6–7 with estimates independent of $L$. This proves the claimed strict comparison. The remaining parameters in (1) follow from the cited prior results.
