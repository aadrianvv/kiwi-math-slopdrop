# Karlin's endpoint conjecture for the penultimate derivative

Research draft, 14 December 2026.

## Statement and scope

Let $n\ge2$ be an integer, $\sigma>0$, and
$$
\mathcal F_\sigma=\{f\in W^{n,\infty}[-1,1]\colon
\|f\|_\infty\le1,\quad\|f^{(n)}\|_\infty\le\sigma\}.
$$
We use the $C^{n-1,1}$ representative, and real functions. Put
$m_k(x)=\sup_{f\in\mathcal F_\sigma}|f^{(k)}(x)|$.

**Theorem.** For every $n$ and $\sigma$ as above,
$$
m_{n-1}(x)<m_{n-1}(-1)=m_{n-1}(1)
\qquad(-1<x<1).
\tag{1}
$$
Thus $\sup_{f\in\mathcal F_\sigma}\|f^{(n-1)}\|_\infty$ is the sharp endpoint value, and any maximizer can attain it only at an endpoint. The same holds for complex functions by taking a suitably phased real part. For $\sigma=0$ the derivative in question is constant and only the non-strict assertion holds.

This is the case $k=n-1$ of the finite-interval Landau–Kolmogorov endpoint problem of Karlin. For the precise conjecture and the existing endpoint-spline characterization, see A. Shadrin, [*The Landau–Kolmogorov inequality revisited*](https://arxiv.org/pdf/1210.7708#page=2), §§1–2 and the references to S. Karlin, *Oscillatory perfect splines and related extremal problems* (1976); see also the [published paper](https://doi.org/10.3934/dcds.2014.34.1183). In particular, the known endpoint extremal description supplies the value via a Zolotarev polynomial or spline; our argument concerns the location of the maximum, not a new explicit evaluation at the endpoint.

Shadrin's Theorems 1.3 and 9.1 already give endpoint maximality up to $\sigma_n=2^{n-1}n!$, Theorem 1.4 covers $k=1,2$ for arbitrary $\sigma$, and his historical discussion credits prior cases including all $n\le4$. His Theorem 1.5 covers additional low-order ranges for $5\le n\le11$, none of them $k=n-1$. The interest here is $k=n-1$ for arbitrary $n$ **above** $\sigma_n$, with strict comparison. This is not a proof for general $k$. The proof needs no assumption on the number or location of knots of any extremizer.

## 1. Normalization and averaged derivatives

By an affine change of variable work on $[0,L]$ with
$$
L=2\max\{1,(\sigma/\sigma_n)^{1/n}\},\qquad
S=\sigma (2/L)^n .
$$
The function $F(t)=f(-1+2t/L)$ has $\|F\|_\infty\le1$ and $\|F^{(n)}\|_\infty\le S$; the change is bijective and all penultimate derivatives scale by $(2/L)^{n-1}$. Thus
$$
L\ge2,\qquad 0<S\le\sigma_n,\qquad
\text{either }L=2\text{ or }S=\sigma_n.
$$
Write $E=\sup |F^{(n-1)}(0)|$ in this normalized class. It suffices by reflection to compare with $|F^{(n-1)}(d)|$ for $0<d\le L/2$.

For $n$ distinct nodes $y_i$ in the interval, let $U=\sum_i W_i y_i$ with $(W_i)$ uniform on the simplex $W_i\ge0,\ \sum_i W_i=1$. By the Hermite–Genocchi divided difference formula,
$$
\mathbb E F^{(n-1)}(U)=(n-1)!\sum_i
\frac{F(y_i)}{\prod_{j\ne i}(y_i-y_j)}.
\tag{2}
$$
Its absolute value is bounded by substituting alternating $\pm1$ at the ordered nodes, since the denominators alternate. Write $T_j(\cos\theta)=\cos j\theta$.

For $y_i=1-\cos(i\pi/n)$, $0\le i\le n-1$, the alternating data come from $T_n(1-t)$, whose penultimate derivative is $(-1)^{n-1}\sigma_n(1-t)$. Since $\mathbb E U=1-1/n$, (2) and Lipschitz continuity give
$$
|F^{(n-1)}(0)|\le \sigma_n/n+S(1-1/n)\le\sigma_n.
\tag{3}
$$
In particular $E$ is finite. It is attained by compactness: the $n$ initial Taylor coefficients are bounded using values at any fixed $n$ distinct nodes and the bounded integral remainder, so a maximizing sequence is precompact in $C^{n-1}$ and the limiting penultimate derivative is still $S$-Lipschitz.

## 2. Strict endpoint neighborhood by displacing a dual kernel

Embed $W^{n,\infty}[0,L]$ by $F\mapsto(F,F^{(n)}/S)$ into the maximum-norm product $C[0,L]\oplus_\infty L^\infty[0,L]$. On its image the linear functional $F\mapsto F^{(n-1)}(0)$ has norm $E$. Extend by Hahn–Banach with this norm. The first component of the extension is a signed Borel measure $\mu$ by Riesz representation, the second is a bounded functional $\Lambda$, and $\|\mu\|_{\rm TV}+\|\Lambda\|=E$.

Testing polynomials gives $\int y^j\,d\mu=0$ for $0\le j<n-1$ and $\int y^{n-1}\,d\mu=(n-1)!$. Thus
$$
\mu([0,L])=0,\qquad
\int_{[0,L]}\frac{(y-t)^{n-1}}{(n-1)!}\,d\mu(y)=1
\quad\text{for all }t.
$$
Set
$$
K(t)=\int_{[t,L]}\frac{(y-t)^{n-1}}{(n-1)!}\,d\mu(y).
$$
Taylor integration shows that
$$
F^{(n-1)}(0)=\int F\,d\mu-\int_0^L K(t)F^{(n)}(t)\,dt,
\qquad
E=\|\mu\|_{\rm TV}+S\int_0^L |K(t)|\,dt .
\tag{4}
$$
Indeed every $g\in L^\infty$ occurs as $F^{(n)}/S$ for some function in the linear space, so the formula identifies $\Lambda$ on the entire second component. In particular no countable-additivity assumption on the dual of $L^\infty$ is needed. As $K$ is continuous with $K(0)=1$, we have $\|\mu\|_{\rm TV}<E$.

Move the derivative evaluation to $d$. In (4) the kernel $K$ is replaced by $K-\mathbf1_{[0,d]}$. Moreover,
$$
|1-K(t)|=
\left|\int_{[0,t)}\frac{(y-t)^{n-1}}{(n-1)!}\,d\mu(y)\right|
\le \frac{\|\mu\|_{\rm TV}}{2}\frac{t^{n-1}}{(n-1)!}.
$$
The factor $1/2$ follows because the integrand has one sign there and both Jordan masses equal $\|\mu\|_{\rm TV}/2$. Since $|K-1|-|K|\le2|1-K|-1$, every admissible function satisfies
$$
|F^{(n-1)}(d)|
\le E+S\left(-d+\|\mu\|_{\rm TV}\frac{d^n}{n!}\right)<E
\qquad (0<d\le1/2),
\tag{5}
$$
using $\|\mu\|_{\rm TV}<E\le 2^{n-1}n!$ from (3). The bound is uniform over $F$.

## 3. Interior bound and endpoint test functions

Suppose $1/2\le d\le L/2$. Let $a=\max(0,d-1)$. Then $[a,a+2]\subset [0,L]$, and $d-a\in[1/2,1]$. Apply (2) to the $n$ nodes
$$
y_i=a+1-\cos(i\pi/(n-1)),\qquad i=0,\ldots,n-1 .
$$
The alternating data now come from $T_{n-1}(1+a-t)$ with constant derivative of order $n-1$ of magnitude $\sigma_n/(2n)$. The centered variable $Z=U-a-1$ is symmetric. By Lipschitz continuity, and since $\mathbb E|Z+v|$ is even and convex in $v$,
$$
|F^{(n-1)}(d)|\le\frac{\sigma_n}{2n}+S\mathbb E|U-d|
\le \frac{\sigma_n}{2n}+S A_n,\qquad
A_n=\mathbb E|Z+1/2|=\frac12+\mathbb E(|Z|-1/2)_+ .
\tag{6}
$$
We claim
$$
\frac1{2n}+A_n<2^{2/n-1}\le1.
\tag{7}
$$

Indeed for $n\ge4$, write $p_j=\sum_{i=0}^{n-1}\cos^j(i\pi/(n-1))$. Then $p_1=p_3=0$, $p_2=(n+1)/2$ and $p_4=(3n+5)/8$ by summing cosines. The simplex moment formula gives
$$
\mathbb E Z^4=\frac{24(p_2^2/8+p_4/4)}{n(n+1)(n+2)(n+3)}
=\frac3{4n(n+1)}.
$$
For example the general moment is $j!/[n(n+1)\cdots(n+j-1)]$ times the coefficient of $u^j$ in $\exp(\sum_{\ell\ge1} p_\ell u^\ell/\ell)$, by expanding the multinomial and using
$\mathbb E \prod W_i^{b_i}=(n-1)!\prod b_i!/(n+j-1)!$ when $\sum b_i=j$. By $(z-1/2)_+\le27z^4/32$ for $z\ge0$,
$$
\frac1{2n}+A_n\le\frac12+\frac1n
\left(\frac12+\frac{81}{128(n+1)}\right)
<\frac12+\frac{\log 2}{n}<2^{2/n-1}
$$
(the middle comparison uses $\log 2>2/3$). For $n=3$ we have $\mathbb E Z^2=1/6$, so $(z-1/2)_+\le z^2/2$ yields $1/(2n)+A_n\le3/4<2^{-1/3}$. For $n=2$, $Z$ is uniform on $[-1,1]$ and $1/4+A_2=7/8$. This proves (7).

Finally we compare (6) with $E$ in each regime.

* When $L=2$, take $(1-b)T_{n-1}(1-t)+b T_n(1-t)$ with $b=S/\sigma_n$. Its derivative of order $n$ has magnitude $S$, and the two endpoint derivatives of order $n-1$ have the same sign. Thus
$$
E\ge \sigma_n/(2n)+S(1-1/(2n))>\sigma_n/(2n)+S A_n .
$$
* When $S=\sigma_n$, take
$$
F(t)=2(1-ct)_+^n-1,\qquad c=2^{1-2/n}.
$$
This maps the half-line into $[-1,1]$, belongs to $W^{n,\infty}$, and satisfies $\|F^{(n)}\|_\infty=2n!c^n=S$. Consequently
$$
E\ge 2n!c^{n-1}=S\,2^{2/n-1}>\sigma_n/(2n)+S A_n .
$$
This elementary lower test is the penultimate case of the kind of lower bound credited to Stechkin in [Shadrin, §10, p. 23](https://arxiv.org/pdf/1210.7708#page=23). No sharp half-line constant is assumed.

Together with (5) this proves (1).
