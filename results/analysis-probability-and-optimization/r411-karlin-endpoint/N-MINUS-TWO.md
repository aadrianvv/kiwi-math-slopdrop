# Karlin's endpoint conjecture for derivative order $n-2$

Research draft, 14 December 2026.

## Theorem

For $n\ge4$, $\sigma>0$, $k=n-2$, let
$$
m_k(x)=\sup\{|f^{(k)}(x)|\colon f\in W^{n,\infty}[-1,1],
\ \|f\|_\infty\le1,\ \|f^{(n)}\|_\infty\le\sigma\}.
$$
Then
$$
m_k(x)<m_k(-1)=m_k(1)\quad\text{for }-1<x<1 .
$$

For the finite-interval Landau–Kolmogorov conjecture of Karlin and the existing result identifying the endpoint extremal, see A. Shadrin, [*The Landau–Kolmogorov inequality revisited*, §§1–2](https://arxiv.org/pdf/1210.7708#page=2), [published paper](https://doi.org/10.3934/dcds.2014.34.1183). Endpoint maximality for all $k$ when $\sigma\le\sigma_n=2^{n-1}n!$ and for $k=1,2$ for arbitrary $\sigma$ is given in Theorems 1.3 and 1.4 there; Theorem 1.5 includes further small cases. The point here is unrestricted $n$ for $k=n-2$, including $\sigma>\sigma_n$. No assertion for general $k$ is made.

We use the same endpoint dual device as in [the $k=n-1$ proof](PENULTIMATE.md), but the perturbation now works only at a stationary point and the size of the dual measure must be bounded using a putative interior maximum.

## 1. Reduction and a stationary interior bound

Rescale to $[0,L]$ by $F(t)=f(-1+2t/L)$, with
$$
L=2\max\{1,(\sigma/\sigma_n)^{1/n}\},\qquad S=\sigma(2/L)^n .
$$
Now $\|F\|_\infty\le1$, $\|F^{(n)}\|_\infty\le S$, where $L\ge2$, $0<S\le\sigma_n$, and either $L=2$ or $S=\sigma_n$. All $k$th derivatives scale by the same positive factor. Use real functions; a phased real part at the evaluation point gives the same suprema for complex functions.

Let $E=\sup |F^{(k)}(0)|$ and $M=\sup\|F^{(k)}\|_\infty$. These suprema, and the pointwise ones, are attained by compactness in $C^{n-1}$: the bounded integral Taylor remainder and values at $n$ fixed points bound the initial Taylor coefficients, while $F^{(n-1)}$ is $S$-Lipschitz and remains so in the limit. If the assertion were false, some global maximizer would attain $M$ at an interior point. Indeed if $M>E$ this is necessary, and if $M=E$ use pointwise attainment at a point of equality. Reflecting and adjusting the sign, suppose
$$
0<d\le L/2,\qquad F^{(k)}(d)=M\ge E>0,\qquad F^{(k+1)}(d)=0.
\tag{1}
$$
Stationarity holds since $k=n-2$ and $F\in C^{n-1,1}$.

Write $a=\max(0,d-1)$ and $b=1+a-d=(1-d)_+$. Then $[a,a+2]\subset[0,L]$. Use the $k+1$ nodes $y_j=1+a-\cos(j\pi/k)$, $0\le j\le k$, and their random convex combination $U=\sum_j W_j y_j$, where $W$ is uniform on the simplex of nonnegative weights summing to one. By the Hermite–Genocchi formula
$$
\left|\mathbb E F^{(k)}(U)\right|=
\left| k!\sum_j\frac{F(y_j)}{\prod_{i\ne j}(y_j-y_i)}\right|
\le 2^{k-1}k!=\frac{\sigma_n}{4n(n-1)}.
$$
The bound follows by substituting alternating values from $T_k(1+a-t)$, $T_j(\cos\theta)=\cos j\theta$. Also $\mathbb E U=1+a$ and
$$
\operatorname{Var}U=\frac{\sum_{j=0}^k\cos^2(j\pi/k)}{(k+1)(k+2)}=\frac1{2(n-1)}
$$
by the simplex moments $\mathbb E W_i W_j=(1+\mathbf1_{i=j})/((k+1)(k+2))$ and $k\ge2$. Taylor's theorem at the stationary point gives
$$
E\le M\le\frac{\sigma_n}{4n(n-1)}+
S\left(\frac{b^2}{2}+\frac1{4(n-1)}\right).
\tag{2}
$$

## 2. The range $d\ge1/2$

In this range $b\le1/2$. Put
$$
c_n=\frac1{4n(n-1)},\qquad
C_n=c_n+\frac1{4(n-1)}=\frac{n+1}{4n(n-1)} .
$$
We use the strict comparison
$$
\frac18+C_n <\frac18\,2^{4/n}\le \frac14
\qquad(n\ge4).
\tag{3}
$$
Indeed $\log 2>2/3$ and $e^t>1+t+t^2/2$ for $t>0$ give
$n(2^{4/n}-1)>8/3+32/(9n)>2(n+1)/(n-1)$, the last inequality being $6n^2-10n-32>0$.

For $S=\sigma_n$ take $F_0(t)=2(1-ct)_+^n-1$ with $c=2^{1-2/n}$. It satisfies the bounds as $\|F_0^{(n)}\|_\infty=2n!c^n=\sigma_n$. This standard lower test (compare the Stechkin bound in [Shadrin, §10](https://arxiv.org/pdf/1210.7708#page=23)) gives
$$
E\ge |F_0^{(k)}(0)|=\sigma_n/(2c^2)=\sigma_n 2^{4/n}/8>M
$$
by (2)–(3). For $L=2$, instead take
$$
(1-S/\sigma_n)T_k(1-t)+(S/\sigma_n)T_n(1-t).
$$
Its two $k$th derivatives at $0$ have matching signs. The Chebyshev coefficients yield
$T_n^{(n-2)}(1)/\sigma_n=(2n-3)/(4(n-1))>1/4$.
Consequently
$$
E\ge c_n\sigma_n+S\left(\frac{2n-3}{4(n-1)}-c_n\right)>M
$$
by (2)–(3). Both cases contradict (1).

## 3. The range $0<d\le1/2$

Embed $W^{n,\infty}[0,L]$ by $G\mapsto(G,G^{(n)}/S)$ in $C[0,L]\oplus_\infty L^\infty[0,L]$. On the image the linear functional $G\mapsto G^{(k)}(0)$ has norm $E$. A norm-preserving Hahn–Banach extension has first component a signed measure $\mu$ and second component $\Lambda$, with $\|\mu\|_{\rm TV}+\|\Lambda\|=E$. Testing polynomials gives
$$
\int y^j\,d\mu(y)=k!\mathbf1_{\{j=k\}}\quad(0\le j<n),\qquad
\int \frac{(y-t)^{n-1}}{(n-1)!}\,d\mu(y)=-t .
$$
In particular both Jordan masses equal $\|\mu\|_{\rm TV}/2$. Write
$$
K(t)=\int_{[t,L]}\frac{(y-t)^{n-1}}{(n-1)!}\,d\mu(y).
$$
Taylor integration and the fact that $G^{(n)}/S$ ranges over all of $L^\infty$ in this linear space identify $\Lambda$ as integration against $-SK(t)\,dt$. Thus
$$
G^{(k)}(0)=\int G\,d\mu-\int_0^L K G^{(n)},\qquad
E=\|\mu\|_{\rm TV}+S\int_0^L |K| .
$$
The moment identity gives
$$
|K(t)+t|\le\frac{\|\mu\|_{\rm TV}}{2}\frac{t^{n-1}}{(n-1)!}
$$
by bounding the omitted portion $y<t$, whose integrand has one sign.

By stationarity, $F^{(k)}(d)=F^{(k)}(0)-\int_0^d tF^{(n)}(t)\,dt$. The kernel in the formula for $F^{(k)}(0)$ is therefore replaced by $K+t\mathbf1_{[0,d]}$. Since $|K+t|-|K|\le2|K+t|-t$, we get
$$
M\le E+S\left(-\frac{d^2}{2}+\|\mu\|_{\rm TV}\frac{d^n}{n!}\right).
\tag{4}
$$

Finally (2) implies
$$
\frac{\|\mu\|_{\rm TV}}{\sigma_n}(2d)^{n-2}
\le\frac E{\sigma_n}(2d)^{n-2}
\le\left(C_n+\frac{(1-d)^2}{2}\right)(2d)^{n-2}
\le C_n+\frac18<\frac14.
$$
The product increases on $[0,1/2]$, since $d^{n-2}(1-d)^2$ is increasing up to $(n-2)/n\ge1/2$; the final comparison is (3), including $n=4$. As $\sigma_n/n!=2^{n-1}$, this makes the parenthesis in (4) strictly negative. This contradiction completes the proof.
