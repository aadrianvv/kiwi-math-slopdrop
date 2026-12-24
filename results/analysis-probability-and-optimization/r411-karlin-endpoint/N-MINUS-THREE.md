# A third terminal order in Karlin's endpoint conjecture

Research draft, 14 December 2026. This note concerns $k=n-3$, not the full range of $k$. It uses a stationary-point cancellation and a dual endpoint perturbation, with a finite integer check for $5\le n\le15$.

## 1. Statement

Write $\sigma_n=2^{n-1}n!$, and let
$$
m_k(x)=\sup\{|f^{(k)}(x)|\colon f\in W^{n,\infty}[-1,1],
\quad \|f\|_\infty\le1,\quad\|f^{(n)}\|_\infty\le\sigma\}.
$$
We use real functions and their $C^{n-1,1}$ representatives. Taking a phased real part gives identical pointwise suprema for complex functions.

**Theorem.** For $n\ge5$, $k=n-3$, and $\sigma\ge\sigma_n$,
$$
m_k(x)<m_k(-1)=m_k(1)\qquad(-1<x<1).
$$

Together with the known smaller-$\sigma$ theorem this gives endpoint maximality for this order at every $\sigma>0$. For the problem of Karlin, the known endpoint extremal description and prior cases see A. Shadrin, [*The Landau–Kolmogorov inequality revisited*](https://arxiv.org/pdf/1210.7708#page=2), [published version](https://doi.org/10.3934/dcds.2014.34.1183). His Theorem 1.3 covers all orders for $\sigma\le\sigma_n$, Theorem 1.4 covers $k=1,2$ without a restriction on $\sigma$, and Theorem 1.5 already gives endpoint maximality for $k=n-3$ at $5\le n\le9$ in the high-budget range. The new high-budget range starts at $n=10$. We use his stationary and interior bounds, not the estimates based on numerical plots in his §10.

Set $L=2(\sigma/\sigma_n)^{1/n}\ge2$. Under $F(t)=f(-1+2t/L)$ the class becomes
$$
\|F\|_\infty\le1,\qquad \|F^{(n)}\|_\infty\le \sigma_n\quad\text{on }[0,L],
$$
and all derivatives of the given order scale by the same positive factor. In this class put
$$
g=F^{(k)}/\sigma_n,\qquad
E=\sup |g(0)|,\qquad M=\sup\|g\|_\infty.
$$
The class is compact in $C^{n-1}$: interpolate at $n$ fixed points after removing the bounded integral Taylor remainder to bound all initial Taylor coefficients, and use the common Lipschitz bound on order $n-1$, which passes to limits. If the assertion fails, by compactness there is an interior point attaining $M$: this is immediate if $M>E$, and if $M=E$ use the pointwise supremum at a point of equality. Adjust signs and reflect so
$$
g(d)=M\ge E>0,\qquad g'(d)=0,\qquad 0<d\le L/2 .
\tag{1}
$$
Write
$$
a=\max(0,d-1),\quad x=1+a-d=(1-d)_+,\quad
A=-g''(d),\quad Z=-g'''=-F^{(n)}/\sigma_n .
$$
Thus $0\le x\le1$, $|Z|\le1$ a.e., and $[a,a+2]\subset[0,L]$.

## 2. Interior bound from three averages

We first work with $n\ge16$. For $j=0,1,2$, let $Y_j$ be a random convex combination, with uniform simplex weights, of the $k+j+1$ points
$$
1+a-\cos(i\pi/(k+j)),\qquad 0\le i\le k+j.
$$
The Hermite–Genocchi divided difference formula and alternating signs of the denominators give
$$
|\mathbb E g^{(j)}(Y_j)|\le c_j,\qquad
(c_0,c_1,c_2)=\left(\frac1{8n(n-1)(n-2)},\frac1{4n(n-1)},\frac1{2n}\right).
\tag{2}
$$
Indeed the alternating samples of $T_{k+j}(1+a-t)$ maximize the absolute divided difference, giving $2^{k+j-1}(k+j)!/\sigma_n$ after normalization. Here $T_i(\cos\theta)=\cos(i\theta)$.

Let $U_j=Y_j-1-a$. These variables are symmetric, and with $m=k+j$ we have
$$
v_j=\mathbb E U_j^2=\frac1{2(m+1)},\qquad
\mathbb E U_j^4=\frac{3}{4(m+1)(m+2)}\le3v_j^2.
$$
To verify the moments, put $p_\ell=\sum_{i=0}^m \cos^\ell(i\pi/m)$. Then $p_1=p_3=0$, $p_2=(m+2)/2$, $p_4=(3m+8)/8$. By multinomial expansion and integration of monomials over the simplex, the moment of order $r$ is $r!m!/(m+r)!$ times the degree-$r$ coefficient of $\exp(\sum_{\ell\ge1}p_\ell z^\ell/\ell)$ for even $r$, as claimed.

Let $\lambda,\beta\ge0$ satisfy $\lambda x+\beta=(x^2+v_0)/2$. We claim
$$
\begin{aligned}
M\le {}& c_0+\lambda c_1+\beta c_2+
\int_0^x\left|\frac{v^2+v_0}2-\lambda v-\beta\right|\,dv\\
&+\frac{\sqrt3}{6}v_0^{3/2}+\frac{\lambda v_1}2+\beta\sqrt{v_2}.
\end{aligned}
\tag{3}
$$
For a point $y$ use signed integrals
$I_i(y)=\int_d^y (y-t)^i Z(t)\,dt/i!$, $i=0,1,2$. Then Taylor's formula gives
$$
g(y)=M-A(y-d)^2/2-I_2(y),\quad
g'(y)=-A(y-d)-I_1(y),\quad
g''(y)=-A-I_0(y).
$$
Taking expectations at $Y_0,Y_1,Y_2$, respectively, eliminates $A$:
$$
M=\mathbb E g(Y_0)-\lambda\mathbb E g'(Y_1)-\beta\mathbb E g''(Y_2)
 +\mathbb E I_2(Y_0)-\lambda\mathbb E I_1(Y_1)-\beta\mathbb E I_0(Y_2).
$$
Split each integral at the common center $1+a$. From $d$ to the center the averaged combined kernel, with $v=1+a-t$, gives the integral on the right of (3) after taking absolute values. The remaining integrals are bounded by $\mathbb E |U_0|^3/6+\lambda v_1/2+\beta\mathbb E |U_2|$. Cauchy–Schwarz proves (3).

For $x\le1/2$, choose $\lambda=x/2,\ \beta=v_0/2$. The integral is $x^3/12$. The resulting upper bound increases with $x$ and decreases with $n$, and at $x=1/2,n=16$ is less than $0.0206<1/48$. But $E\ge1/48$ by the trial $2(1-2^{1-2/n}t)_+^n-1$. This is impossible under (1).

For $x\ge1/2$, choose $\lambda=(x^2+v_0)/(2x)$ and $\beta=0$. The two roots in the integral are $v_0/x\le x$ and $x$, giving
$$
\int_0^x\left|\frac{v^2+v_0}2-\lambda v\right|\,dv
=\frac{x^3}{12}-\frac{xv_0}4+\frac{v_0^2}{2x}-\frac{v_0^3}{6x^3}.
$$
Using $v_1\le v_0$, $1/2\le x\le1$, (3) yields
$$
E\le M\le x^3/12+D_n,\qquad
D_n=c_0+\frac{\sqrt3}{6}v_0^{3/2}+\frac32v_0^2+(1/2+v_0)c_1.
\tag{4}
$$

## 3. A half-line lower test and the numerical ranges

For $n\ge16$ we have
$$
E\ge B_n:=\frac{(6n)^{3/n}}{48}\left(1-\frac9{4n}\right).
\tag{5}
$$
To see this, put $u=2^{1/n}$, $v=2^{1/(n-1)}$, and
$$
H=2(v-1)\left(\frac{u-1}{v-1}\right)^n,\qquad h=(2^{2-n}/H)^{1/n}.
$$
Consider $2^{n-1}[2(h-t)_+^n-(hu-t)_+^n]$ on the half-line. Its $n$th derivative has absolute value at most $\sigma_n$. It is zero at $0$ and beyond $hu$, and decreases to its minimum at $h(v-u)/(v-1)$ before increasing to zero. That minimum is $-2^{n-1}h^n H=-2$. Adding one makes it admissible. Thus
$$
E\ge h^3(2-u^3)/6 .
$$
Convexity of $2^t$ gives $(u-1)/(v-1)\le(n-1)/n$, so
$$
n H\le \frac{2n}{n-1}(\log 2)2^{1/(n-1)}e^{-1}<\frac23
$$
(use $2^{1/15}<21/20$, $\log2<7/10$). Likewise $2^{3/n}\le1+9/(4n)$ by convexity, checking the upper endpoint $1/n=1/16$. This proves (5).

Here is a rational table to be used also in the next section. For the indicated $n$ ranges choose $h_0,b,D,B$ by the following entries, with each column divided by its heading multiplier. All rows satisfy
$$
D_n\le D,\qquad B_n\ge B,\qquad h_0^3/12+D<B.
\tag{6}
$$

| $n$ | $10^3 h_0$ | $10^3 b$ | $10^5 D$ | $10^5 B$ |
|:--|--:|--:|--:|--:|
|16|765|468|446|4213|
|17|760|470|395|4088|
|18–19|750|472|352|3879|
|20–22|735|475|286|3639|
|23–28|710|478|219|3317|
|29–40|680|482|141|2965|
|41–64|650|487|75|2656|
|$\ge65$|625|492|33|2083|

These checks reduce to rational arithmetic: $D_n$ decreases, and $B_n$ decreases to $1/48$ by logarithmic differentiation, since $3(1-\log(6n))+(9/4)/(1-9/(4n))<0$. Thus check $D$ at the first $n$ by squaring the square-root comparison, and $B$ at the last finite $n$ by raising the positive comparison to power $n$. A replay is included below.

By (4)–(6), (1) forces $x>h_0$. Hence $d=1-x<b<1/2$ and $a=0$.

## 4. The endpoint perturbation and its sign

By Hahn–Banach on the image of $F\mapsto(F,F^{(n)}/\sigma_n)$ in $C[0,L]\oplus_\infty L^\infty[0,L]$, extend the endpoint functional $F^{(k)}(0)/\sigma_n$ with its norm $E$. Write the first component as integration against a signed measure $\nu$, with $m=\|\nu\|_{\rm TV}$. Polynomial testing gives
$$
\int y^i\,d\nu(y)=\frac{k!}{\sigma_n}\mathbf1_{\{i=k\}}\quad(0\le i<n).
$$
Define $K(t)=\sigma_n\int_{[t,L]}(y-t)^{n-1}\,d\nu(y)/(n-1)!$. Taylor integration gives
$$
g(0)=\int F\,d\nu+\int_0^L K(t)Z(t)\,dt,\qquad E=m+\int_0^L |K(t)|\,dt .
\tag{7}
$$
Indeed the formula identifies the second component on the entire $L^\infty$ since every element is an $n$th derivative divided by $\sigma_n$ on this linear space. The full polynomial moment gives $t^2/2$ before omitting $y<t$, and each Jordan mass is $m/2$, so
$$
\left|K(t)-t^2/2\right|\le \frac{\sigma_n m\,t^{n-1}}{2(n-1)!}
=\frac{t^2}2\epsilon(t),\qquad \epsilon(t)=4nm(2t)^{n-3}.
\tag{8}
$$
Integrating on $[0,1/2]$ yields $E\ge m+1/48-m/4$, hence
$$
m\le\frac43\left(\frac{x^3}{12}+D-\frac1{48}\right)
\tag{9}
$$
by (4).

To handle the extra derivative not fixed by stationarity, write $Y=Y_1$, $\eta=\mathbb E(d-Y)_+$, and set
$$
H_1(t)=
\begin{cases}
\mathbb E(t-Y)_+/x,&0\le t<d,\\
\mathbb E(Y-t)_+/x,&d\le t\le L .
\end{cases}
$$
Since $x=1-d$, Taylor's formulas in §2 give
$$
A=-\mathbb E g'(Y)/x-\int_0^L H_1(t) Z(t)\,dt,\qquad
M=g(0)+Ad^2/2-\int_0^d(t^2/2)Z(t)\,dt .
$$
In (7) the kernel is therefore replaced by $K-W$, where
$$
W(t)=(t^2/2)\mathbf1_{\{t<d\}}+(d^2/2)H_1(t).
$$
In particular
$$
M-E\le\frac{d^2}{2x}c_1+\int_0^L (|K-W|-|K|).
\tag{10}
$$

Here are explicit sign estimates for that last integrand:

* For $t<d$ it is at most $-t^2/2+d^2\epsilon(t)+(d^2/2)H_1(t)$ by (8).
* For $d\le t\le b$ it is at most $-(d^2/2)H_1(t)+d^2(\epsilon(t)+\eta/x)$. Indeed $H_1(t)\le1+\eta/x$. When $\epsilon(t)\le1$, $K(t)\ge (d^2/2)(1-\epsilon(t))$ and the integrand is $-W+2(W-K)_+$. For $\epsilon(t)>1$ the bound follows from the triangle inequality.
* For $t>b$ it is at most $(d^2/2)H_1(t)$.

We have
$$
x\int_0^L H_1=\frac{x^2+v_1}{2},\quad
2x\int_d^b H_1\ge x^2-(1-b)^2,\quad
\eta\le\frac{v_1}{4x}.
$$
The second estimate uses $\mathbb E (Y-t)_+\ge1-t$ and the last uses $(z-x)_+\le z^2/(4x)$. Thus $2(b-d)\eta\le v_1/4$, since $b-d\le bx$ and $b<1/2$. Inserting into (10) gives
$$
\frac{2x}{d^2}(M-E)\le
 c_1+\frac{3v_1}4+(1-b)^2-\frac{x^2}6-\frac x3+
 \frac{4xmn}{n-2}(2b)^{n-2}.
\tag{11}
$$

For the current table row let $N$ be its smallest $n$. By (9), and monotonicity in $n$ of $c_1,v_1,n(2b)^{n-2}/(n-2)$, the right side of (11) is at most $-P(x)$, where
$$
P(x)=\frac{x^2}6+\frac x3-\frac1{4N(N-1)}-\frac3{8(N-1)}-(1-b)^2
-\frac{16xN(2b)^{N-2}}{3(N-2)}
\left(\frac{x^3}{12}+D-\frac1{48}\right).
$$
This polynomial has form $-Cx^4+x^2/6+C'x-C''$ with $C,C'>0$; its derivative has exactly one positive zero, so its minimum on $[h_0,1]$ is at an endpoint. In every row $P(h_0),P(1)>1/250$, by direct substitution (replay below). This contradicts (1) and proves the theorem for $n\ge16$.

## 5. One finite-range lemma

For $5\le n\le15$, under (1) apply [Shadrin, Proposition 2.5, p. 5, and Corollary 7.2, p. 17](https://arxiv.org/pdf/1210.7708#page=5) to $F(1+a-\cdot)$ on $[-1,1]$ with highest-derivative cap $\sigma_n$. We have $2\le k=n-3\le n-3$, and the evaluation is at $x\in[0,1]$, a stationary point of the $k$th derivative. Up to the largest zero of $T_n^{(k+1)}$ use the central bound $3/(2k+1)$ in units of $T_n^{(k)}(1)$; beyond it use the stationary bound
$$
\frac{n-1}{(k+1)(n-1+k)}
\left(4+\frac{2(k+1)}{n-k-1}\right)^{k/n}
$$
in the same units (see also (6.4), p. 15). As $T_n^{(n-3)}(1)/\sigma_n=(2n-5)/(12(n-1))$, this says
$$
M\le Q_n:=\max\left\{\frac1{4(n-1)},
\frac{2n-5}{24(n-2)^2}(n+2)^{(n-3)/n}\right\}.
$$

**Lemma.** For $5\le n\le15$ there is a triple $0<r<s<t$ such that
$$
V(y)=2^{n-1}\left(2(r-y)_+^n-2(s-y)_+^n+(t-y)_+^n\right)
$$
has oscillation $<2$ on the nonnegative half-line and $(2r^3-2s^3+t^3)/6>Q_n$.

**Proof.** The eleven triples, multiplied by $10^6$ and in increasing order of $n$, are listed as `triples` below. For a certificate divide each of $[0,r]$, $[r,s]$, $[s,t]$ into $32$ equal parts. On a part $[u,w]$ the degree-$n$ Bernstein coefficients of $(z-y)_+^n$ for $z=r,s,t$ are zero if $z\le u$, and are $(z-u)^{n-j}(z-w)^j$ for $0\le j\le n$ if $z\ge w$, by the binomial theorem. No $z$ lies strictly inside a part. Thus on each part $V$ is a convex combination of the corresponding combined coefficients, and beyond $t$ it is zero. The rational checks below give a global range less than $2$ including zero; the remaining comparison follows by raising positive quantities to exponent $n$. This proves the lemma.

The $n$th derivative of $V$ has absolute value at most $\sigma_n$, so a constant shift gives an admissible function. Its endpoint $k$th derivative has normalized magnitude $(2r^3-2s^3+t^3)/6$. Thus $E>Q_n$, contradicting (1). This completes the proof.

## Exact arithmetic replay

Python 3, standard library only. The first loop verifies (6) and the endpoint signs after (11). In the second loop the integers $u,w$ represent the endpoints in units of $1/(32\cdot 10^6)$. The expression with exponent zero at a knot uses the polynomial convention $0^0=1$.

```python
from fractions import Fraction as Q

def c(j,n):
    return [Q(1,8*n*(n-1)*(n-2)),Q(1,4*n*(n-1)),Q(1,2*n)][j]

def v(j,n):
    return Q(1,2*(n-2+j))

rows = [
 (16,16,765,468,446,4213),(17,17,760,470,395,4088),
 (18,19,750,472,352,3879),(20,22,735,475,286,3639),
 (23,28,710,478,219,3317),(29,40,680,482,141,2965),
 (41,64,650,487,75,2656),(65,None,625,492,33,2083)]
for n,last,h,b,D,B in rows:
    h,b,D,B=Q(h,1000),Q(b,1000),Q(D,10**5),Q(B,10**5)
    V=v(0,n)
    diff=D-c(0,n)-3*V*V/2-(Q(1,2)+V)*c(1,n)
    assert diff>0 and diff**2 >= V**3/12
    if last is None:
        assert B<Q(1,48)
    else:
        assert (48*B/(1-Q(9,4*last)))**last <= (6*last)**3
    assert h**3/12+D<B and 1-h<b<Q(1,2)
    for x in (h,Q(1)):
        P=x*x/6+x/3-c(1,n)-3*v(1,n)/4-(1-b)**2
        P-=16*x*n*(2*b)**(n-2)/(3*(n-2))*(x**3/12+D-Q(1,48))
        assert P>Q(1,250)

triples = [
 (1201679,1600230,1743076),(1108590,1410755,1515416),
 (1036410,1275793,1356731),(979369,1175471,1240596),
 (933372,1098239,1152236),(895568,1037044,1082871),
 (863985,987409,1027029),(837217,946358,981133),
 (814245,911848,942750),(794310,882426,910175),
 (776847,857044,882181)]
s=32
for n,(a,b,c_) in enumerate(triples,5):
    lo=hi=0
    for p,q in ((0,a),(a,b),(b,c_)):
        for i in range(s):
            u=p*(s-i)+i*q
            w=u+q-p
            for j in range(n+1):
                val=sum(z*(s*y-u)**(n-j)*(s*y-w)**j
                        for z,y in [(2,a),(-2,b),(1,c_)] if s*y>=w)
                lo,hi=min(lo,val),max(hi,val)
    assert (hi-lo)*2**(n-1) < 2*(10**6*s)**n
    T=Q(2*a**3-2*b**3+c_**3,6*10**18)
    assert T>Q(1,4*(n-1))
    assert (T*24*(n-2)**2/(2*n-5))**n>(n+2)**(n-3)
print("8 range checks and 11 spline tests passed")
```
