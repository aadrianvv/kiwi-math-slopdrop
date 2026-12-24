# Strict concavity of the Alzer–Berg Bernstein boundary

**Proposed computer-assisted theorem.** For $-1<b\le0$ let $A(b)$ be the largest $a>0$ such that
$(1+a/x)^{x+b}$ is a Bernstein function on $x>0$. Then
$$
 A''(b)<0,\qquad A'(0)=1
$$
with derivatives from the left at zero. In particular the admissible region is convex, and $A(b)<A(0)+b$ for $-1<b<0$. The coefficient one is sharp even locally at zero. The slope bound and sharp line also have an independent short proof below.

This is a strengthening of the boundary estimates in [Krasniqi, §9, question 4](https://arxiv.org/abs/2609.28707v1). The strict concavity assertion is our own target. [The Omega Institute](https://github.com/the-omega-institute/trureturing/blob/b297c2a7ac79ad16248db7e30bbcd133d78979fe/docs/develop/theory/KrasniqiBoundaryContact.md) already proved uniqueness and quadratic contact. [Zixuan He](https://doi.org/10.5281/zenodo.25058708) gives slope bounds, endpoint laws, a certified mesh and an alternative curvature test. We use He's curvature argument and expand at the same singular endpoint. Neither the uniqueness conjecture nor the requests for effective bounds and asymptotics are open claims here. This draft has no external review or formal verification.

## 1. Density and slope

Write $c=-b$, $0\le c<1$. Use Krasniqi's Proposition 3, Lemmas 13–14, Theorem 17 and Corollary 18. For $a>0$, $a+c<3$, let $m(t)=e^{-t}D(t)$ have Laplace transform
$$
 \widehat m(y)=1-e^{-a u(y)-cL(y)},\quad
 L(y)=\log(1+1/y),\quad u(y)=1-yL(y).
$$
The boundary is characterized by $D\ge0$ on $[0,\infty)$ and a positive zero $T$. At such a contact $D_a,D_c<0$. To see analyticity and record the precise series used here, put
$$
 U(z)=\sum_{n\ge1}\frac{z^n}{n(n+1)},\quad V(z)=\sum_{n\ge1}\frac{z^n}{n},\qquad
 P(z)=e^{-aU(z)-cV(z)}.
$$
Setting $z=1/(1+y)$ gives $u=U(z)$ and $L=V(z)$. Laplace inversion term by term for large $y$ gives
$$
 D(t)=-\sum_{i\ge0}[z^{i+1}]P(z)\frac{t^i}{i!}.
 \tag{1}
$$
Cauchy bounds on a fixed circle of radius less than one justify inversion and all local differentiations.

A useful identity follows from $(y+1)(-u')=L-u$ and $(y+1)(-L')=1/y$. Multiplying $-\widehat m'$ by $y+1$ and inverting gives
$$
 (tm)' + tm=a(m_c-m_a)+c\left(1-\int_0^t m(s)\,ds\right).
$$
At a quadratic contact, differentiating the contact equations along the analytic boundary gives
$$
 A'(-c)=\frac{m_c(T)}{m_a(T)}
 =1+\frac{c\left(1-\int_0^T m(s)\,ds\right)}{-a m_a(T)}.
$$
The mass of $m$ is at most one by the transform at $0+$, and its tail is strictly positive by nonnegativity and analyticity. Thus $A'(0)=1$ and $A'(-c)>1$ for $c>0$. This proof of the sharp line only needs the previously known quadratic-contact result.

Differentiating the slope identity once at zero also gives the strictly negative exact second derivative
$$
 A''(0)=\frac{e^{-A(0)}+\int_T^\infty m(s)\,ds}{A(0)\,m_a(T)}\quad\text{at }(a,c)=(A(0),0),
$$
since the numerator is $1-\int_0^T m$, i.e. $e^{-A(0)}+\int_T^\infty m$. Only the value of this numerator is needed because the slope correction has the factor $c$.

## 2. A local certificate

We give details allowing independent verification of the full concavity claim. At any trial with $D(T)=D_t(T)=0$ and $D_{tt}(T)>0$ we verify either $a+c\le2$, or
$$
 D''(0)<0\quad\text{or}\quad D'''(0)-\frac{a+c-2}{a}D''(0)>0.
 \tag{2}
$$
These suffice for $D\ge0$ everywhere, by the following argument from He's Lemma 1. From Krasniqi's (3.11), $D''$ is an integral of $e^{rt}$ times an integrable density on $0<r<1$ of sign $\sin(\pi(a+c-ar))$. For $a+c\le1$ it is positive. For $1<a+c\le2$, multiplication by $e^{-r_1t}$ with $r_j=(a+c-j)/a$ makes $D''$ strictly increasing in the scaled form, by differentiation. For $2<a+c<3$, $M=D'''-r_2D''$ has $e^{-r_1t}M$ strictly increasing by the two sign changes. Thus $e^{-r_2t}D''$ can only decrease then increase, and (2) ensures that once positive at a positive time it remains positive. In every case $D$ is convex from some point through $T$ and beyond, and concave on any preceding interval. Since $D(0)=a/2+c>0$, this proves the assertion and uniqueness of the zero.

Use any fixed affine coordinates $a=a_0+d(x-ry)$, $c=c_0+dy$, $d>0$. At contact write $Z=D_y/D_x$. The implicit function theorem applies if $D_x<0$, $D_{tt}>0$. The contact branch has $x'=-Z$ and
$$
 D_x x''=\frac{(D_{yt}-Z D_{xt})^2}{D_{tt}}-D_{yy}+2Z D_{xy}-Z^2D_{xx}.
 \tag{3}
$$
Hence a strictly positive right side proves $A''<0$, since $x''=d A''$. Strict trial tests in a neighborhood ensure this branch is the true boundary. In the case $a+c=2$ the computation also checks (2) if a nearby pair might exceed two.

## 3. Compact range by interval arithmetic

Run [verify.py](verify.py) with Python and `python-flint==0.9.0` using ordinary assertions enabled. It tests 2,500 continuous boxes, covering $0\le -\log(1-c)\le40$. In box $i=0,\ldots,2499$ put $s=(2i+1)/125$, $d=e^{-s}$, $c_0=1-d$. With $Y_0=81/10000$, $X_0=Y_0/4$, $h=4Y_0$ use
$$
 |x|\le X_0,\quad |y|\le Y_0,\quad |t-t_0|\le h.
$$
Indeed $e^{1/125}-1<Y_0$. The first box extends slightly below zero in $c$. The analytic estimates here only require the intersection with $0\le c<1$, which contains each center and every line segment from that center to a required point. The script chooses $a_0,t_0,r$ by approximate Newton steps and midpoints. No convergence assumption enters the inequalities.

The computation verifies $a>0$, $a+c<3$, $t_0>h$, the curvature test above, $D_x<0$, $D_{tt}>0$ and positivity in (3) throughout each box. The two remaining tests are
$$
 h\inf D_{tt}>|D_t^0|+X_0\sup|D_{xt}|+Y_0\sup|D_{yt}|,
$$
$$
 X_0\inf(-D_x)>|D^0|+Y_0|D_y^0|+h|D_t^0|
 +\tfrac12\left(Y_0^2\sup|D_{yy}|+2Y_0h\sup|D_{yt}|+h^2\sup|D_{tt}|\right)
$$
where superscript zero denotes the center. The first gives opposite signs of $D_t$ on the two time faces, hence a unique continuous stationary time for each $(x,y)$. Taylor expansion at $x=0$ followed by integration in $x$ gives opposite signs of $D$ on the two $x$ faces by the second test. Thus for each $y$ there is a simultaneous zero in the interior in $x,t$.

For implementation details, $X=-dU$, $Y=-d(V-rU)$ multiply a series for the respective coordinate derivatives. If $p$ is the center series for any derivative, the coefficientwise error over the box is bounded by
$$
 (X_0|pX|+Y_0|pY|)\exp(X_0|X|+Y_0|Y|),
$$
where bars take absolute values coefficient by coefficient. This follows by extracting the first factor of the exponential increment. The script uses this bound and ball Horner evaluation for the Hessian, then the mean value theorem for the gradient. It computes $D''(0),D'''(0)$ from $-P_3,-P_4$ respectively.

For (1) with up to two coordinate multipliers and up to two time derivatives, the absolute value of the coefficient before $t^i/i!$ is at most $2000(i+4)^5$ for $i\ge120$. Indeed $P$ is majorized by $(1-z)^{-3}$ for the required parameters and each multiplier by $41/(1-z)$ since $|r|<40$. The code retains $i<N$, checks $3(t_0+h)<N$ and
$$
 10^5(N+4)^5 (t_0+h)^N/N!<10^{-19}.
$$
The majorant tail has successive ratios below $1/2$, so the added ball of radius $10^{-19}$ suffices. Newton guesses use the same routine but only the final tested enclosures matter.

## 4. The singular range by elementary estimates

Let $0<\delta=1-c\le e^{-40}$. We work throughout the window
$$
 t\ge48,\qquad 1/20\le R=\delta e^t/t^3\le20,\qquad 0\le a\le t\delta.
$$
Both time endpoints exist since $e^8/48^3<1/20$. Use (1) even at the auxiliary base $(a,c)=(0,1)$, where $P=1-z$ and $D=1$. Denote $D_a,D_c$ there by $K,J$. Direct coefficient extraction gives $K(0)=1/2$, $J(0)=1$, and
$$
 -K'=H=\int_0^1(1-v)^2 e^{tv}\,dv
 =2\frac{e^t-1-t-t^2/2}{t^3},\qquad
 -J'=WH=\int_0^1(1-v)e^{tv}\,dv=\frac{e^t-1-t}{t^2}.
$$

### Uniform errors

For $k=0,1,2$ each second parameter partial of $\partial_t^k D$ on the segment from the base to the trial has magnitude at most $M=30e^t\log^2t$. Indeed on $|z|=\rho=1-1/t$ we have $|U|\le1$, $|V|\le\log t$, and
$|P|\le 2\exp(a+\delta\log t)<3$ by factoring out $1-z$. Cauchy's estimate in (1) gives $3\rho^{-3}\exp(t/\rho)\log^2 t\le M$.
Throughout the window
$$
 M(t+1)^2\delta^2<10^{-4}=:\epsilon.
$$
For $t\le60$ use $30R\delta t^3(t+1)^2\log^2 t\le600e^{-40}60^3\cdot61^2\cdot17$. Beyond 60 substitute $\delta\le20t^3e^{-t}$ in the same expression, which then decreases and is already smaller than the preceding bound at 60. Thus
$$
 D=1+aK-\delta J+E,\qquad
 |\partial_t^k E|<\epsilon,\qquad
 (t+1)\delta\max(|\partial_t^k E_a|,|\partial_t^k E_c|)<\epsilon.
 \tag{4}
$$
In these partials $-\delta J=(c-1)J$.

### Real-variable estimates

For $t\ge48$ we will use
$$
 1.99 e^t/t^3<H<2e^t/t^3,\quad
 0.5H<-K<1.5H,\quad
 0.1e^t/t^3<J-WK<6e^t/t^3.
 \tag{5}
$$
Here are details. For $t\ge24$,
$1-3/t\le H'/H\le1$ by the explicit formula and integral. Also $t/2\le W\le0.51t$, $0.49<W'<0.51$ there, by differentiating
$W=t/2+t^3/[4(e^t-1-t-t^2/2)]$ (the correction and its derivative have magnitude below $10^{-5}$). In fact $W'>0$ for $t\ge0$, by positive covariance of $v$ and $1/(1-v)$ under the tilt proportional to $(1-v)^2e^{tv}$.
For $t\ge 32$, integrating $H$ over the last unit gives $-K\ge(1-e^{-1})H-1/2>0.5H$. The upper bound follows from
$\int_0^{24}H\le24H(24)$ and $\int_{24}^t H\le(8/7)H(t)$, using $H(24)/H(t)\le e^{-7(t-24)/8}$.
Set $F=J-WK$. Then $F'=-W'K$. For $t\le32$, $|F(t)|\le1/4+W(32)(1/2+32H(32))<600H(32)$. For $t\ge48$, this initial contribution is less than $0.001H(t)$. Integrating $F'$ from 32, using the last unit for the lower bound and $\int_{32}^t H\le(8/7)H(t)$ for the upper, gives (5).

### Simultaneous zero and curvature

Fix a time in the window. By (4)
$$
 D_t=H(\delta W-a)+E_t,\qquad D_{ta}=-H+E_{ta}<0.
$$
As $\delta H>0.099$, the signs at $a=0,t\delta$ are opposite. There is a unique continuous choice $a(t)$ solving $D_t=0$, with $H|a-\delta W|<\epsilon$. At this choice
$$
 |D-(1-\delta F)|<3\epsilon.
$$
By (5) there is a simultaneous zero between the time endpoints. At that zero
$$
 |D_{tt}-\delta H W'|<2\epsilon,
 \qquad 0<D_{tt}<21,
$$
using $0<H'\le H$. Also $D_a<0$ by (4)–(5). Since $a+c<2$, Section 2 identifies the true boundary.

Finally set $p=D_c/D_a$. We have
$$
 |p-W|\le\frac{\delta F+\epsilon}{\delta |K|-\epsilon}<7
$$
by (4)–(5), so $|p|<t$. Hence $\delta|J-pK|<\epsilon$ by the derivative bounds in (4). Since $D=0$, $|1+(a-\delta p)K|<2\epsilon$. It follows that
$$
 \delta |D_{ct}-pD_{at}|\ge H\delta |p-W|-\epsilon
 \ge \frac{H}{|K|}(1-2\epsilon)-2\epsilon>0.6.
$$
In the direction $v=\delta(-p,1)$ the second parameter derivative has magnitude at most $M\delta^2(1+t)^2<\epsilon$. The right side of (3) in coordinates with $d=\delta,r=0$ therefore exceeds $0.6^2/21-\epsilon>0$. This completes the singular range and the proof.

## Reproduction and scope

The interval run used Python with python-flint 0.9.0, precision 220 bits. It printed blocks 0 through 24 and `PASS`. The finite computation is part of the proof of strict concavity. The endpoint slope identity does not require that computation. Searches of the project ranking and research index, the comparison catalogue, arXiv listings, OpenAlex, Zenodo and GitHub led to the earlier proofs credited above. These searches do not establish priority.
