# A uniform range of powers for the higher-derivative integral Markov problem

Research draft, 14 December 2026. This is a partial answer to Bojanov's whole-interval question, recorded by N. Naidenov in [Some Problems Posed by Borislav Bojanov, Problem 1, p. 407](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=7). The number $16$ below is a **sufficient** exponent, not asserted sharp.

## 1. Result and scope

Let $2\le k\le n$, $T_n(\cos\theta)=\cos(n\theta)$, and put
$$
Z=T_n^{(k-1)},\qquad m=n-k+1,\qquad \eta_i=\cos(i\pi/n)\quad (0\le i\le n).
$$

**Theorem.** Let $P$ be a real polynomial of degree at most $n$ with $|P(\eta_i)|\le1$ for all $i$. Let $I=[u,1]$ or $[-1,-u]$, $0\le u<1$. For every finite nondecreasing convex function $\Phi$ on $[0,\infty)$,
$$
\int_I \Phi(|P^{(k)}|^{16})\,dx
\ \le\
\int_I \Phi(|T_n^{(k)}|^{16})\,dx.
\tag{1}
$$
If $\Phi$ is strictly increasing, equality holds only for $P=\pm T_n$. In particular this proves the requested whole-interval comparison, by addition, for every real power $p\ge16$, even with the uniform bound replaced by a check at $n+1$ points.

In fact (1) holds with $P^{(k)}$ replaced by any real polynomial $g$ of degree at most $m-1$ with
$$
|g(a_j)|\le |Z'(a_j)|,\qquad 1\le j\le m,
\tag{2}
$$
where $1>a_1>\cdots>a_m>-1$ are the zeros of $Z$. Here the corresponding extremizers for strictly increasing $\Phi$ are $g=\pm Z'$.

The cases of the first derivative and of oscillating polynomials have a different status: see L. Milev and N. Naidenov, [Markov Type Inequalities for Oscillating Exponential Polynomials, pp. 201–202, Theorems A–C](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/23-Milev-2.pdf#page=2), for the unrestricted first derivative result of Bojanov and higher derivatives in the Bojanov–Rahman oscillating class (there, $n$ simple zeros in $(-1,1)$). We impose no zero condition on $P$. We do not assert (1) for arbitrary convex functions of $|P^{(k)}|$ or on arbitrary interior cells.

## 2. Classical pointwise reduction

The reduction to (2) is classical; see G. Nikolov, [Polynomial Inequalities of Markov and Duffin–Schaeffer Type, Theorem 5.1 and (5.6), pp. 234–235](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2005/files_CTF-2005/Nikolov.pdf#page=34). We include a direct proof. Write
$$
W=(x^2-1)T_n',\qquad S_i(x)=\frac{\kappa_i W(x)}{n^2(x-\eta_i)},\qquad
\kappa_i=\begin{cases}1/2&i=0,n,\\1&0<i<n.\end{cases}
$$
The Chebyshev equation gives $W'=xT_n'+n^2T_n$, so $S_i(\eta_l)=(-1)^i\delta_{il}$. Hence $T_n=\sum_i S_i$ and $P=\sum_i (-1)^iP(\eta_i)S_i$. At each root $b$ of $T_n$,
$$
\frac{S_i'(b)}{T_n'(b)}
=\frac{\kappa_i(1-b\eta_i)}{n^2(b-\eta_i)^2}>0 .
$$
If $A/B=\sum_l \gamma_l/(x-b_l)$ with $b_l$ all the distinct real zeros of $B$, $\gamma_l>0$, then at each zero $v$ of $B'$,
$$
\frac{A'(v)}{B''(v)}=
\frac{\sum_l \gamma_l/(v-b_l)^2}{\sum_l 1/(v-b_l)^2}>0,
$$
by differentiating $A/B$ and $B'/B$. By Rolle, $B'$ has only simple real zeros, so $A'/B'$ again has positive residues and no polynomial part. Starting with $A=S_i'$ and $B=T_n$ and iterating $k-1$ times, we get $S_i^{(k)}(a_j)/Z'(a_j)>0$. These quantities sum over $i$ to one. Thus $P^{(k)}(a_j)/Z'(a_j)$ is a strict convex average of the signed data $(-1)^iP(\eta_i)$, proving (2), strictly at all nodes unless $P=\pm T_n$.

For (2), the case $m=1$ just compares two constants, so suppose $m\ge2$. It is enough to prove the comparison on $[u,1]$, by reflection and the parity of $Z$.

## 3. Endpoint coordinates and the two estimates

Write $\lambda=k-1\ge1$. The normalized $z=Z/Z(1)$ is the normalized Gegenbauer polynomial of degree $m$ and parameter $\lambda$. Use
$$
B=z'(1)=\frac{m(m+2\lambda)}{2\lambda+1},\qquad
t=B(1-x),\qquad r_j=B(1-a_j).
$$
These identities follow by differentiating the Chebyshev equation:
$$
(1-x^2)z''-(2\lambda+1)xz'+m(m+2\lambda)z=0.
\tag{3}
$$
In particular, $B\ge m$. We use primes on $z$ for derivatives in $x$. In $t$ coordinates put
$$
v(t)=z(1-t/B)=\prod_j(1-t/r_j),\quad
w_j=1/r_j,\quad l_j(t)=\prod_{i\ne j}(1-t/r_i).
$$
We have $\sum_j w_j=1$, hence $r_1\ge1$. Ordinary interpolation at the roots gives
$$
q(t)=\frac{Z'(x)}{Z'(1)}=\sum_j w_j l_j(t),\quad
f(t)=\frac{g(x)}{Z'(1)}=\sum_j c_j w_j l_j(t),\quad
c_j=\frac{g(a_j)}{Z'(a_j)}\in[-1,1].
$$
Put $h(t)=\sum_j w_j|l_j(t)|$. Thus $|f|,|q|\le h$.

The key bounds, proved below, are
$$
h(t)\le H(t):=\min\left\{\rho,\sqrt{\frac{15}{8t}}\right\},\qquad
|v(t)|\le t^{-1/2},
\qquad r_1\le t\le B,\qquad
\rho=\frac{\sqrt5}{4}.
\tag{4}
$$

### 3.1. First interval after the largest zero

For $r_1\le t\le\min(r_2,B)$ write $R(t)=\prod_{j>1}(1-t/r_j)$. Then
$$
h(t)=\frac{R(t)-(t-r_1)R'(t)}{r_1},\qquad
h'(t)=-\frac{t-r_1}{r_1}R''(t)\le0.
$$
Indeed, the factors of $R$ are nonnegative there and the second derivative consists of nonnegative terms. Thus $h(t)\le R(r_1)/r_1$.

If $m=2$, the roots are $\pm a$ with $a^2=1/(2\lambda+2)$ by (3), and $h(t)=a\le1/2$ on this interval. For $m\ge3$, using (3) and its derivative at $1$ gives
$$
\sum_j w_j^2
=1-\frac{z''(1)}{B^2}
=\frac{2+(2\lambda+1)/B}{2\lambda+3}
\le \frac{11}{21}.
$$
For $\lambda=1$ use $B\ge5$; for the integer $\lambda\ge2$ use $B\ge3$. It follows that $r_1\ge\sqrt{21/11}>1.38$. Since $\sum_{j>1} r_1/r_j=r_1-1$,
$$
h(t)\le e^{1-r_1}/r_1<1/2
$$
(the last inequality follows from $1.38(1+0.38+0.38^2/2)>2$).

### 3.2. Trigonometric estimate

For $x=\cos\theta\in[0,1)$ put $\psi(\theta)=\sin\theta\,z(\cos\theta)$. There is a positive integer-valued random variable $s$ with finite support such that
$$
\psi(\theta)=\mathbb E\frac{\sin(s\theta)}s,\qquad
\mathbb E s^2=3B+1,\qquad
\mathbb E s^{-2}\le\frac1B,\qquad
\mathbb E s^2\,\mathbb E s^{-2}\le3.
\tag{5}
$$
Here are details. With $C_j^\mu$ defined by
$$
\sum_{j\ge0} C_j^\mu(x)y^j=(1-2xy+y^2)^{-\mu},
$$
we have $C_j^1(\cos\theta)=\sin((j+1)\theta)/\sin\theta$. Thus $T_n'=n C_{n-1}^1$ and $(C_j^\mu)'=2\mu C_{j-1}^{\mu+1}$, proving $z=C_m^\lambda/C_m^\lambda(1)$. For integer $\lambda\ge1$ the coefficients $b_d$ of $e^{i(m-2d)\theta}$ in $C_m^\lambda(\cos\theta)$ are
$$
b_d=\binom{d+\lambda-1}{d}\binom{m-d+\lambda-1}{m-d}.
$$
They are symmetric and nondecreasing up to the middle (take consecutive ratios). Since $C_j^1(\cos\theta)=\sum_{d=0}^j e^{i(j-2d)\theta}$, grouping these coefficients by successive differences gives a nonnegative combination of $C_{m-2d}^1$. Normalizing at one gives the first assertion of (5). Taylor expansion at $\theta=0$ gives the second.

When $\lambda=1$, $s=m+1$ and the two remaining bounds are immediate. For $\lambda\ge2$ use $y_0=C_{m+1}^{\lambda-1}/C_{m+1}^{\lambda-1}(1)$ and
$$
\mathbb E\frac{1-\cos(s\theta)}{s^2}
=\int_{\cos\theta}^1 z(x)\,dx
=\frac{1-y_0(\cos\theta)}{y_0'(1)},\qquad
y_0'(1)=1+\frac{(2\lambda+1)B}{2\lambda-1}.
$$
The last value follows from the differentiation formula and $C_j^\mu(1)=\binom{j+2\mu-1}{j}$. Average over $0\le\theta\le\pi$: the average of $y_0(\cos\theta)$ is nonnegative by the same Fourier expansion. This gives $\mathbb E s^{-2}\le1/y_0'(1)$, proving (5). In particular,
$$
|v(t)|\le\frac1{\sqrt B\sin\theta}=\frac{1}{\sqrt{t(1+x)}}.
$$

For $m\ge3$ and $2\le t\le B$ we claim
$$
t(1+x)^2 h(t)^2\le15/8.
\tag{6}
$$
By Cauchy–Schwarz, $h^2\le\sum_j w_j l_j^2$. From the logarithmic derivative of $z$ one gets
$$
t\sum_j w_j l_j^2
=(1-x)zz'+(1-x)^2\big((z')^2-zz''\big).
$$
Indeed, $l_j=(1-a_j)z/(x-a_j)$ and $1-a_j=1-x+x-a_j$; the identity extends through the roots. Multiplying by $(1+x)^2$ and differentiating $\psi$ gives
$$
t(1+x)^2\sum_j w_j l_j^2
=\dot\psi^2-\psi\ddot\psi-z\dot\psi-(1-x)z^2,
$$
where dots denote $\theta$ derivatives. Put $U=\mathbb E\cos^2(s\theta)$. Then $|\dot\psi|\le\sqrt U$, $|\psi|\le\sqrt{\mathbb E s^{-2}}\sqrt{1-U}$, and $|\ddot\psi|\le\sqrt{\mathbb E s^2}\sqrt{1-U}$. Also $|z|\le\sqrt{1-U}/\sqrt{t(1+x)}$. The right side is therefore at most
$$
U+\sqrt3(1-U)+\frac{\sqrt{U(1-U)}}{\sqrt{t(1+x)}}.
$$
For $m\ge3$, $B\ge3$ gives $t(1+x)=t(2-t/B)\ge 8/3$ when $2\le t\le B$. The last display is bounded by the largest eigenvalue of the symmetric matrix with diagonal $1,\sqrt3$ and off-diagonal $\sqrt{3/8}/2$, which is less than $15/8$ since $(15/8-1)(15/8-\sqrt3)>3/32$. For $m=2$, $B\le8/3$ and the bound $h\le1/2$ from Section 3.1 on $[r_1,B]$ suffices for (4); we do not need (6) in this case.

### 3.3. Remaining interval and small degrees

For $m\ge3$, the first-interval estimate and (6) already imply the decay bound in (4): if $t<2$ then $t\le r_2$ since $w_1+w_2\le1$. It remains to show $h\le\rho$ on $[r_2,B]$. For $m=3$ this is just the endpoint $r_2=B$.

If $m\ge4$, then $r_j\le2B$ for every $j$, and
$$
2/r_2\le 1-\sum_{j\ge3}1/r_j\le1-1/B.
$$
When $B\ge6$ we deduce
$$
t(1+x)^2=t(2-t/B)^2\ge6,\qquad 2B/(B-1)\le t\le B.
$$
In fact the minimum is at an endpoint, whose values are $B$ and $8B(B-2)^2/(B-1)^3$; both are at least $6$ for $B\ge6$. This and (6) give $h^2\le 5/16$.

When $m\ge4$ but $B<6$, only $m=4,5$ are possible. In these two degrees denote the positive roots by $a>b>0$. For $m=4$,
$$
a^2+b^2=\frac3{\lambda+3}\le\frac34,\qquad
a^2 b^2=\frac{3}{4(\lambda+2)(\lambda+3)}\le\frac1{16}.
$$
For $m=5$,
$$
a^2+b^2=\frac5{\lambda+4}\le1,\qquad
a^2 b^2=\frac{15}{4(\lambda+3)(\lambda+4)}\le\frac3{16}.
$$
These follow by taking coefficients in the generating function. For $0\le x\le b$ the product formula for the $l_j$ gives, respectively,
$$
h=\frac{(a+b)(ab-x^2)}{2-a^2-b^2}
\quad\text{or}\quad
h=\frac{(a^2-x^2)(b^2-x^2)+2x(a+b)(ab-x^2)}
{(1-a^2)(1-b^2)+2(2-a^2-b^2)} .
$$
Both are at most $1/2$. For the first use $a+b\le\sqrt{3/2}$ and $ab\le1/4$. For the second, $(a^2-x^2)(b^2-x^2)\le3/16$, $a+b\le\sqrt2$, and
$x(ab-x^2)\le 2(ab)^{3/2}/(3\sqrt3)$ with $ab\le\sqrt3/4$. This finishes (4).

## 4. Gain at the endpoint versus loss inside

Replace $g$ by $-g$ if necessary so that $f(0)\ge0$. Set $D=1-f(0)=\sum_j (1-c_j)w_j$. If $D=0$ then $g=Z'$, so assume $D>0$. For $0\le t\le r_1$ all $l_j$ are nonnegative and $|f|\le q$. Moreover for $0\le t\le1$ we have $l_j(t)\ge1-t$ by the product formula. Consequently
$$
q-|f|=\min(q-f,q+f)\ge(1-t)\min(D,2-D)=D(1-t).
\tag{7}
$$

For $b\ge0$ put $F_b(y)=(y^{16}-b)_+$ on $[0,\infty)$. We compare the integrals of $F_b(|f|)$ and $F_b(|q|)$ over $[0,T]$, $T=B(1-u)>0$. If $b\ge\rho^{16}$ the result is pointwise by (4) and the endpoint comparison. If $T\le r_1$, it is again pointwise and is strict after integration for $b<\rho^{16}$ by (7) near zero.

Suppose $b<\rho^{16}$ and $T>r_1$. For $t<1$, convexity gives
$$
F_b(q)-F_b(|f|)\ge(q-|f|)\frac{F_b(q)}q\ge D F_b(1-t)
$$
since $q\ge1-t$ and $F_b(y)/y$ is nondecreasing. Thus the integrated gain on $[0,r_1]$ is at least
$$
D\left(\frac1{17}-\rho^{16}\right)>D/20.
\tag{8}
$$

For $r_1\le t\le T$ we have $l_j=v+t w_j l_j$, so $|l_j|\le |v|+t h$. It follows that
$$
|q-f|\le D(t^{-1/2}+tH(t)).
$$
On $[0,H(t)]$, $F_b$ is Lipschitz with constant at most $16H(t)^{15}$. Thus the integrated loss is at most
$$
16D\int_0^\infty H(t)^{15}(t^{-1/2}+t H(t))\,dt
=16D\rho^{15}\left(\frac{15}{7}\sqrt6+24\rho\right)<D/20.
\tag{9}
$$
For the integral split at $6$, where $\rho=\sqrt{15/(8\cdot6)}$; the last strict inequality follows, for example, from $\sqrt6<2.45$ and $\rho<0.56$. Equations (8)–(9) give strict comparison for every $b<\rho^{16}$.

To finish, increasing convex functions of $y^{16}$ on $0\le y\le1$ are a constant plus a nonnegative combination (possibly an integral) of the $F_b$. More explicitly, for finite nondecreasing convex $\Psi$ on $[0,\infty)$ use
$$
\Psi(s)=\Psi(0)+\Psi'_+(0)s+\int_{(0,1)}(s-b)_+\,d\Psi'_+(b),\qquad 0\le s\le1.
$$
If $\Psi$ is strictly increasing, either the linear term is positive or its derivative measure has positive mass below $\rho^{16}$. We indeed have $|q|,|f|\le1$ since $l_j\in[0,1]$ on $[0,r_1]$ and (4) applies elsewhere. Take $\Psi(s)=\Phi(Z'(1)^{16}s)$ and return to $x$ coordinates. This proves (1), including strictness. The power case is $\Phi(s)=s^{p/16}$.
