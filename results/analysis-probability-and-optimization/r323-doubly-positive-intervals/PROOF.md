# Sharp centered and translated integral comparisons for doubly positive functions

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

For $\ell>0$ define

$$
G(\ell)=\sup_{f\gg0}
\frac{\displaystyle\int_{-\ell}^{\ell} f(x)\,dx}
     {\displaystyle\int_{-1}^{1} f(x)\,dx},
\qquad
C(\ell)=\sup_{a\in\mathbb R,\,f\gg0}
\frac{\displaystyle\int_{a-\ell}^{a+\ell} f(x)\,dx}
     {\displaystyle\int_{-1}^{1} f(x)\,dx}.
$$

Here $f\gg0$ means that $f:\mathbb R\to\mathbb R$ is nonnegative and positive definite, and we require a positive denominator. We may take continuous functions; the same answer holds for measurable functions. These are the two extremal quantities of Efimov, Gaál and Révész [1, p. 118]. The centered version was also studied by Gorbachev and Tikhonov [2] in a more general setting. The exact centered constants are explicitly left open in [Gorbachev and Ivanov (2018)](https://www.mathnet.ru/eng/cheb641). At positive integers $k$, [1, Theorem 2.1] gives the exact right limits $G(k+0)=C(k+0)=2k+1$, but its lower bounds for the values themselves are $2k-1$ and $2k$, respectively.

**Theorem.** For $s>0$ put $M(s)=C(s/2)$. The location $[1,1+s]$ realizes the worst case in the sense that

$$
M(s)=\sup_{f\gg0}
\frac{\displaystyle\int_1^{1+s} f(x)\,dx}
     {\displaystyle\int_{-1}^{1} f(x)\,dx}.
$$

If $2+s=p/q$ in lowest terms, then
$$
\boxed{M(s)=\vartheta(C_p^{\,q-1})-1.} \tag{1}
$$

Here $\vartheta$ is the Lovász theta number, and the graph on $\mathbb Z/p\mathbb Z$ has edges exactly at cyclic distances $1,\ldots,q-1$. At an irrational $s$, take the supremum of (1) over rational arguments in $(0,s)$. The centered constant is
$$
G(\ell)=
\begin{cases}
1,&0<\ell\le1,\\
1+2 M(\ell-1),&\ell>1.
\end{cases}
$$

In particular
$$
C(k/2)=k+1\quad(k=1,2,\ldots),\qquad
G(k)=2k+1\quad(k=2,3,\ldots),\qquad
G(3/2)=2\sqrt5-1.
$$

Thus $C(1)=3$, whereas $G(1)=1$. This distinction is relevant to the line preceding Theorem 2.1 of [1]; the acknowledgements in that same paper already explain that the guess $C(1)=1$ is false.

We give a finite product formula below, so evaluating rational arguments does not require semidefinite optimization. The proof uses the circular theta calculation of Bachoc, Pêcher and Thiéry [3]. Two steps pass between the finite problem and the sharp real-line inequality. First we lift a cyclic positive-definite sequence to a pair of finite kernels, one majorizing every translate of the other in the Fourier sense. For the reverse inequality we must move certain atoms of a periodic extremizer off the interval endpoints without damaging positivity at any frequency. We do so using a one-sided probability distribution with a fractional power as generating function.

## 1. Finite data

Suppose $p>2q$ and $\gcd(p,q)=1$. Choose $t$ with $qt\equiv-1\pmod p$. Form

$$
A(x)=\prod_{j=1}^{q-1}
\frac{\cos x-\cos(2\pi jt/p)}{1-\cos(2\pi jt/p)}
=a_0+2\sum_{j=1}^{q-1}a_j\cos(jx),\qquad D=p a_0.
\tag{2}
$$

For $q=1$ the product is 1. Extend $a_j$ to an even sequence on the cyclic group of order $p$, with $a_j=0$ on $q\le j\le p-q$. We need the following properties:

$$
\sum_{j=0}^{p-1}a_j=1,\quad a_0\ge a_1\ge\cdots\ge a_{q-1}>0,
\quad A(2\pi j/p)\ge0 \quad (j\in\mathbb Z).
\tag{3}
$$

They follow from [3, equations (14) and (18)]. We include the calculation for clarity. When $q>1$, take $1\le v<q$ with $pv=1+qt$. Then the residues $jt\bmod p$ for $1\le j<q$ are $\lfloor rp/q\rfloor$ with $r=1,\ldots,q-1$ in some order, since $r\equiv jv\bmod q$. Pairing $r$ with $q-r$ places the corresponding cosine roots at consecutive grid values, with an unpaired root at the least grid cosine if $q$ is even. This proves nonnegativity on the grid, and $A(0)=1$ gives the sum condition.

For monotonicity let $X=e^{2\pi i t/p}$ and
$P(Y)=\prod_{s=1-q}^{q-1}(Y-X^s)=\sum_j C_jY^j$.
Up to a positive constant this is $(Y-1)Y^{q-1}\sum_{s=1-q}^{q-1}a_{|s|}Y^s$, by (2). The identity

$$
(Y-X^{q-1})P(XY)=(X^{2q-1}Y-X^{q-1})P(Y)
$$

gives for $1\le j\le q-1$

$$
\frac{C_j}{C_{j-1}}
=\frac{\sin(\pi(j-2q)t/p)}{\sin(\pi jt/p)}>0.
$$

Indeed $jt/p=jv/q-j/(pq)$ and $(j-2q)t/p=jt/p-2v+2/p$. Since the fractional part of $jv/q$ is between $1/q$ and $1-1/q$, these two sines have the same sign. Now $C_0=-1$, and $C_j$ for $1\le j<q$ is a positive multiple of $a_{q-j}-a_{q-1-j}$. Also $a_{q-1}>0$ by the leading coefficient. This proves (3).

Set $b_j=A(2\pi tj/p)$ for $j\bmod p$. Then $b_0=1$, $b_j\ge0$, and $b_j=0$ for $1\le j<q$ and their negatives. Its discrete Fourier transform is nonnegative by (3), and $\sum_j b_j=D$ since $t$ is invertible modulo $p$.

For completeness, this proves $D=\vartheta(C_p^{q-1})$ directly. Averaging the standard theta program (maximize the sum of entries of a positive semidefinite matrix of trace 1 vanishing on edges) over translations gives the equivalent problem of maximizing $\sum_j u_j$ for real even cyclic sequences $u$ with $u_0=1$, nonnegative Fourier transform and zeros at edge distances. The matrix is $(u_{i-j}/p)_{i,j}$. The sequence $b$ attains $D$. Conversely $\sum_j a_j u_j=a_0$, and by discrete Parseval and nonnegative Fourier transforms the zero frequency alone contributes $(\sum_j u_j)/p$. This gives the matching upper bound.

## 2. Two kernels on the integers

We now turn the finite data into a certificate for every translate. Define even $g$ on $\mathbb Z$ with $g_0=D-1$, $g_k=0$ for $|k|\ge p/2$, and define $w$ supported on $1,\ldots,p-1$ with $w_{p-k}=w_k$. For $1\le k\le p/2$ set

$$
S_k=a_0+2\sum_{j=1}^{k-1}a_j+a_k,\qquad
g_k=(p-2k)a_k+S_k-1,\qquad
w_k=S_k-2k a_k.
\tag{4}
$$

For $q\le k\le p/2$ we have $a_k=0$, $S_k=1$, so $g_k=0$ and $w_k=1$. In particular the definitions agree at $k=p/2$ when $p$ is even. By (3), $w_k\ge0$ at the remaining indices too. Thus

$$
\operatorname{supp}g\subseteq\{1-q,\ldots,q-1\},
\qquad w_k\ge\mathbf 1_{\{q,\ldots,p-q\}}(k).
$$

The main point is the Fourier inequality
$$
\sum_{k\in\mathbb Z}g_k e^{ikx}\ \ge\
\left|\sum_{k\in\mathbb Z}w_k e^{ikx}\right|
\qquad(x\in\mathbb R). \tag{5}
$$

To see this, make the construction linear in $a$ by writing the isolated $-1$ in $g_0$ and (4) as $-\sum_{j=0}^{p-1}a_j$. The cyclic Fourier inversion of $a$ is a nonnegative combination of sequences $\cos(k\theta)$, $\theta=2\pi m/p$. It is enough to prove (5) for each mode, by the triangle inequality. The constant mode gives zero for both kernels. For a nonconstant mode $1\le m\le p-1$ put $u=\theta/2=\pi m/p$. Define an even sequence $r$ by

$$
r_j=(p-|j|)\cos(ju)+\cot(u)\sin(|j|u)
\quad(|j|<p),\qquad r_j=0\quad(|j|\ge p).
$$

Summing cosines gives $S_k=\cot(u)\sin(k\theta)$ for this mode, whence

$$
g_k=r_{2k},\qquad
w_k=(-1)^{m+1}r_{2k-p}
\qquad(k\in\mathbb Z).
\tag{6}
$$

To prove (5) it therefore suffices that $R(y)=\sum_j r_j e^{ijy}$ be nonnegative for every real $y$. Indeed, at $y=x/2$ the transform of $g$ is $(R(y)+R(y+\pi))/2$. Up to a factor of modulus 1 the transform of $w$ is this same sum if $p$ is even and $(R(y)-R(y+\pi))/2$ if $p$ is odd.

Here is the positivity calculation. Set $v_\pm=(u\pm y)/2$ and $A_y=(1-(-1)^m\cos(py))/2$, so $\sin^2(pv_\pm)=A_y$. Then

$$
\begin{aligned}
R(y)
&=A_y\left(\frac{1}{2\sin^2 v_+}+\frac{1}{2\sin^2 v_-}
+\cot u\,(\cot v_++\cot v_-)\right)\\
&= A_y\,\frac{\sin^2 u}{2\sin^2 v_+\,\sin^2 v_-}\ge0 .
\end{aligned}
$$

For the first line the cosine part is the average of two translates of $|\sum_{j=0}^{p-1}e^{ijy}|^2$, and the sine part uses
$\sum_{j=1}^{p-1}\sin(jz)=\sin^2(pz/2)\cot(z/2)-\frac12\sin(pz)$.
In the second line use $2\sin v_+\sin v_-=\cos y-\cos u$. Exceptional arguments are covered by continuity. This proves (5).

## 3. The upper bound for all translates

Let $\Lambda(x)=(1-|x|)_+$ and interpolate the sequences by

$$
U(x)=\sum_k g_k\Lambda(qx-k),\qquad
W(x)=\sum_k w_k\Lambda(qx-k).
$$

Since $\Lambda$ has nonnegative Fourier transform, (5) gives $\widehat U\ge|\widehat W|$. Thus $U$ is positive definite, so $U(x)\le U(0)=D-1$. By support and linear interpolation,

$$
U(x)\le (D-1)\mathbf 1_{[-1,1]}(x),\qquad
W(x)\ge\mathbf 1_{[1,1+s]}(x).
$$

Here $s=p/q-2$. For any real $y$, the function

$$
H_y(x)=U(x)-\tfrac12\big(W(x-y)+W(-x-y)\big)
$$

has nonnegative Fourier transform and hence is positive definite. For admissible $f$ the product $fH_y$ is positive definite by the Schur product theorem and has nonnegative integral. To see the latter even for measurable functions, average the nonnegative sum $\sum_{i,j}(fH_y)(x_i-x_j)$ over independent uniform points of $[-T,T]$. After division by the square of the number of points and letting that number grow, one obtains $\int (fH_y)(x)(1-|x|/(2T))_+\,dx\ge0$. Now let $T\to\infty$; $f$ is bounded by $f(0)$ and $H_y$ has compact support.

Consequently, using evenness and nonnegativity of $f$,

$$
\int_{1+y}^{1+s+y} f(x)\,dx
\le\int f(x)W(x-y)\,dx
\le \int f(x)U(x)\,dx
\le (D-1)\int_{-1}^1 f(x)\,dx .
$$

## 4. Moving endpoint atoms while keeping all Fourier coefficients nonnegative

We want a positive-definite periodic measure of period $L=p/q=2+s$, with mass 1 at 0 and the other mass $D-1$ concentrated in the open interval $(1,1+s)$ modulo $L$. The weights $b_j$ at $j/q$ almost do this, but $j=q,p-q$ are precisely the two endpoints.

For $0<\beta<1$ let $J$ be a positive integer-valued random variable with generating function

$$
P(z)=\mathbb E z^J=1-(1-z)^\beta.
$$

The binomial expansion has strictly positive coefficients in degrees $\ge1$, with sum 1 by the limit at $z=1$. The formula holds on the closed disk by continuity, using the principal power. Fix a positive step $\delta$. Keep the atom at 0, and replace every atom $b_j$ with $q\le j\le p-q$ by its mass times the law on the circle of

$$
j/q+\sigma_j\delta J \pmod L,
$$

where $\sigma_j=1$ for $j<p/2$, $\sigma_j=-1$ for $j>p/2$, and at $j=p/2$ use equal probabilities for the two signs independently of $J$. Denote the resulting even measure by $\mu_\delta$.

For sufficiently small fixed $\beta$ depending only on $D$, every Fourier coefficient of $\mu_\delta$ is nonnegative, **uniformly in $\delta$**. In fact at frequency $m$ put
$z=e^{-2\pi i m\delta/L}$,
$(1-z)^\beta=u+iv$, and $B_m=\sum_j b_j e^{-2\pi i mj/p}\in[0,D]$.
Each noncentral term is multiplied by $P(z)$, its conjugate, or their average. Thus the new coefficient is real and equals

$$
u+(1-u)B_m+E_m,\qquad
|E_m|\le (D-1)|v|.
$$

We have $0\le u\le2^\beta$ and $|v|\le u\tan(\pi\beta/2)$ because $1-z$ is in the closed right half-plane. When $u\le1$ the displayed main term is at least $u$. When $u>1$ it is at least $1-(2^\beta-1)(D-1)$. Both lower bounds absorb the error once $\beta$ is small enough.

Finally, given $\eta>0$, choose $M$ with $\Pr(J>M)<\eta$. Choose $\delta$ so small that $M\delta<s/2$. Every displaced atom with $J\le M$ now lies strictly in $(1,1+s)$ in the chosen period. Convolve $\mu_\delta$ periodically with an even nonnegative smooth positive-definite bump of integral 1 supported sufficiently close to 0; one may take the normalized autocorrelation of a nonnegative smooth bump. The result $f$ is nonnegative and positive definite on $\mathbb R$, by its nonnegative Fourier coefficients. Choose the support so small that the good displaced masses stay in $(1,1+s)$ and the central bump stays in $(-1,1)$, with its adjacent periodic copies outside $[-1-s,1+s]$.

The interval $[-1,1]$ is shorter than one period and receives at most $1+\eta(D-1)$ mass. The interval $[1,1+s]$ receives at least $(1-\eta)(D-1)$. Hence

$$
M(s)\ge \sup_{f\gg0}\frac{\int_1^{1+s} f(x)\,dx}{\int_{-1}^1 f(x)\,dx}
\ge \frac{(1-\eta)(D-1)}{1+\eta(D-1)}.
$$

Letting $\eta$ decrease to zero proves both (1) and the optimality of the stated location for rational $s$.

For arbitrary irrational $s$, each fixed quotient is continuous in the interval length with the left endpoint fixed, so the supremum agrees with the supremum over all smaller rational lengths. This argument works both for unrestricted locations and for the fixed left endpoint 1. The formula for $G$ above 1 now follows by symmetry, splitting the numerator at $\pm1$. For $0<\ell\le1$ the trivial upper bound 1 for $G(\ell)$ is attained by a positive-definite triangular bump supported in $[-\ell,\ell]$. This proves all assertions. $\square$

**Scope.** These comparisons concern the whole cone of nonnegative positive-definite functions. They do not determine the sharp constants when the test function is required to be the absolute square of an exponential sum with nonnegative coefficients.

## References

1. A. Efimov, M. Gaál and Sz. Gy. Révész, [On integral estimates of nonnegative positive definite functions](https://doi.org/10.1017/S0004972717000119), *Bull. Aust. Math. Soc.* **96** (2017), 117–125.
2. D. V. Gorbachev and S. Yu. Tikhonov, [Doubling condition at the origin for non-negative positive definite functions](https://arxiv.org/abs/1612.08637), *Proc. Amer. Math. Soc.* **147** (2019), 609–618.
3. C. Bachoc, A. Pêcher and A. Thiéry, [On the theta number of powers of cycle graphs](https://arxiv.org/abs/1103.0444), especially §3 and equation (18).
