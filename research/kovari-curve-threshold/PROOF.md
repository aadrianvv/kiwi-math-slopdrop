# The sharp half-threshold for Kővári’s curve problem

Research draft, 14 December 2026. In [T. Kővári, *Asymptotic values of entire functions of finite order with density conditions* (1965), p. 233, after (1.2)](https://acta.bibl.u-szeged.hu/14078/1/math_026_fasc_003_004_233-237.pdf#page=1), the question is whether boundedness on **any** curve to infinity implies $\rho\Delta\ge1/2$ for an entire function of order $\rho$ whose occupied exponents have gaps at least $1/\Delta$. Kővári gives $1/\pi^2$. We prove the proposed $1/2$, allowing finite lower order and Pólya maximal density instead of uniform gaps.

For a nonconstant entire function $f(z)=\sum_{n\ge0}a_n z^n$ write
$$
M(r)=\max_{|z|=r}|f(z)|,\qquad
\lambda=\liminf_{r\to\infty}\frac{\log\log M(r)}{\log r}<\infty .
$$
Let $N(t)=\#\{0\le n\le t:a_n\ne0\}$ and let
$$
\Delta=\lim_{\xi\uparrow 1}\limsup_{t\to\infty}
 \frac{N(t)-N(\xi t)}{(1-\xi)t}
$$
be the maximal density (see [Sheremeta, pp. 115–116](https://matstud.org.ua/ojs/index.php/matstud/article/download/641/291/#page=1)). Clearly eventual gaps at least $p$ imply $\Delta\le1/p$.

**Theorem.** If $\lambda\Delta<1/2$, then every continuous $\gamma:[0,\infty)\to\mathbb C$ with $|\gamma(s)|\to\infty$ satisfies
$$
\boxed{\quad
\limsup_{s\to\infty}
\frac{\log |f(\gamma(s))|}{\log M(|\gamma(s)|)}
\ \ge\ \cos(\pi\lambda\Delta).
\quad} \tag{1}
$$
In particular there is no finite asymptotic value, or even a bounded escape path. The half-threshold for this last conclusion is sharp: for integer $p\ge1$ the power series for $\sin(\sqrt{z^p})/\sqrt{z^p}$ is entire of order $p/2$, has gaps $p$, and tends to zero on the positive ray (the order follows by evaluating with $z^p$ negative real and by the elementary upper bound). The cosine in (1) is sharp as a function of $\lambda\Delta$, as shown in §5.

The [Hayman–Lingham list, Problem 2.12a and update](https://arxiv.org/pdf/1809.07200#page=28), prints a threshold $1$ for asymptotic values, which the same example contradicts; the primary Kővári paper has the half-threshold. The update cites [Fryntov (1998)](https://doi.org/10.1080/17476939808815133) for the lower bound $2\cos(\pi\lambda\Delta)-1$ in the range $\lambda\Delta<1/3$ on curves meeting every circle once. Our proof requires neither that restriction on curves nor a monotone lift. It does not prove the separate **minimum modulus** inequality. Related literature includes [Rossi (1993)](https://doi.org/10.1080/17476939308814657) on radial growth and Fenton–Rossi, [*A reverse cos $\pi\rho$ theorem and a question of Fryntov*](https://doi.org/10.1007/BF03321820), Comput. Methods Funct. Theory 12 (2012), 167–172. The available abstract connects that theorem to Fryntov’s question but does not state its scope; full-text priority comparison remains open.

## 1. Near-maximum points cannot leave a long empty arc

Suppose $r_j\to\infty$, $L_j=\log M(r_j)$ and $\log M(e r_j)=O(L_j)$. For each fixed $\tau<1$, every open arc of angular length strictly greater than $2\pi\Delta$ by a fixed margin contains a point with
$$
\log|f(r_j e^{i\theta})|\ge \tau L_j
$$
for all large $j$, uniformly in the placement of the arc. For $\Delta=1$ the assertion is vacuous.

Indeed, suppose there is a contrary subsequence. Suppress $j$ and rotate by $\theta_0$ so the high points lie in $|\theta|\le b=\pi(1-\Delta-\epsilon)$ for some fixed $\epsilon>0$, $0<b<\pi$. Define
$$
F(w)=\frac1{2\pi}\int_{-\pi}^{\pi}
 f(r e^{i(\theta_0+\theta)})e^{-iw\theta}\,d\theta.
$$
This is entire, $F(n)=a_n r^n e^{in\theta_0}$ for nonnegative integers and $F(n)=0$ for negative integers. For a fixed small $\eta>0$, $(\pi-b)\eta<1-\tau$, the two parts of the integral give
$$
\log|F(w)|\le L+b|\Im w|,\qquad |\Im w|\le\eta L .
$$
Also some integer $m$ in $[0,CL]$ has $\log|F(m)|\ge L-O(\log L)$: Cauchy's estimate at $er$ bounds $|a_n|r^n$ by $\exp(O(L)-n)$, and the sum of all the term moduli is at least $e^L$.

For any fixed $s>0$ the number of occupied indices in $(m-sL,m+sL)$ is at most $2sL\Delta+o(L)$. To see this, pass to any subsequence with $m/L\to u\in[0,C]$ and use the maximal-density bound on the fixed rescaled interval $[\max(0,u-s),u+s]$, enlarged by arbitrarily small margins. For clarity, on any fixed $[aL,b'L]$, $0\le a<b'$, the asymptotic upper count divided by $L$ is at most $(b'-a)\Delta$: partition downwards from $b'L$ into geometric intervals with ratio $\xi$ close to one. Use the defining limsup on each of finitely many intervals, allowing a last overshoot of at most $(1-\xi)b'L$, or a remaining interval of arbitrarily small relative length at zero. Then let $\xi\uparrow1$.

Consequently the number $n_F(sL)$ of zeros in $|w-m|<sL$ is at least $2sL(1-\Delta)-o(L)$. Jensen's formula at $m$ gives
$$
\int_0^\eta \frac{n_F(sL)}{Ls}\,ds
\le \frac{2b\eta}{\pi}+o(1).
$$
Fatou's lemma bounds the lower limit by $2(1-\Delta)\eta$, a contradiction.

## 2. A two-point comparison

Work in the plane with coordinates $(x,y)$, on a vertical strip $-X\le x\le X$. Suppose $u\ge0$ is continuous and harmonic wherever positive. Let
$$
v(x,y)=A^{-1}u(x,y)e^{-\phi(x)},\qquad
0\le v<1,\qquad |\phi'|\le\beta,\quad |\phi''|\le D ,
$$
with $A>0$ and $\phi$ of class $C^2$. Suppose a closed set $K$ separates two disjoint open sets $E_1,E_2$ in the plane, meaning that their union is $\mathbb R^2\setminus K$, and $K$ has bounded intersection with every bounded $x$-strip. Assume $v\le c$ on $K$ in the strip and on both vertical boundary lines, with $0<c<1$. Take $\theta=\arccos c$, and $\kappa>\beta$ such that
$$
(\kappa^2-\beta^2-D)\cot\theta>2D\theta .
$$
For $P\in E_1,Q\in E_2$ in the strip where $v(P),v(Q)>c$ put
$$
h=\theta-\arccos v,\qquad s=\tfrac12|P-Q|.
$$
We claim
$$
\sqrt{h(P)h(Q)}\le \kappa s . \tag{2}
$$

Otherwise $\sqrt{h(P)h(Q)}-\kappa s$ has a positive maximum on the closure of the admissible pairs with $s\le\theta/\kappa$. Indeed the joining segment meets $K$ and has length at most $2\theta/\kappa$, so such pairs are bounded. A positive maximizing pair lies in the interior: neither point can meet $K$ or the strip boundary, both $h$-values are positive, and $0<s<\theta/\kappa$.

Write
$$
\omega=(Q-P)/(2s),\quad a=\arccos v(P),\quad b=\arccos v(Q),
\quad r=\sqrt{h(Q)/h(P)} .
$$
Stationarity under free changes in $P,Q$ yields
$$
\nabla h(P)=-\kappa\omega/r,\qquad \nabla h(Q)=\kappa r\omega .
$$
Keep the direction fixed and set $C=(P+Q)/2$. Vary the pair as
$$
P'=C+t\omega^\perp-\sigma\omega,\qquad
Q'=C+t\omega^\perp+\sigma\omega
$$
near $(t,\sigma)=(0,s)$. Both maps are isometries. At this point the two first variations of $(h(P'),h(Q'))$ are $(0,0)$ and $(\kappa/r,\kappa r)$, both parallel to $(h(P),h(Q))$. Hence the Hessian of the degree-one homogeneous geometric mean makes zero contribution to the Laplacian in $(t,\sigma)$. Maximality gives
$$
0\ge\Delta_{t,\sigma}
  \big(\sqrt{h(P')h(Q')}-\kappa\sigma\big)
=\tfrac12\big(r\Delta h(P)+r^{-1}\Delta h(Q)\big).
$$

On the other hand, from $u=Ae^{\phi(x)}\cos(\theta-h)$ and harmonicity of $u$,
$$
\Delta h=\cot(\theta-h)
  \big(|\nabla h|^2-\phi'(x)^2-\phi''(x)\big)-2\phi'(x)h_x .
$$
Substitution bounds the last half-sum from below by
$$
\frac{\kappa^2-\beta^2-D}{2}
  (r\cot a+r^{-1}\cot b)
+\frac{\kappa^2}{2}(r-r^{-1})(\cot b-\cot a)
+\kappa\,\omega_x(\phi'(x_P)-\phi'(x_Q)).
$$
The middle term is nonnegative since $r>1$ precisely when $b<a$. The last term is at least $-2\kappa Ds>-2D\theta$ if $D>0$ (and zero for $D=0$). Since $a,b\in(0,\theta)$ the resulting lower bound is positive by the choice of $D$. This contradiction proves (2).

## 3. The lifted path and the weight

Suppose (1) is false. Choose $c$ strictly between the limsup (or zero, if larger) and $\cos(\pi\lambda\Delta)$, and set $\theta=\arccos c$. Choose $\lambda<\beta<\kappa$ and then $D>0$ sufficiently small that
$$
(\kappa^2-\beta^2-D)\cot\theta>2D\theta,\qquad \pi\kappa\Delta<\theta .
$$
Take a continuous logarithm of the tail of $\gamma$, and extend to the left by a horizontal ray. This gives a continuous path $\Gamma(t)$, $-\infty<t<\infty$, whose first coordinate tends to $-\infty,+\infty$ at the respective ends. Its image $K$ is closed and bounded in every bounded $x$-strip.

Here is a separation argument also valid for repeated crossings. For $P\notin K$ continue $\arg(\Gamma(t)-P)$ starting in $(\pi/2,3\pi/2)$ far to the left. At the right end it lies in $(-\pi/2,\pi/2)+2\pi j(P)$, for an integer locally constant off $K$. Take $E_1=\{j=0\}$, $E_2=\{j\ne0\}$. On each fixed vertical line the sufficiently low points have $j=0$ and the sufficiently high points $j=1$. Indeed, for such a point the path can be deformed to the real axis by first multiplying its imaginary coordinate continuously down to zero, then straightening the real coordinate to $t$. This avoids the point throughout, since the original heights above the point's real coordinate are bounded; the ends remain in their respective half-planes uniformly in the deformation. The assertion follows for the real axis directly. This proves the needed separation without any regularity assumption on the lift.

Use $u(x,y)=\log^+ |f(e^{x+iy})|$ and $U(x)=\max_y u(x,y)$. By the definition of lower order, choose arbitrarily large $X$ with
$$
U(X)\le \exp((\lambda+\beta)X/2).
$$
Choose a nonnegative smooth $\phi=\phi_X$ zero on $x\le\sqrt X$, with $0\le\phi'\le\beta$, $|\phi''|\le D$, and $\phi'=\beta$ for $x\ge\sqrt X+B$, for fixed sufficiently large $B$. Such a weight follows by integrating a smooth step rescaled to width $B$. Put
$$
A_X=\max_{-X\le x\le X} U(x)e^{-\phi(x)}.
$$
This tends to infinity since $A_X\ge U(\sqrt X)$. The normalized $v=(1-\epsilon)A_X^{-1}u e^{-\phi}$, for fixed $0<\epsilon<1$, tends uniformly to zero on each $x\le x_*$ within the strip, and on $X-C_0\le x\le X$ for every fixed $C_0$, by monotonicity of $U$ and the chosen bound at $X$. On $K$ at large $x$ one has $u\le cU$ by the choice of $c$ and the original tail. Thus for large $X$ all boundary requirements of (2) hold.

Choose $x_X$ attaining $A_X$. Then $x_X\to\infty$, $X-x_X\to\infty$ and
$$
U(x_X+1)\le e^\beta U(x_X).
$$
Therefore §1 applies at $r=e^{x_X}$, where the maximum of $v$ on the vertical line is $1-\epsilon$.

## 4. The contradiction

Fix $2\pi\Delta<L<2\theta/\kappa$ and $c<\tau<1$ sufficiently close to one that $\theta-\arccos\tau>\kappa L/2$. Use $0<\epsilon<1-\tau$ in §3. On the line $x=x_X$ the closed $2\pi$-periodic set
$$
\{y:v(x_X,y)\ge\tau\}
$$
is nonempty and, for all large $X$, has all complementary intervals of length less than $L$ by §1 with threshold $\tau/(1-\epsilon)$ (or just periodicity if $L>2\pi$). It avoids $K$. It has points in $E_1$ far below and in $E_2$ far above. Hence two of its points of different labels are separated by less than $L$: between one low and one high point take the first high-label point and the last low-label point before it; the label subsets are relatively closed in the high-value set. For these points (2) gives
$$
\theta-\arccos\tau\le\kappa |P-Q|/2<\kappa L/2 ,
$$
a contradiction. This proves (1).

## 5. Sharpness

Fix $0<\alpha<1/2$ and an integer $p\ge1$. Use the classical product
$$
f(z)=\prod_{j\ge1}(1-z^p/j^{1/\alpha}).
$$
Absolute convergence and the elementary symmetric coefficients give precisely the multiples of $p$ as support. The maximum at radius $r$ is attained with $z^p=-r^p$. With $T=r^{p\alpha}$, Riemann sums yield
$$
T^{-1}\log M(r)\longrightarrow
 \int_0^\infty\log(1+x^{-1/\alpha})\,dx
 =\pi/\sin(\pi\alpha),
$$
$$
\limsup_{r\to\infty}T^{-1}\log |f(r)|\le
 \int_0^\infty\log|1-x^{-1/\alpha}|\,dx
 =\pi\cot(\pi\alpha).
$$
Indeed the tails near zero and infinity are controlled by integrable monotone bounds; for the upper bound truncate the second integrand from below near $1$ and then remove the truncation. The integral evaluations follow by integrating by parts for the first (Euler’s beta integral), then continuing $\int_0^\infty\log(1+w x^{-1/\alpha})\,dx=\pi w^\alpha/\sin(\pi\alpha)$ from $w>0$ to the slit plane and taking real parts at $w=-1+i0$. Passage to the boundary is justified by the locally integrable logarithmic bound near $x=1$. Thus $\lambda=p\alpha$, $\Delta=1/p$, and (1) is attained on the positive ray.
