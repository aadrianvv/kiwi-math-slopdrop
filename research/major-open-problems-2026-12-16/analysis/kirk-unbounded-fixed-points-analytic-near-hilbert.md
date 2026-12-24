# Real-analytic near-Hilbert norms with an unbounded nonexpansive fixed-point set

## 1. Scope

**Theorem.** For any $\eta>0$ and $0<\delta<1$, the real Hilbert space $X=\mathbb R\oplus\ell^2$ has an equivalent norm $N$, real-analytic away from 0, with Banach–Mazur distortion less than $1+\eta$ from the Hilbert norm, and with
$
 (1-\delta)\|h\|_2^2\le D^2(\tfrac12N^2)(z)[h,h]\le(1+\delta)\|h\|_2^2\qquad(z\ne0).
$
The positive affine slice $C=\{(s,x):s\ge0,\ x\ge0,\ s+\sum_i2^{-i}x_i=1\}$ is unbounded and every nonexpansive $C\to C$ for $N$ has a fixed point.

This upgrades the smooth near-Hilbert construction to **real analyticity** (in the Fréchet sense, via a local holomorphic extension of the norm at every nonzero point). The antecedent of the slice and localization is [Japón–Laguna-Ricart, arXiv:2610.14868, Theorem 1.1](https://arxiv.org/abs/2610.14868), which already gives an affirmative answer to Kirk's unrestricted question with a nonsmooth maximum norm. For the fixed-point step see [Kirk–Ray, Studia Math. 64 (1979), Theorem 2.1](https://doi.org/10.4064/sm-64-2-127-138). Under the Hilbert norm itself such a set does not exist by [Ray 1980](https://doi.org/10.1090/S0002-9947-1980-0558189-3). Targeted analytic-renorming searches did not locate this refinement. No analyticity at the origin or uniform complex extension radius on the whole sphere is asserted.

## 2. An analytic tilt: complex convergence independent of real derivative control

Let $z=(s,x)\ne0$, $R=\|z\|_2$, $u=z/R$ with scalar coordinate $u_0$, and $\sigma_n=\sum_{i=0}^n u_i^2$. Fix a smooth nondecreasing real cutoff $\chi$ equal to 0 for arguments at most $1/4$ and to 1 from $3/4$ onwards. It will only prescribe polynomial coefficients, not appear in the resulting analytic function.

For $n\ge1$ set $\varphi_n(t)=t\sqrt{t^2+n^{-2}}$ on $[-1,1]$. Choose an odd real polynomial $p_n$ with $\|p_n-\varphi_n\|_{C^2([-1,1])}\le2^{-12}n^{-3}$. Such polynomials follow by uniformly approximating the odd second derivative by an odd polynomial and integrating twice with the correct value and first derivative at 0. Put $Z_n(u)=\sum_{i=1}^n p_n(u_i)$, $S_n(u)=\sum_{i=1}^n\varphi_n(u_i)$. On the real unit sphere $Z_n,S_n$ have uniformly bounded values, gradient norms and Hessian norms as functions of their ambient coordinates at those points. For $S_n$, use $\sum_i |u_i|^2\le1$, $|\varphi_n'(t)|\le2\sqrt{t^2+n^{-2}}$, $|\varphi_n''(t)|\le3$, and $\sum_{i\le n}|u_i|\le\sqrt n$. The polynomial errors in value, gradient and Hessian are bounded respectively by $n,\sqrt n,1$ times the stated approximation error. In particular $|Z_n|\le3$.

For any integer $m\ge2$ define
$
 B_m(t)=\sum_{j=0}^m\chi(j/m)\binom mj t^j(1-t)^{m-j}.
$
The $B_m$ converge to $\chi$ in $C^2([0,1])$. Indeed their derivative of order $j=0,1,2$ is the Bernstein average with $m-j$ trials of the $j$-th $1/m$-forward difference of $\chi$ times $m(m-1)\cdots(m-j+1)$. After division of that finite difference by $(1/m)^j$ it approximates $\chi^{(j)}$ by the fundamental theorem of calculus and uniform continuity. The binomial argument divided by $m$ concentrates uniformly at $t$ by its variance bound $1/(4m)$ and its bias at most $j/m$. This gives the asserted convergence including both endpoints.

Let $M_n=1+n\max_{|t|\le2}|p_n(t)|$, where this maximum is complex; put $M_0=1$. Independently for each $n\ge0$ choose $m_n$ so large that
$
 \|B_{m_n}-\chi\|_{C^2([0,1])}\le2^{-12-n},
 \qquad 2^{-m_n}\max(M_n,M_{n+1})\le2^{-n}.
$
There is no upper restriction on $m_n$. Use the analytic weights $W_n=B_{m_n}(\sigma_n)-B_{m_{n-1}}(\sigma_{n-1})$ and define $H(z)=\sum_{n\ge1} W_n(z) Z_n(u)$.

**Local holomorphic convergence.** At a given nonzero real $z_*$, complexify $\ell^2$ and take the local holomorphic square root of the continuous complex quadratic form $\sum_i z_i^2$, with positive value at $z_*$. In a sufficiently small complex ball around $z_*$, $u=z/\sqrt{\sum_i z_i^2}$ is holomorphic with complex Hilbert norm at most 2, and $\sum_i u_i^2=1$. For any fixed sufficiently small $\gamma>0$, shrink the ball so that $|1-\sigma_n|\le\gamma$ for all sufficiently large $n$, uniformly on the ball: the tail norm of $z$ is bounded by the tail norm of $z_*$ plus the ball radius, and the denominator is bounded away from zero. By the binomial identity and the flat value $\chi(j/m)=1$ when $j/m\ge3/4$,
$
 |1-B_m(t)|\le[2(1+\gamma)\gamma^{1/4}]^m\le 2^{-m}\qquad(|1-t|\le\gamma)
$
after fixing $\gamma$ small. Thus the tail term $W_n Z_n$ is bounded on that ball by $M_n(2^{-m_n}+2^{-m_{n-1}})\le2^{-n}+2^{-(n-1)}$. The local uniform holomorphic sum proves real analyticity of $H$, including at points with $x=0$ and $s\ne0$; the scalar coordinate was deliberately included in $\sigma_n$.

**Uniform real estimates.** Write $w_n=\chi(\sigma_n)-\chi(\sigma_{n-1})$ and $H_*=\sum_{n\ge1}w_n S_n$. On the real unit sphere the $w_n$ are nonnegative and sum to $1-\chi(u_0^2)\le1$. On the nonzero real space, using the normalization derivatives $Du=O(R^{-1})$, $D^2u=O(R^{-2})$, the sums over $i$ of the absolute directional derivatives of $u_i^2$ are $O(\|h\|/R)$ and $O(\|h\|\|k\|/R^2)$ by Cauchy–Schwarz. In differentiating $w_n$, split each difference at $\sigma_n,\sigma_{n-1}$ into coefficient changes $O(u_n^2)$ and differences $D(u_n^2),D^2(u_n^2)$. This gives the same summable bounds for the directional derivatives of $w_n$. Each $W_n-w_n$ and its first and second derivatives instead have bounds $O(2^{-n})$ times the corresponding powers $R^0,R^{-1},R^{-2}$, directly from the $C^2$ error and the uniform derivatives of $\sigma_n$. The product rule with the uniform $Z_n$ estimates gives $|H|\le C$, $\|DH\|\le C/R$, $\|D^2H\|\le C/R^2$. Real sum differentiation is justified locally either by the holomorphic sum or by the uniform estimates and the locally finite $w_n$.

If $x\ge0$ and $u_0^2\le1/8$, then $\sum w_n=1$ and $w_n>0$ implies $S_n\ge\sigma_n-u_0^2>1/8$. The uniform value difference
$
 |H-H_*|\le \sup_n|Z_n-S_n|+3\sum_{n\ge1}|W_n-w_n|
 \le 2^{-12}+9\cdot 2^{-12}<1/16
$
uses the geometric error bounds. Hence $H\ge1/16$ in this region. The function $H$ is positively degree zero, even in $s$ and odd under $x\mapsto-x$.

## 3. Norm and fixed-point property

Set $N(z)^2=R^2+\varepsilon sRH(z)$. For sufficiently small $\varepsilon>0$ the function $sRH$ is even, positively two-homogeneous, its value and first derivative are $O(R^2)$, $O(R)$, and its Hessian is uniformly bounded. Thus $N^2$ is positive away from 0, globally strongly convex (including through 0 by $C^1$ matching), and its symmetric unit sublevel gauge is an equivalent norm with the stated arbitrary Hessian and distortion bounds. The positive square root is real-analytic at every nonzero point.

Put $p=(1,0)\in C$. For any escaping sequence $z_j=(s_j,x_j)\in C$, $s_j\in[0,1]$, $r_j=\|x_j\|\to\infty$, and $x_j/r_j\rightharpoonup0$ because $0\le x_{j,i}\le2^i$ for each fixed $i$. At $Y_j=z_j-p$, the scalar coordinate stays bounded and $H(Y_j)\ge1/16$ for large $j$. Differentiating $N^2$ shows
$
 \liminf_j\partial_s N(Y_j)\ge\varepsilon/32,\qquad
 D_xN(Y_j)[v]\longrightarrow0\quad\text{for each fixed }v.
$
Indeed $R/N\to1$, the leading tilt derivative is $\varepsilon R H/(2N)$, and the extra derivatives of $R,H$ are $O(1/r_j)$ after dividing by $N$ because the scalar coordinate is bounded. The transverse Hilbert derivative tends to 0 by weak nullness. The Hessian of $N$ is uniformly $O(1/R)$ off zero. For fixed $y=(b,v)\in C\setminus\{p\}$ one has $1-b>0$, and Taylor's theorem along $Y_j+\theta(p-y)$ gives
$
 \liminf_j [N(z_j-y)-N(z_j-p)]\ge\varepsilon(1-b)/32>0. \tag{1}
$

For completeness, $C$ is closed convex and contains $(0,2^i e_i)$. If $T:C\to C$ is nonexpansive and $Tp=y\ne p$, let $x_t$ be the contraction fixed point of $tT+(1-t)p$, $0<t<1$. Then $N(x_t-y)\le tN(x_t-p)+(1-t)N(p-y)$, so (1) forces $(x_t)$ bounded. Also $N(Tx_t-x_t)\to0$ as $t\uparrow1$. The asymptotic center of any sequence $x_{t_j}$, $t_j\uparrow1$, exists in $C$ by reflexivity and weak lower semicontinuity of the convex continuous coercive function $u\mapsto\limsup_j N(x_{t_j}-u)^2$. It is unique by the uniform quadratic midpoint deficit of $N^2$. Nonexpansiveness and the approximate fixed point property carry this center to another minimizer, so it is fixed. If $Tp=p$, there is nothing to prove.
