# Width and antipodal curvature ratio do not determine a smooth convex body in dimension five

*Research draft. A proposed counterexample to T. Kobayashi's Problem 1.13 [1], also G. Bianchi's Problem 3.27 [2].*

**Theorem.** There exist two $C^\infty$ strictly convex bodies in $\mathbb R^5$, with everywhere positive Gauss curvature and constant width two, that are not translates but have the same function
$$
u\longmapsto\frac{\kappa(-u)}{\kappa(u)},\qquad u\in S^4.
$$
Here $\kappa(u)$ is the Gauss–Kronecker curvature at the point of outer normal $u$.

This concerns only the stated geometric data, not equality of complex Fourier zero sets. In dimension three Chen [3, Theorem 1.4] gives a positive result for the width and ordered ratio. Our construction uses the five-dimensional Cartan cubic, familiar in a different elliptic context from [4]. The mechanism is to construct a linear elliptic operator with a controllable one-dimensional kernel, approximate its coefficients by linearizations at oscillatory support functions, and then solve an augmented nonlinear equation.

## 1. The support function map

Use the round metric on $S^4$ to identify symmetric tensors with self-adjoint endomorphisms of its tangent spaces. Write
$$
A_f=\nabla^2_{S^4}f+f I,\qquad
\mathcal R(f)=\tfrac12\big[\log\det(I+A_f)-\log\det(I-A_f)\big].
$$
Take odd $f$ with $\|f\|_\infty<1$ and $\|A_f\|_{\mathrm{op}}<1$ pointwise. Then $h=1+f$ is a support function of width two with positive curvature-radius matrix $I+A_f$. Indeed its homogeneous extension has positive tangential Hessian, and convexity on lines through zero follows from positive width. The support parametrization $u\mapsto h(u)u+\nabla h(u)$ has differential $A_h$ on tangent spaces, giving $\kappa(u)=1/\det A_h(u)$. Under the antipodal identification $A_f(-u)=-A_f(u)$. Thus the ordered ratio in the theorem is $\exp(2\mathcal R(f))$. Its half-logarithm has derivative
$$
D\mathcal R(f)v=(I-A_f^2)^{-1}:A_v,\qquad B:C=\operatorname{tr}(BC). \tag{1}
$$
This follows by differentiating both log determinants and adding their inverse matrices.

Realize $\mathbb R^5$ as the space $V$ of real trace-free symmetric $3\times3$ matrices with inner product $\operatorname{tr}(XY)$. Rotations in $SO(3)$ act by conjugation. Write $\Gamma$ for the group of 60 rotations of a regular icosahedron. Throughout we use the **odd, $\Gamma$-invariant** subspaces of functions on the unit sphere of $V$. This excludes nonzero linear functions: a $\Gamma$-invariant symmetric matrix on $\mathbb R^3$ must be scalar, since the icosahedral rotation group has no invariant line or plane in $\mathbb R^3$. Consequently distinct support functions in $1+$ this subspace cannot differ by translation. The map $\mathcal R$ preserves this symmetry class.

## 2. A model family of elliptic operators

Put
$$
p(X)=\sqrt6\operatorname{tr}(X^3),\quad T=\pi/3,\quad
D(t)=\sqrt{2/3}\operatorname{diag}\big(\cos t,\cos(t-2\pi/3),\cos(t+2\pi/3)\big).
$$
Every orbit has a representative $D(t)$, $0\le t\le T$, by diagonalization and ordering of the eigenvalues. On this interval $p=\cos 3t$, and the antipodal map interchanges $t$ and $T-t$ up to conjugation.

We first build a smooth even $SO(3)$-equivariant nonnegative tensor $P$ such that, for $|s|\le1$,
$$
B_s=I+(14+s)P,\qquad L_s v=B_s:A_v,\qquad L_s p=s p. \tag{2}
$$
In the interior $0<t<T$, coordinates are $X=gD(t)g^{\mathsf T}$ with $g\in SO(3)$ modulo the finite diagonal sign stabilizer. The radial vector has unit length and is orthogonal to the three infinitesimal rotations of the eigenframe. Let $J_0,J_1,J_2$ act on the right argument of $g$ by the three coordinate rotations with angular speed one, ordered so that the lengths of those tangent vectors are
$$
l_0=2\sin t,\qquad l_1=2\sin(T-t),\qquad l_2=2\sin(T+t).
$$
These are $\sqrt2$ times the respective absolute eigenvalue differences, by differentiating conjugation. Let $\Pi_j$ be the orthogonal projections onto the corresponding tangent lines. The diagonal Hessian entries in these unit directions are
$$
l_j^{-2}J_j^2 v+(l'_j/l_j)v_t. \tag{3}
$$
Indeed the orbit metric is diagonal in this invariant frame, the brackets of two different rotations lie in the third direction, and $\nabla_{J_j}J_j=-l_jl'_j\partial_t$ by the metric connection formula. The radial entry is $v_{tt}$.

The angular entries of $A_p$ are
$$
\lambda_j=p-3\sin(3t)\,l'_j/l_j .
$$
In particular $\lambda_1=p+3\sin(3t)\cot(T-t)$. As $\sum l'_j/l_j=3\cot3t$, we have $\operatorname{tr} A_p=-14p$. It suffices to take $P=\sum c_j\Pi_j$ with nonnegative coefficients satisfying
$$
\sum_j c_j\lambda_j=p. \tag{4}
$$
Under antipodal reflection indices $0,1$ are exchanged and $2$ fixed; the corresponding $\lambda_j$ change sign. Use the following choices and smooth convex interpolations in the indicated overlaps.

* On the left half $0<t<T/2$ the basic choice is $c_1=p/\lambda_1$, $c_0=c_2=0$. Here $0<c_1\le1$, and $c_1\le1/4$ if $t\ge\pi/12$, since $\tan(3t)\ge1$ and $\cot(T-t)\ge1$ there.
* Near zero use $c_0=0$, $c_1=c_2=p/(\lambda_1+\lambda_2)$. Both $\lambda_1,\lambda_2$ tend to one. Interpolate to the basic choice within a sufficiently small neighborhood so that $c_1+c_2\le6/5$ and $1/(4\sin^2 t)\ge6$ there. This defines a smooth tensor across $t=0$: $\Pi_1+\Pi_2$ projects onto the off-diagonal block between the simple largest eigenspace and its orthogonal complement, hence is smooth. Its coefficient is even analytic in $t$ near zero since the two angular entries are interchanged by $t\mapsto-t$. It is therefore a smooth function of $p=\cos 3t$ there.
* Use the reflected choices on the right half. To join across $T/2$, where $\lambda_1=3\sqrt3$ and $\lambda_0=-3\sqrt3$, use
$$
c_1=\frac{p+\sqrt{p^2+\varepsilon_0^2}}{2\lambda_1},\qquad
c_0=\frac{p-\sqrt{p^2+\varepsilon_0^2}}{2\lambda_0},\qquad c_2=0
$$
on a small symmetric neighborhood, with a fixed small $\varepsilon_0>0$. These coefficients are nonnegative, respect reflection and satisfy (4). Choose the neighborhood and $\varepsilon_0$ small enough that $\sum c_j\le1/3$ there, including the symmetric interpolation to the basic choices.

This proves (2). The eigenvalues of $B_s$ lie in $[1,19]$, since $\sum c_j\le6/5$. The radial coefficient is one. Write
$$
b_j=1+(14+s)c_j,\qquad a=(14+s)\sum c_j,\qquad \operatorname{tr}B_s=4+a .
$$

## 3. The angular gap and the augmented inverse

For fixed $t$, an orbit function lifted to $SO(3)$ is left $\Gamma$-invariant. If its Haar mean is zero, only angular momenta $\ell\ge6$ occur. Here are the details. In the standard Peter–Weyl decomposition for $SO(3)$, the irreducible representation of degree $\ell$ has character
$$
\chi_\ell(\theta)=1+2\sum_{k=1}^{\ell}\cos(k\theta).
$$
The dimension of its $\Gamma$-fixed subspace is
$$
\frac{(2\ell+1)+15\chi_\ell(\pi)+20\chi_\ell(2\pi/3)+
12\chi_\ell(2\pi/5)+12\chi_\ell(4\pi/5)}{60},
$$
using the rotation angles of the icosahedron. Substitution gives zero for $\ell=1,2,3,4,5$. On angular momentum $\ell$, $-\sum_j J_j^2$ equals $\ell(\ell+1)$ and each $-J_j^2$ is bounded above by $\ell^2$, by the usual rotation weights $-\ell,\ldots,\ell$.

Let $d_-\le d_0\le d_+$ be the ordered values of $b_j/l_j^2$. The angular energy on a component of degree $\ell$ is at least
$$
d_- \ell^2+d_0\ell
$$
times its squared norm: only the least expensive rotation can cost less than $d_0$, and its unweighted energy is at most $\ell^2$ times that norm. Always $d_-\ge1/4$. We verify that the displayed lower bound exceeds $4+a$ by a uniform positive amount for $\ell\ge6$.

* On the central region $\pi/12\le t\le T-\pi/12$ we have $a\le5$, so even $\ell(\ell+1)/4\ge10.5$ suffices.
* On the left basic region $t<\pi/12$, $a\le15$ and $d_0\ge\min(3,(1+a)/4)$ by the bounds for indices zero and one. Thus $9+6d_0>4+a$ with uniform slack.
* Near zero, including the interpolation there, $a\le18$ and $d_0\ge\min(6,(1+a/2)/4)$ by index zero and the larger of indices one and two. Thus $9+6d_0\ge10.5+0.75a>4+a$ with uniform slack.

The right side follows by reflection. These estimates apply also to arbitrary zero-mean orbit functions by orthogonal summation.

By (3),
$$
L_s v=v_{tt}+\left(\sum_j b_j l'_j/l_j\right)v_t+
\sum_j(b_j/l_j^2)J_j^2v+(4+a)v.
$$
This is formally self-adjoint for the measure $m_s(t)\,dt\,dg$ in these coordinates, where $dg$ is Haar probability and $m_s>0$ solves
$$
m_s'/m_s=\sum_j b_j l'_j/l_j .
$$
The weight is comparable to $t$ at zero and $T-t$ at the other endpoint, because the collapsing direction has coefficient one there. Thus integration by parts for smooth sphere functions has zero endpoint terms. Angular terms are harmless there as $|J_j v|\le l_j\|\nabla v\|_\infty$.

The operator commutes with orbit averaging. The angular gap and radial integration by parts show that a kernel element with zero orbit means is zero. At $s=0$, the radial kernel is spanned by $p$: a radial solution $v$ has constant Wronskian $m_0(pv'-p'v)$, zero at the endpoint, so is proportional to $p$ by ordinary differential equation uniqueness in the interior. This proves simplicity in our symmetry class.

Fix $0<\alpha<1$. Let $X$ and $Y$ be the odd $\Gamma$-invariant subspaces of $C^{2,\alpha}(S^4)$ and $C^{0,\alpha}(S^4)$ respectively. Put
$$
\ell_0(v)=\frac{\int_{S^4}pv\,dS}{\int_{S^4}p^2\,dS}.
$$
For any smooth even $\Gamma$-equivariant uniformly positive tensor $B$ set
$$
\mathcal A_B(v,r)=\big(B:A_v-rp,\ \ell_0(v)\big):
 X\times\mathbb R\longrightarrow Y\times\mathbb R. \tag{5}
$$
This is Fredholm of index zero. Indeed $v\mapsto B:A_v-Mv$ is an isomorphism for $M>\sup\operatorname{tr}B$ by the maximum principle and Schauder theory on the compact sphere (or continuation from $\Delta+4-M$). Uniqueness preserves the symmetry class. The augmented map differs from the direct sum of this isomorphism and the identity on $\mathbb R$ by a compact perturbation.

For $B=B_0$, the kernel of (5) is trivial: testing $L_0v=rp$ against $p$ with the measure $m_0(t)\,dt\,dg$ forces $r=0$, and the preceding simplicity and $\ell_0(v)=0$ force $v=0$. By index zero and continuity there exists $0<\sigma<1$ such that $\mathcal A_{B_s}$ is invertible for all $|s|\le\sigma$, with
$$
\mathcal A_{B_s}^{-1}(0,1)=(p,s). \tag{6}
$$

## 4. Realizing the coefficients by oscillatory support functions

We construct smooth odd $\Gamma$-invariant functions $\theta_{n,s}$ depending smoothly on $|s|\le\sigma$, such that uniformly in $s$
$$
\|\theta_{n,s}\|_{C^1}\to0,\quad
\|A_{\theta_{n,s}}\|_{\mathrm{op}}\le q<1,\quad
B_{n,s}:=(I-A_{\theta_{n,s}}^2)^{-1}
\longrightarrow B_s\ \text{in }L^4(S^4). \tag{7}
$$
The strict bound holds **everywhere**, including patch boundaries and transitions.

Let the finite group generated by $\Gamma$ and the antipodal map act on the sphere. Outside a null set its action is free: each nonidentity element has fixed points in a proper linear subspace. Indeed conjugation on $V$ is faithful and does not contain $-I_V$, since it preserves $p$. Take finite disjoint small geodesic balls together with their group images filling the sphere up to a set of area $o(1)$, with radii at most $1/n$. To do this, use the open Dirichlet region of a point with trivial stabilizer; its translates cover up to finitely many bisectors. Apply Vitali covering in this region and keep finitely many balls with closures inside it. In each representative ball take a smooth cutoff $0\le\chi\le1$ supported in it, equal to one except in a thin outer collar. Choose collars with total area, including their images, $o(1)$.

Use normal coordinates $x_1,\ldots,x_4$ at each center, diagonalizing $P$ there with eigenvalues $\rho_i\ge0$. At the center $B_s$ has eigenvalues $\beta_i(s)=1+(14+s)\rho_i\in[1,19]$. Put
$$
a_i(s)=\sqrt{1-1/\beta_i(s)}\le q_0=\sqrt{18/19}<1.
$$
These are smooth in $s$ including the case $\rho_i=0$, when identically zero. Take a smooth one-periodic function $W_n$ with $|W_n''|\le1$ and $W_n''\in\{-1,1\}$ except on a subset of each period of relative measure at most $1/n$. For example mollify a mean-zero square wave on the circle on intervals of sufficiently small radius, then integrate twice with mean-zero primitives. The functions and their first derivatives can be taken uniformly bounded.

In the representative ball use the summand
$$
\theta(x)=\chi(x)N^{-2}\sum_{i=1}^4 a_i(s) W_n(Nx_i). \tag{8}
$$
Extend to its images by invariance under $\Gamma$ and oddness under the antipodal map, and sum over disjoint supports. For fixed $n$, take $N=N(n)$ sufficiently large. The $C^1$ norm is then $o(1)$. In the local coordinates the covariant tensor $A_\theta$ equals
$$
\chi\,\operatorname{diag}\big(a_i(s)W_n''(Nx_i)\big)+E,
\qquad \|E\|_\infty=o(1).
$$
Indeed derivatives falling on cutoffs cost at most $C_n(N^{-1}+N^{-2})$, and connection terms and $\theta I$ tend to zero uniformly. All bounds are uniform in $s$; we choose $N$ after the finite collection of balls and cutoffs. The metric in these coordinates differs uniformly from the identity by $o(1)$ as $n$ increases. Hence the endomorphism norm is at most $q_0+o(1)$ even in the collars, because the leading matrix is diagonal and $|\chi W_n''|\le1$. Discard finitely many $n$ and fix $q=(1+q_0)/2$.

For each fixed $n$ and each coordinate, by taking $N$ large the fraction of ball volume where $W_n''(Nx_i)$ is not a sign is at most $2/n$, by periodic averaging (or by slicing the ball into coordinate intervals). This can be done simultaneously in the finitely many balls. Outside these exceptional sets and the collars, squaring the endomorphism gives $\operatorname{diag}(a_i(s)^2)+o(1)$ in the local coordinates. Thus $(I-A_\theta^2)^{-1}$ agrees to $o(1)$ with $B_s$ at the center and hence with $B_s$ throughout the good part of the ball by uniform continuity in normal frames. The same holds on the images by equivariance and squaring. Uniform boundedness on the omitted set of area $o(1)$ proves (7).

## 5. Stability of the augmented equation

We claim that for all large $n$ and every $|s|\le\sigma$ the map $\mathcal A_{B_{n,s}}$ is invertible and, writing
$$
(v_{n,s},r_{n,s})=\mathcal A_{B_{n,s}}^{-1}(0,1),
$$
we have
$$
\sup_{|s|\le\sigma}\big(\|v_{n,s}-p\|_\infty+|r_{n,s}-s|\big)\longrightarrow0. \tag{9}
$$
The approximation (7) is not in operator norm on Hölder spaces. We give the compactness argument.

Suppose $n\to\infty$, $s_n\to s$, and with $B_n=B_{n,s_n}$ we have
$$
B_n:A_{v_n}=r_n p,\qquad \|v_n\|_\infty+|r_n|\le C .
$$
Pass to a subsequence with $r_n\to r$. By uniform ellipticity and bounded coefficients the interior Krylov–Safonov Hölder estimate on a finite collection of sphere charts gives a uniform $C^\gamma$ bound for some $\gamma>0$. Indeed in fixed charts the first-order connection coefficients are bounded and the zero-order term can be moved to the bounded right-hand side. Hence a further subsequence converges uniformly to a Hölder function $v$.

We verify that $L_s v=rp$. Fix $M$ exceeding all the traces of $B_n$ and $B_s$ by at least one, possible by (7). Solve the smooth-coefficient equation
$$
(M-L_s)w=Mv-rp
$$
by Schauder theory, obtaining $w\in C^{2,\gamma}$ (decrease $\gamma$ if necessary). Then $z_n=v_n-w$ satisfies
$$
(M-B_n:A_{(\cdot)})z_n
=M(v_n-v)-(r_n-r)p+(B_n-B_s):A_w\ \longrightarrow0\quad\text{in }L^4 .
$$
The notation on the left means $Mz_n-B_n:A_{z_n}$. This implies $\|z_n\|_\infty\to0$ by the local Aleksandrov–Bakelman–Pucci maximum estimate [5]. Explicitly, if $\max z_n\ge c>0$ along a subsequence, take a fixed small normal-coordinate ball of radius $b$ centered at a maximizer, and compare with
$$
\psi(x)=\max z_n-\delta(b^2-|x|^2).
$$
For $\delta>0$ sufficiently small depending on $c$ and the uniform bounds only, $M\psi-B_n:A_\psi\ge0$, since the constant part contributes at least $c$. On the boundary $z_n-\psi\le0$, but at the center it equals $\delta b^2$. The maximum estimate for $z_n-\psi$, with leading coefficients $B_n$, bounded drift and nonpositive zero-order term in the sign convention $B_n:A_{(\cdot)}-M$, bounds this positive maximum by a fixed constant times the $L^4$ norm of the residual, a contradiction. Apply the same reasoning to $-z_n$. Thus $v=w$, proving the limit equation. Smooth-coefficient regularity makes $v$ smooth.

If invertibility failed for arbitrarily large $n$, index zero would give kernel elements normalized to $\|v_n\|_\infty+|r_n|=1$, $\ell_0(v_n)=0$. Compactness along $s_n\to s$ gives a nonzero kernel element of $\mathcal A_{B_s}$, impossible. The solutions with $\ell_0=1$ are uniformly bounded in this same norm, or division by an unbounded norm gives the same contradiction. Applying compactness to those solutions and using (6) proves (9).

## 6. The exact nonlinear pair

Fix one sufficiently large $n$ so that $r_{n,-\sigma}<0<r_{n,\sigma}$ and all the invertibilities above hold. Abbreviate $\theta_s=\theta_{n,s}$. With a real parameter $\epsilon$ consider
$$
\int_0^1 D\mathcal R(\theta_s+t\epsilon v)v\,dt-rp=0,\qquad \ell_0(v)=1. \tag{10}
$$
This is a smooth equation on the indicated Hölder spaces near the compact curve of solutions at $\epsilon=0$; all matrices $I\pm A_f$ there have a strict uniform positive margin. At $\epsilon=0$ its derivative in $(v,r)$ is precisely (5) with $B=B_{n,s}$, by (1). The Banach-space implicit function theorem therefore gives solutions $(v(\epsilon,s),r(\epsilon,s))$ continuous jointly for $|s|\le\sigma$ and sufficiently small $|\epsilon|$, agreeing with $(v_{n,s},r_{n,s})$ at zero. For clarity, at this fixed $n$ the linear inverses vary continuously in operator norm and are uniformly bounded on the compact parameter interval; the uniform local contraction proof of the implicit function theorem in balls about the base solutions gives the single branch on this interval.

Choose $\epsilon>0$ small enough to preserve the strict signs at the two endpoints and the bounds $\|f\|_\infty<1$, $\|A_f\|_{\mathrm{op}}<1$ for both $f=\theta_s$ and $f=\theta_s+\epsilon v(\epsilon,s)$. At some $s$ the scalar $r(\epsilon,s)$ vanishes. By (10) the two functions then have identical $\mathcal R$, and they differ since $\ell_0(v)=1$.

The perturbed function is smooth: it is $C^{2,\alpha}$ and solves $\mathcal R(f)=\mathcal R(\theta_s)$ with smooth right-hand side and smooth uniformly elliptic nonlinearity on its compact range, by (1). Locally, first difference quotients satisfy linear equations with uniformly elliptic coefficients uniformly bounded in $C^\alpha$ by the $C^{2,\alpha}$ bound; terms from differentiating the smooth metric and the right-hand side are bounded in $C^\alpha$ as well. Interior Schauder estimates give one further derivative, and iteration gives $C^\infty$. The support functions $1+f$ now give the required bodies by §1. $\square$

## Sources

1. T. Kobayashi, [Asymptotic behaviour of the null variety for a convex domain in a non-positively curved space form](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/tk8-nullvar-1989.pdf#page=8), Problem 1.13, p. 395 (1989).
2. G. Bianchi, [The covariogram problem](https://people.dimai.unifi.it/bianchi/lavori/covariogram_survey14.pdf#page=24), Problem 3.27.
3. S. Chen, [Solutions to Bianchi's covariogram problem and Kobayashi's Fourier zero-set problem for $C^2_+$ convex bodies](https://hexagonmath.org/pdf/2611.00679v2#page=3), Theorem 1.4, preprint (2026).
4. N. Nadirashvili, V. Tkachev and S. Vlăduţ, [Non-classical solution to Hessian equation from Cartan isoparametric cubic](https://arxiv.org/abs/1111.0329), for earlier use of the Cartan cubic in elliptic equations.
5. D. Gilbarg and N. S. Trudinger, [Elliptic Partial Differential Equations of Second Order](https://link.springer.com/book/10.1007/978-3-642-61798-0), Chapters 6 and 9 (Schauder theory, maximum and interior Hölder estimates).
