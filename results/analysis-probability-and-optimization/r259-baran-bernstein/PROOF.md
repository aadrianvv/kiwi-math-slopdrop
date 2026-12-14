# Sharp pointwise Bernstein inequalities on arbitrary convex bodies

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r259.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

The main theorem concerns the pointwise Bernstein constant, not a global distance. The [companion](GENERAL-COMPACTA.md) proves a measure identity for arbitrary real compact sets with interior and distinguishes regularity from convexity.

## The problem

Let $K\subset\mathbb R^d$ be a compact convex body with nonempty interior. Fix an interior point $x$ and $0\ne y\in\mathbb R^d$. For real polynomials let

$$
\delta_M(x,y)=\sup_{\substack{\|p\|_K\le1,\ \deg p\ge1\\ |p(x)|<1}}
\frac{|D_y p(x)|}{\deg p\,\sqrt{1-p(x)^2}}.
$$

Write $b_*(x,y)$ for the supremum of $b>0$ such that some $a\in\mathbb R^d$ gives an ellipse (possibly degenerate)

$$
x+(\cos t-1)a+b\sin t\,y\ \in K\qquad (t\in\mathbb R).
$$

For the Siciak–Zaharjuta extremal function $V_K$, set

$$
\delta_B(x,y)=\lim_{t\downarrow0}\frac{V_K(x+\mathrm i t y)}{t}.
$$

Burns, Levenberg, Ma‘u and Révész [2, Theorem 4.1] established $\delta_B=1/b_*$. Their final remark identifies the missing equality $\delta_M=\delta_B$ as Baran's conjecture, and discusses a reduction in dimension two. Révész [3, Conjectures 1 and 3] gives the equilibrium-density and directional formulations. This proof addresses **convex bodies** without symmetry or smoothness assumptions. In the notation of [Levenberg's 2007 Problems 8–9](https://www.renyi.hu/~revesz/OpenProblems.pdf#page=5), the simplex and every convex body have $\delta_M=\delta_B$. The optimal ellipse formula of [2] alone does not give the lower bound for actual polynomials.

**Theorem.** For every such $K,x,y$,

$$
\delta_M(x,y)=\delta_B(x,y)=\frac{1}{b_*(x,y)}.
$$

In fact there exists a positive integer $c=c(K,x,y)$ such that for every $n>c$ and every $\alpha\in(-1,1)$,

$$
(n-c)\,\delta_B(x,y)\sqrt{1-\alpha^2}
\ \le\
\max_{\substack{p\in\mathbb R[z_1,\ldots,z_d],\ \deg p\le n\\
\|p\|_K\le1,\ p(x)=\alpha}} |D_y p(x)|
\ \le\
n\,\delta_B(x,y)\sqrt{1-\alpha^2}. \tag{1}
$$

The upper bound follows from the classical Bernstein–Szegő inequality applied to the restriction of $p$ to the ellipse. The point is to recover this bound up to a fixed loss in degree. We do so by finding an affine map into a simplex that preserves the optimal ellipse bound in the chosen direction. On the simplex we take square roots of the coordinates, construct a trigonometric extremizer on a great circle of the sphere, and enforce invariance under sign changes using a polynomial partition of unity.

## 1. A dual formula for the best ellipse

Define

$$
U=\{u\in\mathbb R^d:1+u\cdot(z-x)\ge0\text{ for every }z\in K\}.
$$

It is a compact convex set containing $0$ in its interior, by the inner and outer ball bounds for $K$ about $x$. By separation, $K$ is the intersection of the indicated half-spaces. Let

$$
\mathcal C=\operatorname{conv}\{(u,(u\cdot y)^2):u\in U\},\qquad
q=\max\{r:(0,r)\in\mathcal C\}.
$$

The convex hull is compact and $q>0$ by using small opposite multiples of $y$. A supporting hyperplane at $(0,q)$ has an outward normal $(h,\beta)$ with $\beta\ge0$, since $(0,0)\in\mathcal C$. We cannot have $\beta=0$ since $0$ is interior to the projection $U$. Normalize to $\beta=1$, obtaining

$$
(u\cdot y)^2+h\cdot u\le q\quad (u\in U). \tag{2}
$$

Choose a finite convex representation of $(0,q)$, with $w_j>0$, $u_j\in U$, $1\le j\le r$. Thus

$$
\sum_j w_j=1,\qquad \sum_j w_j u_j=0,\qquad
\sum_j w_j(u_j\cdot y)^2=q. \tag{3}
$$

The points in this representation lie in the supporting hyperplane, so $r\le d+1$ suffices by Carathéodory's theorem.

The ellipse condition is equivalent to

$$
1-u\cdot a\ \ge\ \sqrt{(u\cdot a)^2+b^2(u\cdot y)^2}\qquad (u\in U),
$$

or, equivalently,

$$
2u\cdot a+b^2(u\cdot y)^2\le1. \tag{4}
$$

Indeed (4) already forces $u\cdot a\le 1/2$. Averaging (4) by (3) gives $b^2q\le1$. Conversely, (2) gives (4) for $a=h/(2q)$ and $b=1/\sqrt q$. We have proved $1/b_*=\sqrt q$.

## 2. A simplex and its square-root lift

Map $K$ into the probability simplex in $\mathbb R^r$ by the affine functions

$$
\lambda_j(z)=w_j(1+u_j\cdot(z-x)).
$$

These are nonnegative on $K$ and sum to one by (3). Near $x$ they are strictly positive. Set $X(z)=(\sqrt{\lambda_j(z)})_{j=1}^r\in S^{r-1}$. At $x$ we have

$$
A=X(x)=(\sqrt{w_j})_j,\qquad
B=D_y X(x)=\left(\tfrac12\sqrt{w_j}\,u_j\cdot y\right)_j,\qquad
A\cdot B=0,\quad |B|=\sqrt q/2.
$$

Put $v=B/|B|$. Every polynomial $F$ of degree at most $2n$ invariant under coordinate sign changes is a polynomial of degree at most $n$ in the squared coordinates. Thus $p(z)=F(X(z))$ on $K$ is the restriction of a polynomial in $z$ of degree at most $n$. We need only construct such an invariant $F$ bounded by one on the sphere and with nearly maximal slope in direction $v$ at $A$.

## 3. Imposing the sign symmetries at fixed cost

For each $j$ choose an integer $k_j\ge 1/(2A_j^2)$ and set $\mu_j=((2k_j+1)A_j^2)^{-1}<1$. The odd polynomial

$$
\phi_j(t)=\frac{t(1-\mu_j t^2)^{k_j}}{A_j(1-\mu_j A_j^2)^{k_j}}
$$

satisfies $|\phi_j|\le1$ on $[-1,1]$, $\phi_j(\pm A_j)=\pm1$ and $\phi_j'(\pm A_j)=0$. Indeed on the positive half-interval its derivative has the sign of $1-t^2/A_j^2$.

For $\sigma\in\{-1,1\}^r$ write $\sigma X=(\sigma_j X_j)_j$ and let

$$
W_\sigma(X)=\prod_j\frac{1+\sigma_j\phi_j(X_j)}2.
$$

On the entire cube these weights are nonnegative and sum to one. At $A$ only the all-positive weight is nonzero, and all their first derivatives vanish there. They are permuted by sign changes: $W_\sigma(\tau X)=W_{\sigma\tau}(X)$.

Set $c=\lceil \tfrac12\sum_j (2k_j+1)\rceil$, $m=2(n-c)$, and choose $\psi$ with $\sin\psi=\alpha$ and $\cos\psi=\sqrt{1-\alpha^2}$. The real polynomial

$$
H(X)=\Im\left[e^{\mathrm i\psi}
(A\cdot X+\mathrm i\,v\cdot X)^m\right]
$$

is bounded by one on the sphere since $A,v$ are orthonormal. Along $X=A\cos t+v\sin t$ it equals $\sin(\psi+mt)$. Finally put

$$
F(X)=\sum_{\sigma\in\{-1,1\}^r} W_\sigma(X)\,H(\sigma X).
$$

This polynomial is invariant under every sign change and has degree at most $2c+m=2n$. It is a convex combination on the sphere, so $\|F\|_{S^{r-1}}\le1$. Its value and first derivatives at $A$ agree with those of $H$, by the cardinal and stationarity properties of the weights. The resulting polynomial $p$ of Section 2 satisfies

$$
p(x)=\alpha,\qquad
D_y p(x)=D_B F(A)=|B|\,m\cos\psi
=(n-c)\sqrt q\,\sqrt{1-\alpha^2}.
$$

This proves the lower bound in (1). In particular, taking $\alpha=0$ and letting $n\to\infty$ yields $\delta_M=\sqrt q=1/b_*=\delta_B$, as claimed. $\square$

## 4. Equilibrium density and normalized gradients

Let $G_K(x)$ be the closed convex hull of

$$
\frac{\nabla p(x)}{\deg p\sqrt{1-p(x)^2}},
\qquad \|p\|_K\le1,\quad \deg p\ge1,\quad |p(x)|<1.
$$

Equivalently one can take $\|p\|_K=1$: rescaling to norm one can only lengthen a nonzero vector on the same ray, and the set is symmetric. Even the closed convex hull using only $p(x)=0$ gives the same set. Indeed its support function is $\delta_B(x,\cdot)$ by the $\alpha=0$ construction and the upper bound. This identifies $G_K(x)$ with the polar of the unit ball of $\delta_B(x,\cdot)$. Use the equilibrium measure of total mass $(2\pi)^d$ as on [2, p. 2] and in [2, Corollary 4.5]. Explicitly we take $dd^c=2\mathrm i\partial\bar\partial$ with standard Wirtinger derivatives. By that corollary its continuous interior density $\lambda_K$ consequently satisfies

$$
\lambda_K(x)=d!\operatorname{vol}_d(G_K(x)).
$$

For the equilibrium probability measure divide the right side by $(2\pi)^d$. The displayed formula is the convex-body version of the equilibrium-density conjecture in [3, Conjecture 1]. The directional and density statements are consequences of the same proof.

## 5. Direct verification of the extremal-function identity

The known equality $\delta_B=1/b_*$ from [2] also follows quickly from the construction above. Write $V_K(z)=\sup (\deg P)^{-1}\log^+|P(z)|$ over nonconstant complex polynomials of norm at most one on $K$.

For the upper bound, shrink a maximizing ellipse toward $x$ by a factor $0<\rho<1$. The resulting real ellipse stays a positive distance inside $K$ by convexity and an inner ball at $x$. Put $u=\operatorname{arsinh}(t/(\rho b_*))$. Translate the shrunk ellipse by the real vector $-\rho a(\cosh u-1)$. For small positive $t$ it remains in $K$ and its complex parametrization at angle $\mathrm i u$ now equals $x+\mathrm i t y$. Restricting $P$ of degree $k$ to this ellipse gives a Laurent polynomial in $\zeta=e^{\mathrm i\theta}$ with powers in $[-k,k]$, bounded by one on $|\zeta|=1$. Multiplication by $\zeta^k$ and the maximum principle give $|P(x+\mathrm i t y)|\le e^{ku}$. Thus the upper derivative is at most $1/(\rho b_*)$, and we let $\rho\uparrow1$.

For the lower bound, fix one of our real polynomials $p$ for $\alpha=0$, so $D_y p(x)>0$. The compositions $T_j(p)$ with the Chebyshev polynomials have norm at most one on $K$. Write $\xi(w)=w+\sqrt{w^2-1}$, using the branch near $0$ with $\xi(0)=\mathrm i$. For $w=p(x+\mathrm i t y)$ we have $\log|\xi(w)|=t D_y p(x)+O_p(t^2)>0$ for small $t>0$. From $2T_j(w)=\xi(w)^j+\xi(w)^{-j}$ and $j\to\infty$ we get $V_K(x+\mathrm i t y)\ge(\deg p)^{-1}\log|\xi(w)|$. First let $t\downarrow0$ and then let the degrees in our construction grow. The lower derivative is at least $\sqrt q=1/b_*$, as required.

## References and scope

1. M. Baran, [Complex equilibrium measure and Bernstein type theorems for compact sets in $\mathbb R^n$](https://doi.org/10.2307/2160906), *Proc. Amer. Math. Soc.* **123** (1995), 485–494.
2. D. Burns, N. Levenberg, S. Ma‘u and Sz. Révész, [Monge-Ampère measures for convex bodies and Bernstein-Markov type inequalities](https://arxiv.org/pdf/0705.1095v1), *Trans. Amer. Math. Soc.* **362** (2010), 6325–6340. See §3 for the derivative metric, Theorem 4.1 and Corollary 4.5 for the previously known identities, and the final remark on p. 21 of the preprint for the conjecture.
3. Sz. Gy. Révész, [Conjectures and results on the multivariate Bernstein inequality on convex bodies](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/28-Revesz.pdf), *Constructive Theory of Functions, Sozopol 2010*, especially Conjecture 1 on p. 326 and Conjecture 3 on p. 347.
4. S. Ma‘u, [Extremal functions for real convex bodies: simplices, strips, and ellipses](https://arxiv.org/abs/1908.07118), Theorem 12.4. This earlier work expresses a polytope's pluripotential extremal function using supporting simplices and strips. The lower bound (1) instead requires actual bounded real polynomials with large directional derivative at the specified point.
