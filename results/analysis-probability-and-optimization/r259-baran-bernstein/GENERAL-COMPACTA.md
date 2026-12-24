# Extremal derivatives on real compact sets: localization and the limit of regularity

Companion to the [convex-body Bernstein inequalities](PROOF.md).

## Statements

Let $K\subset\mathbb R^d$ be compact with nonempty interior. The unregularized polynomial extremal function and the derivative norm are
$$
V_K(z)=\sup_{\substack{\deg P\ge1\\\|P\|_K\le1}}
\frac{\log^+|P(z)|}{\deg P},\qquad
M_K(x,y)=\sup_{\substack{\deg p\ge1\\ \|p\|_K\le1,\ |p(x)|<1}}
\frac{|D_y p(x)|}{\deg p\sqrt{1-p(x)^2}},
$$
where $P$ may be complex, $p$ is real, $x\in\operatorname{int}K$ and $y\in\mathbb R^d$. Write $V_K^*$ for the upper semicontinuous regularization, and $G_K(x)$ for the closed convex hull of the vectors $\nabla p(x)/(\deg p\sqrt{1-p(x)^2})$ in the second supremum. Thus $M_K(x,\cdot)$ is the support function of $G_K(x)$. We use the equilibrium measure of total mass $(2\pi)^d$, the convention in the density formulas of Burns, Levenberg, Ma‘u and Révész [2, p. 2 and Proposition 4.4]. Explicitly, $dd^c=2\mathrm i\partial\bar\partial$ with ordinary Wirtinger derivatives; divide measure and density by $(2\pi)^d$ for probability normalization. For the polynomial definition of $V_K$, its identification with the plurisubharmonic extremal function and the measure normalization, see also [Ma‘u, pp. 1 and 15](https://arxiv.org/pdf/1908.07118#page=1).

**Theorem.**

1. If $K$ is $L$-regular, i.e. $V_K$ is continuous, then
   $$
   M_K(x,y)=\lim_{t\downarrow0}\frac{V_K(x+\mathrm i t y)}t. \tag{1}
   $$
   This common function is jointly continuous in $(x,y)$.
2. Without **any** regularity or convexity assumption the interior equilibrium measure satisfies
   $$
   (dd^c V_K^*)^d\big|_{\operatorname{int}K}
     =d!\operatorname{vol}_d(G_K(x))\,dx. \tag{2}
   $$
   For regular sets this is a continuous density; in general (2) is a measure identity.
3. For closures of arbitrary bounded connected open sets, $M_K$ need not be upper semicontinuous. With the unregularized $V_K$, even the lower normal derivative need not be upper semicontinuous. On general compacta pointwise equality (1) can fail at points where the limit exists.

Part 2 sharpens the general inequality of Baran [1, 3]. Part 3 gives a negative answer to the upper semicontinuity question for the polynomial metric in Levenberg's Problem 5 [4] and for the lower normal derivative defined using $V_K$, while Part 1 supplies a sufficient hypothesis. We do not assert that the directional limit exists for every irregular set. For convex bodies the companion proof gives more: an explicit extremizer up to a bounded loss of degree, at any prescribed value in $(-1,1)$.

## 1. Localization and continuity

Write $M=M_K$. Testing linear polynomials shows that $M(x,\cdot)$ is positive definite. The ordinary Bernstein–Szegő inequality on line segments gives $M(x,y)\le |y|/r$ whenever $\overline B(x,r)\subset K$. Thus the support function is a norm, locally uniformly Lipschitz in $y$. It is lower semicontinuous by the supremum defining it.

Suppose $K$ regular. Put
$$
\omega(s)=\sup_{\operatorname{dist}(z,K)\le s} V_K(z),
$$
using complex distance. Then $\omega(s)\to0$ as $s\downarrow0$. Fix $x\in\operatorname{int}K$ and choose $b>0$ so that
$$
L(u)=1-b\sum_{j=1}^d(u_j-x_j)^2\ \ge\ 1/2\qquad(u\in K).
$$
For $0<\alpha<1$ and integers $N\ge1/\alpha$ set $W_N=L^{\lceil\alpha N\rceil}$. Then $W_N(x)=1$, $\nabla W_N(x)=0$, $\deg W_N\le4\alpha N$. For any $U=B(x,\rho)$ with closure in $\operatorname{int}K$,
$$
0<W_N\le e^{-cN}\quad\text{on }K\setminus U,\qquad
c=-\alpha\log(1-b\rho^2)>0.
$$

For sufficiently small real $h$, $U+h\subset K$ and $\omega(|h|)<c$. Every real polynomial $p$ of degree $N$ and norm at most one on $K$ then gives a polynomial $Q(u)=W_N(u)p(u+h)$ of norm at most one: inside $U$ this is immediate, and outside use $|p(u+h)|\le e^{N\omega(|h|)}$. Since $Q$ preserves both the value and the derivative at the translated point, for $|p(x+h)|<1$ we get
$$
\frac{|D_y p(x+h)|}{N\sqrt{1-p(x+h)^2}}\le (1+4\alpha) M(x,y).
$$
The degree threshold costs nothing. For any smaller degree $p$, compose with Chebyshev polynomials $T_j$ of arbitrarily high degrees such that $|T_j(p(x+h))|<1$. Such $j$ exist by writing $p(x+h)=\cos\theta$ with $0<\theta<\pi$ and avoiding $j\theta\in\pi\mathbb Z$. The normalized derivative quotient is unchanged because $T_j(\cos\theta)=\cos(j\theta)$. Taking the supremum proves upper semicontinuity by letting $\alpha\downarrow0$, and the local Lipschitz bound in $y$ gives joint continuity.

## 2. Passing from one derivative to complex growth

For every compact $K$, the lower limit in (1) is at least $M(x,y)$. Indeed, take any admissible real $p$ with $D_y p(x)>0$ (negate it if needed). Write $\xi(w)=w+\sqrt{w^2-1}$, choosing the branch near $p(x)$ for which the square root is positive imaginary there. Then
$$
\log|\xi(p(x+\mathrm i t y))|
  = t\,\frac{D_y p(x)}{\sqrt{1-p(x)^2}}+O_p(t^2)>0
$$
for small positive $t$. Using $2 T_j(w)=\xi(w)^j+\xi(w)^{-j}$ and $j\to\infty$ gives $V_K(x+\mathrm i t y)\ge(\deg p)^{-1}\log|\xi(p(x+\mathrm i t y))|$, as required.

Now suppose $K$ regular, $|y|=1$, and fix $\alpha$ as before. Take $U$ small enough that $M(u,y)\le M(x,y)+\alpha$ on $U$. Use the above $b$ independent of $U,\alpha$. On $K$ one has
$$
|D_y W_N|/W_N\le C\alpha N
$$
with $C$ independent of $\alpha,U,N$. For every complex polynomial $Q$ and $u\in\operatorname{int}K$,
$$
|D_yQ(u)|\le(\deg Q)\,M(u,y)\|Q\|_K. \tag{3}
$$
In fact take the real part after a phase rotation making the derivative real and nonnegative. At any interior point where this real part attains $\pm\|Q\|_K$ its derivative vanishes; otherwise (3) follows from the definition.

For any complex polynomial $P$ of degree $N\ge1/\alpha$ with norm at most one, set
$$
E_j=\|W_N D_y^j P\|_K,\qquad
A=(1+4\alpha)(M(x,y)+\alpha)+C\alpha.
$$
On $U$, applying (3) to $W_ND_y^{j-1}P$ and subtracting the term differentiating $W_N$ gives
$$
|W_N D_y^j P|\le NA E_{j-1}\qquad(j\ge1).
$$
Take $r>0$ small enough that $\omega(r)<c/2$. On $K\setminus U$, Cauchy's estimate on the complex line in direction $y$ gives instead
$$
|W_N D_y^j P|\le j!\,r^{-j}e^{-cN/2}.
$$
Choose $0<\gamma<\min(1,rA)$. For $1\le j\le\gamma N$ the latter bound is at most $(NA)^j$. Since $E_0\le1$, induction gives $E_j\le(NA)^j$ for $0\le j\le\gamma N$.

As $W_N(x)=1$, Taylor expansion at $x$, with the high-order tail bounded by Cauchy's estimate there, yields for $0<t<r$
$$
|P(x+\mathrm i t y)|
\le e^{ANt}+e^{N\omega(r)}\sum_{j>\gamma N}(t/r)^j.
$$
For all sufficiently small $t>0$ the last term is exponentially small in $N$, since $\omega(r)+\gamma\log(t/r)<0$. Apply this bound to arbitrarily high powers of each fixed nonconstant polynomial of norm at most one, and take roots. This gives $V_K(x+\mathrm i t y)\le At$. Letting $\alpha\downarrow0$ proves (1); homogeneity gives general $y$.

## 3. Equilibrium density

For regular $K$, apply the density theorem of Baran in the form [2, Proposition 4.4] to $u=V_K$ on a small complex ball whose real slice is contained in $\operatorname{int}K$. We check all hypotheses. The nonnegative plurisubharmonic $u$ vanishes precisely on the real slice: to see positivity at a nonreal point, use a coordinate with nonzero imaginary part and Chebyshev polynomials on an interval containing that coordinate projection of $K$. Its Monge–Ampère measure is supported on $K$ by the standard extremal-function theorem [2, §1], and is absolutely continuous on the real slice by Baran's theorem [1, 3]. The normal derivative is a jointly continuous norm by (1). The polar of the unit ball of this norm is $G_K(x)$, since it has this norm as its support function. Proposition 4.4 now gives (2) with continuous density.

For arbitrary $K$, set
$$
K_j=K+j^{-1}\overline B_{\mathbb R^d}(0,1).
$$
These are regular. Indeed every point of $K_j$ belongs to a translate, contained in $K_j$, of the fixed real ball of radius $1/j$. By regularity of that ball and translation invariance, $\omega_j(s)=\sup_{\operatorname{dist}(z,K_j)\le s} V_{K_j}(z)\to0$ as $s\downarrow0$, for each fixed $j$. For clarity, this estimate implies continuity everywhere: translating each polynomial by a complex vector $v$ and dividing by $\exp(\deg P\,\omega_j(|v|))$ gives
$$
|V_{K_j}(z+v)-V_{K_j}(z)|\le \omega_j(|v|).
$$

Since $\|P\|_{K_j}\downarrow\|P\|_K$ for each polynomial, we have $V_{K_j}\uparrow V_K$ pointwise. This sequence is locally uniformly bounded by the extremal function of a fixed interior ball. Moreover $V_K=V_K^*$ almost everywhere for complex Lebesgue measure. Indeed the submean inequality for balls passes to $V_K$; taking an upper limit of center points leaves the right hand side unchanged by continuity of translated ball averages. Letting the radius tend to zero gives $V_K^*\le V_K$ at each Lebesgue point of $V_K$. The locally bounded $V_K^*$ is plurisubharmonic by the extremal-function theorem. Hence Bedford–Taylor monotone convergence [5, Theorem 2.3] gives weak convergence of $(dd^c V_{K_j})^d$ to $(dd^c V_K^*)^d$.

For each $x\in\operatorname{int}K$, the bodies $G_{K_j}(x)$ increase and the closure of their union equals $G_K(x)$. Indeed, given any admissible $p$ on $K$, normalize it on $K_j$ by dividing by $\max(1,\|p\|_{K_j})$; the resulting gradient vectors in the definition converge to the desired one. Volumes thus increase to $\operatorname{vol}_d(G_K(x))$ since the boundary of a convex body has measure zero. Testing first against nonnegative continuous functions compactly supported in small complex balls whose real slices lie in $\operatorname{int}K$, use (2) on $K_j$ and monotone convergence of the densities. The weak limit on those balls is therefore given by that density on the real slice and has no mass off it. This proves (2) on $K$.

## 4. A domain closure without upper semicontinuity

In the plane use coordinates $(s,z)$. For $j\ge1$ put
$$
a_j=2^{-j},\qquad \varepsilon_j=2^{-3j-12},\qquad r_j=\exp(-4/\varepsilon_j).
$$
Take the connected open domain
$$
\Omega=(-1,1)^2\ \cup\ \bigcup_{j\ge1}(-2,2)\times(a_j-r_j,a_j+r_j),
\qquad K=\overline\Omega.
$$
Since $[-2,2]\times\{0\}\subset K$, univariate Bernstein gives $M_K((0,0),e_1)\le1/2$. In contrast we claim
$$
M_K((0,h),e_1)>4/5\qquad(-1/4<h<0). \tag{4}
$$
The idea is to damp $T_N(s)$ on the thin strips at a cost much smaller than $N$ in vertical degree, peaking at height $h$.

Fix such $h$. Set $a_0=0$, $\varepsilon_0=h^2/4096$, $r_0=\exp(-4/\varepsilon_0)$. Choose $J$ with $2a_{J+1}\le r_0$; then the strip $|z|\le r_0$ covers the remaining heights with $j>J$ and the limiting segment. For $0\le j\le J$ put $b_j=a_j-h>0$. For a sufficiently large odd $N$, let
$$
m_j=\lceil N\varepsilon_j\rceil,\qquad m=\lceil N/20\rceil,\qquad
v=\frac1m\sum_{j=0}^J\frac{m_j}{b_j}.
$$
As $b_j<1$ and $\sum_{j=0}^J \varepsilon_j/b_j^2\le2/4096$, taking $N$ large after fixing $h,J$ gives
$$
\sum m_j\le\sum m_j/b_j^2\le N/1024,\qquad 0<v\le20/1024.
$$
Define, with $w=z-h$,
$$
Q(z)=(1+vw-w^2/4)^m\prod_{j=0}^J (1-w/b_j)^{m_j}.
$$
The quadratic is positive for $|z|\le1$ real. By $\log|1-u|\le-u+u^2/2$ for real $u$ (apply $\log r\le r-1$ to $r=(1-u)^2$), we obtain
$$
\log|Q(z)|\le \left(-m/4+\tfrac12\sum m_j/b_j^2\right)w^2\le0
\qquad(-1\le z\le1).
$$
Here the linear terms cancel, so the bound is sharp at $z=h$.

On $|z-a_j|\le r_j$ omit the $j$-th linear factor from the preceding log estimate. The remaining product is at most $\exp(m_jw/b_j)\le e^{2m_j}$ since $r_j\le b_j$. Inserting the omitted factor gives
$$
|Q(z)|\le\big(e^2r_j/b_j\big)^{m_j}\le e^{-3N},
$$
using $\varepsilon_j(2+\log(1/b_j))\le1$, immediate from $b_j\ge a_j$ for $j\ge1$ and $b_0=|h|$ for $j=0$.

Consequently $p(s,z)=T_N(s)Q(z)$ has norm at most one on $K$: use $|T_N(s)|\le1$ on $[-1,1]$ and $|T_N(s)|\le(2+\sqrt3)^N$ on $[-2,2]$. It vanishes at $(0,h)$, has horizontal derivative of magnitude $N$ there and has degree $N+2m+\sum m_j<5N/4$ for large $N$. This proves (4).

The same jump occurs for the lower normal derivative with the unregularized $V_K$. At $(0,h)$ it is at least $M_K((0,h),e_1)$ by §2. At the origin, restriction to the horizontal segment gives $V_K(\mathrm i t e_1)\le\operatorname{arsinh}(t/2)$. Here and below we use the elementary interval estimate: for $P$ of degree $k$ bounded by one on $[-1,1]$, the polynomial $\zeta^kP((\zeta+\zeta^{-1})/2)$ is bounded by one in the unit disk, so $|P(\mathrm i t)|\le\exp(k\operatorname{arsinh}t)$ for $t>0$.

## 5. Failure of pointwise equality on a compactum

Take $K=\overline B_{\mathbb R^2}(0,1)\cup([-2,2]\times\{0\})$ and $y=(1,1/4)$. By the norm property and the two coordinate segments, $M_K(0,y)\le1/2+1/4$. Yet
$$
V_K(\mathrm i t y)=\operatorname{arsinh}(t|y|)\qquad(t>0).
$$
Indeed, the disk gives the upper bound by restricting to the line through $y$. For the reverse bound the polynomials $z_2 T_j((y\cdot z)/|y|)$ have norm at most one on $K$ and vanish on the extra segment. Their logarithmic growth at $\mathrm i t y$ divided by $j+1$ tends to the right hand side. Thus the directional limit exists and equals $|y|>1$. The argument works also with $V_K^*$ since the upper bound comes from the regular disk.

## References

1. M. Baran, [Complex equilibrium measure and Bernstein type theorems for compact sets in $\mathbb R^n$](https://doi.org/10.2307/2160906), *Proc. Amer. Math. Soc.* **123** (1995), 485–494.
2. D. Burns, N. Levenberg, S. Ma‘u and Sz. Révész, [Monge-Ampère measures for convex bodies and Bernstein-Markov type inequalities](https://arxiv.org/pdf/0705.1095v1), *Trans. Amer. Math. Soc.* **362** (2010), 6325–6340. See §1 and Proposition 4.4.
3. Sz. Gy. Révész, [A comparative analysis of Bernstein type estimates for the derivative of multivariate polynomials](https://www.renyi.hu/~revesz/comparfin.pdf#page=8), Theorem 7, for Baran's general inequality.
4. N. Levenberg, [Questions on multivariate polynomials, distances and pseudo-metrics](https://www.renyi.hu/~revesz/OpenProblems.pdf#page=4), Problems 4–5 and 8–9, in the open problems of the Bonami–Révész–Saffari working group, June 2007.
5. S. Kołodziej, [The complex Monge-Ampère equation and methods of pluripotential theory](https://www.renyi.hu/~revesz/sspt4/kolodziejtalk.pdf#page=7), Theorems 2.1 and 2.3, for the precise increasing-sequence convergence theorem.
