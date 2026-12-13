# Uniqueness and stability for maximal inner affine surface area in three dimensions

Research draft, 13 December 2026. Proposed proof, not independently certified.

## 1. Statement

For a compact convex body $C\subset\mathbb R^3$ with nonempty interior, write
$$
\Omega(L)=\int_{\partial L}\kappa_L(x)^{1/4}\,d\mathcal H^2(x),\qquad
A(C)=\max_{L\subseteq C}\Omega(L),
$$
using generalized Gauss curvature and compact convex subsets. Set $\Omega=0$ on lower-dimensional sets. This is the ordinary inner affine surface area, with no center constraint.

**Theorem.** There is exactly one maximizing body $L_C$. Moreover, for a constant $c(C)>0$, every nonempty compact convex $L\subseteq C$ satisfies
$$
\boxed{\displaystyle
A(C)-\Omega(L)\ \ge\ c(C)\,d_H(L,L_C)^8.}
\tag{1}
$$
For convex bodies $C_0,C_1$ and $0\le t\le1$,
$$
\boxed{\displaystyle
A((1-t)C_0+tC_1)^{2/3}
\ge (1-t)A(C_0)^{2/3}+tA(C_1)^{2/3}.}
\tag{2}
$$

The planar uniqueness theorem is due to Bárány. For the higher-dimensional variational problem see [Sheng, Trudinger and Wang, *Enclosed convex hypersurfaces with maximal affine area*](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf) on regularity, [Schneider, *Affine surface area and convex bodies of elliptic type*](https://home.mathematik.uni-freiburg.de/rschnei/Aff.surf.ell.type.pdf) on the elliptic-type case, and [Giladi, Huang, Schütt and Werner, *Constrained convex bodies with extremal affine surface areas*](https://arxiv.org/abs/1908.07897) on existence and estimates. Our argument imposes no boundary regularity and no special shape of container. It uses no lattice asymptotic as input.

The operation here is **not** ordinary Minkowski addition of the candidate bodies. We match parallel sections at equal relative heights and interpolate those sections. In dimension three the affine area integrand in this representation is a concave weighted geometric mean.

## 2. Interpolating matched sections

Fix a unit vector $e$. For a body $K$ write
$$
a_K=\min_{x\in K} e\cdot x,\qquad
H_K=\max_{x\in K} e\cdot x-a_K,\qquad
s_K(x)=\frac{e\cdot x-a_K}{H_K}.
$$
Given two bodies $K_0,K_1$, define
$$
M_e(t)=\{(1-t)x_0+t x_1:x_i\in K_i,\ s_{K_0}(x_0)=s_{K_1}(x_1)\}.
$$
It is compact and convex as the image of a compact convex set of pairs. It has nonempty interior by taking a common relative height in $(0,1)$, where both sections contain interior points. It lies in $(1-t)K_0+tK_1$, with $H_{M_e(t)}=(1-t)H_{K_0}+tH_{K_1}$.

**Matched-section inequality.**
$$
\frac{\Omega(M_e(t))}{\sqrt{H_{M_e(t)}}}
\ge (1-t)\frac{\Omega(K_0)}{\sqrt{H_{K_0}}}
       +t\frac{\Omega(K_1)}{\sqrt{H_{K_1}}}.
\tag{3}
$$

First take bodies with smooth boundary and strictly positive principal curvatures. Choose the last coordinate along $e$. For $K$ let $h(s,\theta)$ be the support function of its horizontal section in the horizontal plane at height $a_K+sH_K$, in direction $u=(\cos\theta,\sin\theta)$. Write $u'=(-\sin\theta,\cos\theta)$, $H=H_K$ and $D=h+h_{\theta\theta}$. For $0<s<1$ these sections are transverse to the boundary, smooth and strictly positively curved, so $D>0$ and the support parametrization depends smoothly on $(s,\theta)$. Indeed the horizontal projection of the surface normal is nonzero away from the top and bottom; the planar normal angle along a section has nonzero derivative with respect to arclength. The parametrization is
$$
X(s,\theta)=(h u+h_\theta u',\ a_K+sH).
$$
Here $X_\theta=(D u',0)$, $X_s=(h_s u+h_{s\theta}u',H)$, and the outward unit normal is $(H u,-h_s)/\sqrt{H^2+h_s^2}$. The area element is $D\sqrt{H^2+h_s^2}\,d\theta\,ds$, and the second fundamental form, with positive sign on convex surfaces, is diagonal in the order $\theta,s$, with entries $HD/\sqrt{H^2+h_s^2}$ and $-H h_{ss}/\sqrt{H^2+h_s^2}$. It follows that
$$
\kappa=\frac{H^2(-h_{ss})}{D(H^2+h_s^2)^2},\qquad
\frac{\Omega(K)}{\sqrt H}
=\int_0^1\int_0^{2\pi} D^{3/4}(-h_{ss})^{1/4}\,d\theta\,ds.
\tag{4}
$$
The top and bottom are singletons and have zero surface area.

The matched body's sections have support function $(1-t)h_0+t h_1$. They give the same parametrization on the entire open height range, with $D>0$ and $-h_{ss}>0$, and the extreme sections are again singletons. Both factors in the integrand of (4) before taking powers interpolate linearly. The function $(x,y)\mapsto x^{3/4}y^{1/4}$ is concave on the nonnegative quadrant; integrating gives (3).

### Passage to arbitrary convex bodies

We give details because Hausdorff convergence alone does not give continuity of $\Omega$. We use upper semicontinuity of affine surface area and the standard equivalent support representation
$$
\Omega(K)=\int_{\mathbb S^2}
 \det\big(D^2 h_K(u)|_{u^\perp}\big)^{3/4}\,du,
\tag{5}
$$
where $h_K$ is homogeneous of degree one on $\mathbb R^3$ and the Hessian is taken at Alexandrov twice-differentiability points, almost everywhere on the sphere. See [Zhao, *On $L_p$ affine surface area and curvature measures*, (1.4) and the equivalence discussion in §1](https://arxiv.org/pdf/1509.05485#page=2) and [the generalized curvature formula in §2](https://arxiv.org/pdf/1509.05485#page=7). Upper semicontinuity also extends to lower-dimensional limits with the zero convention, by the affine isoperimetric inequality and volume continuity. Thus the positive maximum in §1 exists by compactness, since an interior ball has positive affine area.

Every $K$ admits smooth positive-curvature approximants $K_\epsilon\to K$ with $\Omega(K_\epsilon)\to\Omega(K)$. To see this take a random $3\times 3$ matrix $B$ with a smooth compactly supported radial probability density in the nine entries and set
$$
h_\epsilon(x)=\mathbb E\,h_K((I+\epsilon B)x)+\epsilon |x|.
$$
It is a support function by sublinearity and homogeneity and converges uniformly on the sphere to $h_K$. By orthogonal invariance the first term is $\int h_K(x+\epsilon |x|z)\rho(z)\,dz$, with a fixed smooth compactly supported probability density $\rho$, the marginal law of the first column. It is smooth off zero, and the added term gives a positive definite tangent Hessian. Thus these are support functions of smooth bodies with positive principal curvatures (the inverse normal parametrization is $\nabla h_\epsilon$).

At a point $u$ of second-order expansion substitute the quadratic Taylor polynomial of $h_K$ at $u$ and the remainder into the first term. The integral operator on the polynomial has Hessian tending to the polynomial Hessian, directly from the random linear map formula. For the remainder, write the kernel as
$$
(\epsilon |x|)^{-3}\rho\big((y-x)/(\epsilon |x|)\big).
$$
At $x=u$ its second $x$-derivatives have $L^1(dy)$ norm $O(\epsilon^{-2})$, by the chain rule on $|y-u|\le C\epsilon$. The remainder there is uniformly $o(\epsilon^2)$. Thus $D^2h_\epsilon(u)\to D^2h_K(u)$. Fatou applied to (5) gives the lower limit inequality, and upper semicontinuity gives convergence.

Matched interpolation is Hausdorff continuous for full-dimensional inputs at fixed axis. For the outer inclusion, take limits of representing pairs, using convergence of extrema and positive limiting widths. Conversely a pair at common relative height $s\in(0,1)$ can be approximated by points of the approximating bodies and adjusted to relative height exactly $s$ by blending, with weight tending to zero, toward a top or bottom point in each body as necessary. Pairs at extreme heights are limits of interior-height pairs by blending both entries toward a fixed pair at common height $1/2$. Compactness then gives the claimed convergence. Apply (3) to the smooth approximants and use upper semicontinuity on the left and convergence of their affine areas on the right. This proves (3) in general.

## 3. Width rigidity and uniqueness

Take two maximizers $K_0,K_1\subseteq C$. Their matched midpoint lies in $C$. Writing $H_i=H_{K_i}$, (3) implies
$$
1\ge \sqrt{\frac{H_0+H_1}{2}}\,
            \frac{H_0^{-1/2}+H_1^{-1/2}}2\ge1 .
\tag{6}
$$
The second inequality is strict unless $H_0=H_1$ by strict convexity. Thus all maximizers have exactly the same widths in **every** direction, and every matched midpoint is a maximizer.

Fix the matching axis $e$. The matched midpoint $M_e(1/2)$ lies in the ordinary Minkowski midpoint $P=(K_0+K_1)/2$. The widths of $P$ are the averages of those of $K_0,K_1$, hence equal in every direction to the widths of $M_e(1/2)$. Inclusion and equality of widths force equality of sets: both opposite support deficits are nonnegative and their sum is zero. Thus
$$
M_e(1/2)=P\qquad\text{for every }e .
$$

Choose a single direction $v$ where both $K_i$ have unique supporting points $x_i$, possible by almost-everywhere differentiability of the support functions. Any representation of the supporting point of $P$ in direction $v$ as a midpoint must use these same two points. They therefore have matching relative heights for **every** choice of $e$. Since their bodies have equal widths, this gives
$$
e\cdot(x_1-x_0)=\min_{K_1} e\cdot x-\min_{K_0} e\cdot x\qquad\text{for every unit }e.
$$
Hence $K_1=K_0+(x_1-x_0)$.

Finally $\Omega(K+[0,z])=\Omega(K)$ for any vector $z$: the extra support term $\max(0,u\cdot z)$ is linear off a null set of directions for $z\ne0$, so (5) is unchanged. If distinct translates were maximizers, their convex hull would be this segment sum, still in $C$ and still maximizing, with greater width along the translation. This contradicts (6).

To get (2), apply (3) to the two maximizing bodies of $C_0,C_1$. For positive $H_i$ and $A_i=A(C_i)$, Hölder gives
$$
\left(\sum_i t_i A_i^{2/3}\right)^{3/2}
\le \left(\sum_i t_i H_i\right)^{1/2}
        \sum_i t_i A_i H_i^{-1/2},
\qquad t_0=1-t,\quad t_1=t .
$$
The right side is bounded above by the affine area of the matched interpolation, proving the claim.

## 4. Stability

Write $K=L_C$, $A=A(C)$ and $\delta=1-\Omega(L)/A$. All constants below may depend on $C$. By uniqueness and bounded diameter we need only consider $0<\delta<1/2$. In particular $L$ has nonempty interior.

**Widths.** In any direction let $r=H_L/H_K$. Applying (3) to the pair $K,L$ and bounding the matched midpoint area by $A$ gives
$$
1\ge \sqrt{(1+r)/2}\,\frac{1+(1-\delta)r^{-1/2}}2 .
$$
This first confines $r$ to a fixed compact subinterval of $(0,\infty)$. On that interval the right side at $\delta=0$ exceeds $1$ by at least $c(r-1)^2$, by (6) and its strictly positive second derivative at $r=1$. The change due to $\delta$ is $O(\delta)$. Hence the widths of $K,L$ differ uniformly by $O(\sqrt\delta)$.

For every matching axis $e$ the matched midpoint $M_e$ has affine area at least $(1-\delta)A$ by (3), (6). The same width estimate applies to it. Its inclusion in $P=(K+L)/2$ now shows
$$
d_H(M_e,P)\le C_1\sqrt\delta
\tag{7}
$$
uniformly in $e$, since a support deficit is bounded by the corresponding width deficit.

**A common small cap.** Put $t=\delta^{1/4}$. There is a vector $v$ with $1\le |v|\le2$ such that in both $X=K,L$, the caps
$$
\{x\in X:h_X(v)-v\cdot x\le D t^2\}
$$
have diameter $O_D(t)$ for any fixed $D$. Indeed for the three coordinate directions $e_j$, the nonnegative differences
$$
h_X(v+t e_j)+h_X(v-t e_j)-2h_X(v)
$$
each have integral $O(t^2)$ over $[-2,2]^3$. Integrate first in the $j$-th coordinate: translating the interval leaves just the differences of two pairs of endpoint strips of length $t$, each controlled by $t$ times the common Lipschitz bound for $h_X$. Thus at some $v$ in the indicated annulus the sum of all six differences is $O(t^2)$. For a point $x$ in the cap, the support inequalities at $v\pm t e_j$ confine $x_j$ to an interval of length at most the corresponding difference divided by $t$, plus $2Dt$. This proves the diameter claim.

Fix support points $x\in K,y\in L$ at this same $v$. For any matching axis $e$, choose a supporting point of $M_e$ at $v$, represented by a matched pair $x_e,y_e$. By (7) the sum of their two support deficits at $v$ is at most $2|v|C_1t^2$. Therefore $x_e=x+O(t)$ and $y_e=y+O(t)$ uniformly in $e$. Their relative heights match and their widths differ by $O(t^2)$, so
$$
\min_L e\cdot z-\min_K e\cdot z=e\cdot(y-x)+O(t)
\qquad\text{uniformly in }e .
$$
With $z_0=y-x$ this is $d_H(L,K+z_0)=O(t)$.

**Removing the translation.** We have $K+[0,z_0]\subseteq C+C_2 t B$ where $B$ is the unit ball. Fix $x_*\in C$ with $x_*+r_* B\subseteq C$ for $r_*>0$. Contract the segment sum about $x_*$ by factor $\lambda=(1+C_2 t/r_*)^{-1}$; the result lies in $C$ by convexity. Its area is $\lambda^{3/2}A$ by (5) and the extrusion identity of §3. Hence its deficit is $O(t)$. The width estimate along $z_0$ when nonzero gives
$$
\lambda(H_K+|z_0|)\le H_K+O(\sqrt t),
$$
so $|z_0|=O(\sqrt t)$. Consequently $d_H(L,K)=O(\delta^{1/8})$, equivalent to (1).

## 5. Limit-shape consequence and scope

Combined with the concentration theorem in [*Affine-area asymptotics for convex lattice polytopes*](PROOF.md), this settles [Bárány–Bureaux–Lund, Question 1](https://arxiv.org/pdf/1610.06400#page=17) in ambient dimension three. The uniformly chosen $n^{-1}\mathbb Z^3$-lattice polytope in any fixed convex body $C$ converges in Hausdorff probability to $L_C$; for each fixed $\epsilon>0$ the exceptional proportion is at most $\exp(-c(C,\epsilon)n^{3/2})$ for large $n$. Lower-dimensional lattice polytopes, if included, are negligible: they are in a hyperplane through three affinely independent mesh points of a fixed enlarged box after extending an affine basis if necessary. There are polynomially many such planes. In each, a hull spanning the plane lies in an affine two-lattice of covolume at least $n^{-2}$ and bounded planar area, hence has at most $\exp(O(n^{2/3}))$ possible unimodular classes by the planar lattice count bound and polynomially many placements in the mesh box. Segments and points have only polynomially many choices.

This last consequence uses the separate lattice asymptotics. The variational uniqueness and stability above do not. Formula (4) is dimension-specific; the argument does not assert uniqueness in ambient dimensions four or higher.

