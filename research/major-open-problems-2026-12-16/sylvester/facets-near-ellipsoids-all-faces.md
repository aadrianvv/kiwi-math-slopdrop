# Entire expected f-vector near ellipsoids, every sample size

Research note, 17 December 2026. **This extends the near-ellipsoid facet theorem to every face dimension, on the same body neighborhood.** It does not cover unrestricted convex bodies. The proof is independent of the all-dimensional Vu vertex manuscript. Its arbitrary-K angle–section formula isolates nonnegative contributions before applying near-spherical estimates. No independence of inner and outer angles is asserted.

## 1. Statement

Let d≥2, \(r^2=1/(1000d)\), \(\alpha=r^2/16\) and \(\eta_d=\alpha/[1000d(d+1)]\). Suppose
\[
K=\{x:\Phi(x)=\|x\|^2/2+h(x)\le 1/2\},\quad
h\in C^{1,1}(\mathbb R^d),\quad h(0)=0,\quad \nabla h(0)=0,\quad
\operatorname{Lip}\nabla h\le\eta_d.
\]
If P_n is the convex hull of n independent uniform points of K, every \(\mathbb E f_k(P_n)\), \(0\le k\le d-1\), is strictly increasing for every n≥d+1. The conclusion persists under invertible affine images. This contains an open C² neighborhood of ellipsoids and non-C² bodies, as in §1 of [the companion facet note](facets-near-ellipsoids.md). In d=2 and d=3 the all-body results of Devillers et al. and Aiger are stronger. The exact all-angle radial priority is Kabluchko–Thäle–Zaporozhets, [Beta polytopes and Poisson polyhedra](https://arxiv.org/abs/1805.01338), Advances in Mathematics 374 (2020), 107333, Theorems 1.5 and 1.15 (beta with β=0 includes uniform balls). Their argument uses independence of the normalized anchor shape and external angle in the radial family; the present nonsymmetric argument instead keeps the full weight in the section integral.

## 2. A positive angle expansion on any simplicial polytope

Let \(\beta(G,F)\) be the internal angle of face F at its subface G, measured in the affine span of F; for G=F it is one. Let \(\gamma(F,P)\) be the external normal-cone angle relative to the orthogonal complement of the direction space of F. For \(p\ge k+1\) set
\[
U_{p,k}(L)=\sum_{G\in\mathcal F_k(L)}\beta(G,L)\quad(\dim L=p-1),\qquad
T_{p,k}(P)=\sum_{F\in\mathcal F_{p-1}(P)}\gamma(F,P)U_{p,k}(F).
\]
For every full-dimensional polytope P in R^d,
\[
f_k(P)=2\sum_{\substack{k+1\le p\le d\\p\equiv d\pmod2}}T_{p,k}(P).
\tag{A}
\]
Indeed the tangent cone of P at a k-face G has lineality dimension k and is not a subspace. Its j-faces correspond to j-faces F of P containing G, with internal cone angle \(\beta(G,F)\) and normal angle \(\gamma(F,P)\). The angle product formula for conic intrinsic volumes gives their sum at j. The parity j≡d−1 excludes the whole d-cone, and its sum equals 1/2 by conic Gauss–Bonnet. Sum over G and use j=p−1. See [Amelunxen–Lotz, arXiv:1512.06033](https://arxiv.org/abs/1512.06033), intrinsic-volume angle expansion and conic Gauss–Bonnet, and alternatively Kabluchko–Thäle–Zaporozhets Proposition 2.2 at zero projection codimension. We only apply (A) to the almost surely simplicial sample hull.

## 3. Affine BP flag reduction for arbitrary uniform K

For an oriented hyperplane \(H(u,t)=\{x:u\cdot x=t\}\), let \(S_t=K\cap H(u,t)\), \(A(t)=|S_t|\), \(W(t)=\int_{-\infty}^t A(s)ds\), \(V=|K|\) and \(w(t)=W(t)/V\). For any m-dimensional section, m=d−1, define
\[
\begin{aligned}
J_{p,k}(S)&=\int_{S^p}\Delta_{p-1}(x_1,\ldots,x_p)U_{p,k}([x_1,\ldots,x_p])\,dx_1\cdots dx_p,\\
F_{p,k}(S)&=J_{p,k}(S)/|S|.
\end{aligned}
\]
Define the integrand as zero on degenerate p-tuples (there are none when p=1, and use \(\Delta_0=1\)). It is measurable, locally bounded, nonnegative, rigid-motion invariant, and homogeneous of degree p−1 in the tuple. It is positive for nondegenerate anchors since every internal angle of a full simplex is positive. Thus J is positive on full-dimensional S, is inclusion-monotone, and is homogeneous in S of degree \(p(d-1)+p-1=dp-1\). No inclusion monotonicity of the quotient F is needed.

For universally positive constants \(c_{d,p}\) independent of K,n and k, the reduction is
\[
\mathbb E T_{p,k}(P_n)
=c_{d,p}V^{-p}\binom np\int_{\mathbb S^{d-1}}\int_{\mathbb R}(1-w(t))^{n-p}J_{p,k}(S_t)\,dt\,du
=\frac{c_{d,p}V^{1-p}}p\int_{\mathbb S^{d-1}}
\mathbb E_{B\sim{\rm Beta}(p,n-p+1)}
\left[\frac{F_{p,k}(S_{t(B)})}{B^{p-1}}\right]du.
\tag{B}
\]
Here is the flag argument. By exchangeability count the \(\binom np\) choices of an anchor \(L=[X_1,\dots,X_p]\). An affine-independent anchor has affine span \(E=a+L_0\), \(L_0\) linear of dimension p−1, \(a\in L_0^\perp\). The external angle, extended by zero to nonfaces, is the spherical probability over u in the unit sphere of \(L_0^\perp\) that the other points all lie on the side \(u\cdot x\ge u\cdot a\). For almost every such u and generic sample, no other point is on the hyperplane. This condition makes the anchor a face if it has positive spherical probability. The choice of \(\ge\) instead of \(\le\) just changes u to its negative in the normal-cone measure. Conditional on the anchors and u, the probability of this event is \((1-w(t))^{n-p}\). This leaves the fixed nonnegative weight \(U_{p,k}(L)\) inside the anchor integral.

Use affine Blaschke–Petkantschin on p anchors in ambient dimension d, with measure \(dL_0\,da\) for the affine span and factor \(\Delta_{p-1}^{\,d-p+1}\) on \(E^p\), up to a dimension constant. Reorder the invariant flags \((L_0,u)\), \(u\perp L_0\): Haar probability on this compact homogeneous flag manifold may equally choose u uniform on the sphere and then \(L_0\) a Haar (p−1)-plane in \(u^\perp\). Split \(a=tu+b\) with \(b\in u^\perp\cap L_0^\perp\), so \(da=dt\,db\) and \(E\subset H(u,t)\). At fixed u,t the integration over \(L_0,b,E^p\) is reverse affine BP within that (d−1)-hyperplane; this uses exponent \(\Delta_{p-1}^{\,d-p}\). One power of Δ remains. This proves the first equality of (B), including p=1 where both BP operations are trivial and Δ₀=1. Use \(dt=V\,dw/A(t)\) and \(\binom np\int_0^1 w^{p-1}(1-w)^{n-p}dw=1/p\) for the second equality. For p=1 the only k is zero; \(F_{1,0}=1\), so its contribution is constant.

## 4. Every angle-weighted ratio decreases for the same near-ball scales

Fix p≥2. Write \(b_p=p-1,\ q=d b_p,\ D_p=dp+d-2\). On any interval where sections are represented by positive radii \(\rho(t,v)\) about a fixed horizontal coordinate, suppose
\[
\sup_v |\partial_t\log\rho(t,v)-b(t)|\le e(t).
\]
For a small positive increment in height, squeeze the next section between the two scaled previous sections with log dilation rates \(b(t)-e(t)\) and \(b(t)+e(t)\), with o(1) errors uniform in v. Because J and A are both inclusion-monotone and homogeneous of degrees dp−1 and d−1, respectively, this proves local Lipschitz continuity and the a.e. derivative estimate
\[
\left|(\log F_{p,k}(S_t))'-q\,b(t)\right|\le D_p e(t),\qquad
D_p/b_p\le3d.
\tag{C}
\]
Translations of the chosen fixed horizontal origin do not affect F. The desired bound for strict decrease of \(F_{p,k}(S_t)/W(t)^{b_p}\) is
\[
d\,b(t)+3d\,e(t)<A(t)/W(t).
\tag{D}
\]

The uniform slice estimates used below are proved in §§3–4 of [the companion facet note](facets-near-ellipsoids.md) from first-order Taylor remainder bounds for Φ, with no second differentiability of the boundary. We list them with the updated angle-weight comparison.

**Tips.** For depth s≤r²/8 at the lower support u, use the fixed horizontal point of contact. The lower graph has Taylor curvature bracket \(\lambda,\Lambda\) with \(\theta=\Lambda/\lambda\le1+25r^2=1+1/(40d)\). Thus \(\partial_s\log\rho\in[1/(2\theta s),\theta/(2s)]\) and \(A/W\ge[1+(d-1)/(2\theta)]/s\). Take \(b=1/(2s)\), \(e=(\theta-1)/(2s)\). Multiplying the difference in (D) by 2s leaves at least
\[
2+(d-1)/\theta-d-3d(\theta-1)
\ge 1-(4d-1)(\theta-1)>0.
\]
At the upper tip the depth s decreases as height increases; use \(b=-1/(2s)\), \(e=(\theta-1)/(2s)\). Then (C) gives strictly decreasing F itself, and W is increasing.

**Middle.** On \(|t|\le1-\alpha\) use the center tu, fixed horizontally. Put \(D_0=1-t^2\ge\alpha,\ b(t)=-t/D_0\). The implicit radial derivative bound is
\[
e(t)=4\eta/D_0+10\eta|t|/D_0^2,\qquad
A/W\ge e^{-3d\eta/\alpha}Q_0(t),\quad Q_0=A_0/W_0,
\]
where \(\eta=\operatorname{Lip}\nabla h\) and \(A_0,W_0\) are the unit-ball slice area and cap volume. For \(t\le0\), \(d b(t)\le d\,Q_0/(d+1)\), \(Q_0\ge1/D_0\), and \(Q_0\ge(d+1)|t|/D_0\). Hence \(3d e(t)/Q_0\le12d\eta+30\eta/\alpha\). Including the relative loss \(3d\eta/\alpha\) in the area-to-cap ratio is still strictly less than \(1/(d+1)\) by the stated choice of η_d. For \(t\ge24\eta\), 
\[
d b(t)+3d e(t)\le (d/D_0)[-t+12\eta+30\eta t/D_0]\le0
\]
since \(30\eta/\alpha<1/2\). This includes t=0 if η=0. For the residual \(0<t<24\eta\), \(D_0\ge .99\), \(e(t)\le5\eta\), and \(Q_0(t)\ge(1-(24\eta)^2)^{(d-1)/2}/2\ge 1/4\). Thus the left side in (D) is at most \(15d\eta\), smaller than the right by the stated η_d. These estimates cover both overlaps with the tip charts, since actual support heights differ from ±1 by at most η and the chart depth is 2α. Therefore \(F_{p,k}(S_{t(w)})/w^{p-1}\) is strictly decreasing throughout \(0<w<1\).

## 5. All-n conclusion and limits

The pth order statistic of n independent uniform numbers is Beta(p,n−p+1); adding another number decreases it in a coupling with a positive probability of strict decrease. Formula (B) and §4 therefore make every term with p≥2 strictly increasing with n; p=1 is constant. Formula (A) has only nonnegative terms and always includes p=d, yielding strict expected all-face monotonicity for each k. Affine invariance of the f-vector gives the asserted affine images. No unrestricted conclusion follows: the derivative estimate uses uniform closeness to a sphere.
