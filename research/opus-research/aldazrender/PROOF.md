# Entire Dirichlet data on every nonhyperbolic quadric: no order restriction

*AI-generated research draft. It has not been peer reviewed.*

**Source.** J. M. Aldaz, H. Render, *The Dirichlet problem with entire data for non-hyperbolic quadratic hypersurfaces*, Results Math. 81 (2026), [arXiv:2404.16735](https://arxiv.org/abs/2404.16735) (v2 of 4 January 2026 read in full).

- Definition 1: "Let \(a_1,\dots,a_d,b_1,\dots,b_d\) and \(c\) be real numbers. A nonhyperbolic quadratic polynomial \(q\) has the form \(q(x):=\sum_{j=1}^d a_j^2x_j^2+\sum_{j=1}^d b_jx_j+c\), where at least one \(a_j\neq0\). A nonhyperbolic quadratic hypersurface is the zero set \(\{q=0\}\)."
- Theorem 2 (with \(\beta=1\) if the linear part is nonzero, \(\beta=0\) otherwise): "Let \(d\ge2\), and let \(q\) be a nonhyperbolic quadratic polynomial. If \(f\) is an entire function of order \(\rho<1-\beta/2\), then there is a harmonic entire function of order bounded by \(\rho\), which coincides with \(f\) on \(\{q=0\}\)."
- The question: "The question whether a version of Theorem 2 holds without any assumptions on the order of \(f\), is both open and interesting."

**Verdict: SOLVED (affirmative), for every nonhyperbolic quadric, subject to refereeing.**

> **Theorem.** Let \(d\ge2\) and let \(q\) be a nonhyperbolic quadratic polynomial on \(\mathbb R^d\). For every entire \(f:\mathbb C^d\to\mathbb C\) there are entire functions \(h,g\) with
> \[ f=q\,g+h,\qquad \Delta h=0 . \]
> In particular \(h\) is an entire harmonic function with \(h=f\) on \(\{q=0\}\), real and complex.

**Not claimed.** Nothing is said about the order or type of \(h\) (Theorem 2 of the source bounds the order when it is small). Uniqueness fails in general and is not discussed. We do not show that every classical solution of the Dirichlet problem in the domain bounded by the quadric is entire.

**Relation to earlier work.** Known for all entire data: ellipsoids (Khavinson–Shapiro 1992; growth by Armitage 2004) and slabs (Khavinson–Lundberg–Render, Canad. Math. Bull. 2017). The planar parabola follows from the strip by the squaring map. Under an order restriction: ellipsoidal cylinders, order \(<1\) (Khavinson–Lundberg–Render, Potential Anal. 2017), and all remaining quadrics by Theorem 2 above. Two unrefereed notes of this repository claim ellipsoidal cylinders and elliptic paraboloids without flat directions. **No statement of those notes is used here.** Their use of confocal coordinates and of exponential weights in the spherical degree is borrowed, but everything needed is proved below, and their spectral-avoidance step is not needed. The only results quoted are textbook facts and, for the degenerate case C and only for the factorisation \(f=qg+h\), Theorem 3 of the source.

---

## 0. Normal forms

Let \(m\ge1\) be the number of nonzero \(a_j\). Order them first and complete squares. On the remaining variables \(q\) is affine. This gives, after a rigid motion, exactly the following cases.

| case | \(q\) | zero set | proof |
|---|---|---|---|
| A | \(\sum_{j\le m}a_j^2x_j^2-\beta x_{m+1}\), \(\beta>0\), \(1\le m\le d-1\) | (parabola or elliptic paraboloid) \(\times\,\mathbb R^{l}\), \(l=d-m-1\ge0\) | §§1–6 |
| B | \(\sum_{j\le m}a_j^2x_j^2-\gamma\), \(\gamma>0\) | \(m=1\): two parallel hyperplanes; \(2\le m<d\): ellipsoidal cylinder; \(m=d\): ellipsoid | §7 |
| C | \(\sum_{j\le m}a_j^2x_j^2\) | affine subspace of dimension \(d-m\) (double hyperplane if \(m=1\), a point if \(m=d\)) | §8 |
| D | \(\sum_{j\le m}a_j^2x_j^2+\gamma\), \(\gamma>0\) | empty over \(\mathbb R\) | §8 |

In case A a linear term along the null space of the quadratic part is rotated onto one axis and the constant is absorbed by a translation, so a tilted linear term gives no new normal form. Cones \(\sum a_j^2x_j^2=x_d^2\) are not nonhyperbolic in the sense of Definition 1. The case not covered by any earlier claim is A with \(l\ge1\), for example the parabolic cylinder \(\{y=x^2\}\times\mathbb R^l\).

**From traces to \(f=qg+h\) (A, B).** Suppose \(h\) is entire harmonic and \(h=f\) on the real set \(\{q=0\}\). In case A the complex zero set is parametrised bijectively by \(\mathbb C^{d-1}\) through a polynomial map with real coefficients, so \(h=f\) on it by the identity theorem. In case B with \(m\ge2\), the complex zero set is, up to a linear change, \(\{\omega\in\mathbb C^m:\sum\omega_i^2=1\}\times\mathbb C^{d-m}\), a connected complex manifold in which the real points form a totally real submanifold of maximal dimension, so again \(h=f\) on it. For \(m=1\) it is two hyperplanes and the claim is clear. In all these cases \(dq\ne0\) at every complex zero of \(q\), so \((f-h)/q\) is entire. Hence for A and B it suffices to match \(f\) on the real quadric.

**Why flat directions break the usual argument, and the remedy.** The paraboloid note of the repository (and the classical Bessel or cosine contour for cylinders and strips) produces the monomial trace by integrating separated solutions of frequency \(\kappa\) over a circle \(|\kappa|=R\), where \(R\) must stay away from the Dirichlet resonances. For the paraboloid the frequency \(\kappa\) comes from a scaling symmetry: the angular transform uses plane waves \(e^{i\kappa y\cdot\omega}\), and the transverse problem is a self-adjoint one with parameter \(\kappa^2\). A flat variable \(t\) introduces a second frequency \(\zeta\) (factor \(e^{\zeta t}\)). Then the equation contains \(\zeta^2(r^2+|y|^2)\)-type terms, plane waves no longer separate it, and on \(|\zeta|=K\) the transverse operator is not self-adjoint, so no circle in \(\kappa\) is visibly free of resonances. Two observations remove this.

1. The operator \(\sum_i(\partial_{y_i}^2+\zeta^2y_i^2)\) commutes with the whole radial family. So separation survives, with confluent hypergeometric functions in place of Bessel functions (§2).
2. In \(\lambda=\kappa^2\) one can use a **Hankel-type contour** that stays in \(|\arg\lambda|\le 2\pi/3\) and never crosses the negative axis, where the resonances lie. With \(|\lambda|\ge C|\zeta|^2\) the transverse form is coercive for every complex \(\zeta\) (§3). No spectral theory is needed. A convergence factor \(e^{\lambda/K}\) makes the contour integral extract Taylor coefficients exactly (§5).

## 1. Coordinates for case A

After scaling and translating \(x_{m+1}\), write \(p=m\ge1\), points \((x,z,t)\in\mathbb R^p\times\mathbb R\times\mathbb R^l\), and let the wall be
\[
 2z=\sum_{i=1}^p\frac{x_i^2}{A_i}-r_0^2,\qquad A_i>0,\quad r_0^2=\min_iA_i .
\]
(The translation of \(z\) fixes the constant.) Put \(\delta_i=A_i-r_0^2\ge0\), and for \(r>0\)
\[
 d_i=r^2+\delta_i,\quad A(r)=\mathrm{diag}(\sqrt{d_i}),\quad W(r)=\frac{\det A(r)}{r},\quad b_i(r)=\frac{r^2}{d_i}\in(0,1],
\]
\(I_*=\{i:\delta_i=0\}\), \(m_*=|I_*|\ge1\). Thus \(W=r^{m_*-1}\prod_{\delta_i>0}\sqrt{r^2+\delta_i}\) is nondecreasing. Define
\[
 \Psi(r,y)=(A(r)y,\ (|y|^2-r^2)/2),\qquad y\in\mathbb R^p .
\]
The wall is \(\{r=r_0\}\), parametrised by \(y\in\mathbb R^p\). Let \(L_{ij}=y_i\partial_{y_j}-y_j\partial_{y_i}\).

**Lemma 1.** (a) \(\Psi\) is a diffeomorphism of \((0,\infty)\times\mathbb R^p\) onto \(\mathbb R^{p+1}\setminus F\), where \(F=\{x_i=0\ (i\in I_*),\ 2z\ge\sum_{\delta_i>0}x_i^2/\delta_i\}\). If \(|(x,z)|\le A\), then \(|y|^2+r^2\le2A\).
(b) The volume density is \(r^2XW\) with \(X=1+\sum y_i^2/d_i\), so \(r^2X=r^2+\sum b_iy_i^2\). For \(h=H\circ\Psi\),
\[
 |\nabla H|^2\,r^2XW=W\Bigl(|h_r|^2+\sum_ib_i|\partial_{y_i}h|^2+\sum_{i<j}\tfrac{r^2}{d_id_j}|L_{ij}h|^2\Bigr).
\]
(c) For \(\zeta\in\mathbb C\), \((\Delta_{x,z}+\zeta^2)H=0\) on an open set where \(\Psi\) is a chart if and only if
\[
 \mathcal L h:=\frac1W(Wh_r)_r+\sum_ib_i\mathsf H_ih+\sum_{i<j}\frac{r^2}{d_id_j}L_{ij}^2h+\zeta^2r^2h=0,\qquad \mathsf H_i:=\partial_{y_i}^2+\zeta^2y_i^2. \tag{1.1}
\]

*Proof.* (a) \(\Psi(r,y)=(x,z)\) means \(y=A(r)^{-1}x\) and \(\sum x_i^2/(r^2+\delta_i)-r^2=2z\). The left side is strictly decreasing in \(r\), tends to \(-\infty\), and as \(r\downarrow0\) tends to \(+\infty\) if some \(x_i\ne0\) with \(i\in I_*\), and to \(\sum_{\delta_i>0}x_i^2/\delta_i\) otherwise. The Jacobian is nonzero by (b). For the bound, \(r^2|y|^2\le|x|^2\), so \((|y|^2+r^2)^2=4z^2+4r^2|y|^2\le 4A^2\).
(b) \(\Psi_r=(rA^{-1}y,-r)\) has squared length \(r^2X\) and is orthogonal to \(\Psi_{y_i}=(\sqrt{d_i}\,e_i,y_i)\). The tangential metric is \(D+yy^{\mathsf T}\), \(D=A(r)^2\), with determinant \(X\det D\). So the density is \(r\sqrt X\cdot\sqrt X\det A=r^2XW\). By the rank-one inverse formula, \(X(D+yy^{\mathsf T})^{-1}\) is the form \(v\mapsto\sum v_i^2/d_i+\sum_{i<j}(y_iv_j-y_jv_i)^2/(d_id_j)\). Multiply by \(r^2W\).
(c) This is the Euler–Lagrange equation of (b) with the term \(\zeta^2r^2XW h=\zeta^2W(r^2+\sum b_iy_i^2)h\); the \(L_{ij}\) are divergence free. \(\square\)

**The case \(m_*=1\).** Say \(I_*=\{1\}\). Then \(d_1=r^2\), \(b_1=1\), \(r^2/(d_1d_j)=1/d_j\), so \(W\) and all coefficients of (1.1) are smooth and even for \(r\in\mathbb R\), and \(W>0\). Read \(\sqrt{d_1}\) as \(r\) for \(r\in\mathbb R\). With \(\rho y=(-y_1,y_2,\dots)\) we have \(\Psi(-r,\rho y)=\Psi(r,y)\). The set \(\{r=0\}\) is mapped onto \(F\), with \(\Psi(0,y)=\Psi(0,y')\) iff \(y'\in\{y,\rho y\}\). The Jacobian \((r^2+\sum b_iy_i^2)W\) vanishes only for \(r=0=y_1\), whose image is
\(Z=\{x_1=0,\ 2z=\sum_{i\ge2}x_i^2/\delta_i\}\), a closed smooth submanifold of codimension 2. For \(p=1\) (parabola): \(W=1\), \(\Psi(r,y)=(ry,(y^2-r^2)/2)\), \(Z=\{0\}\).

## 2. Separation

Let \(S=S^{p-1}\) with normalised measure (\(S^0=\{\pm1\}\)), \(\mathcal H_n\) the harmonic homogeneous polynomials of degree \(n\) on \(\mathbb R^p\), identified with their restrictions to \(S\), and \(\Pi_n\) the projection of \(L^2(S)\) onto \(\mathcal H_n\). For \(p=1\) only \(n=0,1\) occur. For \(\lambda,\zeta\in\mathbb C\) let \(\varphi_n(s)=\varphi_n(s;\lambda,\zeta)\) be the power series solution of
\[
 4s\varphi''+2(2n+p)\varphi'+(\lambda+\zeta^2s)\varphi=0,\qquad\varphi(0)=1, \tag{2.1}
\]
with coefficients \(4k(k+n+\frac p2-1)\varphi^{(k)}=-\lambda\varphi^{(k-1)}-\zeta^2\varphi^{(k-2)}\). It is unique, and entire in \((s,\lambda,\zeta)\). Equivalently, \(Y(y)\varphi_n(|y|^2)\) satisfies \(\sum\mathsf H_i(Y\varphi_n)=-\lambda Y\varphi_n\) for \(Y\in\mathcal H_n\). Put
\[
 c_0=c_1=1,\qquad c_{n+2}=-\,c_n\,\frac{\lambda-i\zeta(2n+p)}{(2n+p)(2n+p+2)}, \tag{2.2}
\]
and define \(\mathcal T\) on finite sums of spherical harmonics by \((\mathcal TY)(y)=c_n\varphi_n(|y|^2)Y(y)\), \(Y\in\mathcal H_n\).
On functions on \(S\) let \(X_i=\omega_i(\nabla_S)_i\) (a tangential vector field paired with \(\nabla_S\)), and
\[
 \mathcal O_i=-\lambda\omega_i^2+2i\zeta\bigl(X_i+\tfrac12(1-p\,\omega_i^2)\bigr).
\]
Since \(\operatorname{div}_S\) of the tangential part of \(\omega_ie_i\) is \(1-p\omega_i^2\), the bracket is \(X_i+\frac12\operatorname{div}X_i\), a formally skew-adjoint operator.

**Lemma 2.** \(\mathsf H_i\mathcal T=\mathcal T\mathcal O_i\) and \(L_{ij}\mathcal T=\mathcal TL_{ij}\) (on \(S\), \(L_{ij}=\omega_i\partial_{\omega_j}-\omega_j\partial_{\omega_i}\)). The operator \(X_i+\frac12\operatorname{div}X_i\) maps \(\mathcal H_n\) into \(\mathcal H_{n-2}\oplus\mathcal H_{n+2}\).

*Proof.* The second identity is rotation invariance. For the first take \(Y\in\mathcal H_n\), \(\mu=2n+p-2\), \(s=|y|^2\), and write \(y_iY=Y^++sY^-\) with \(Y^\pm\in\mathcal H_{n\pm1}\). Then \(\partial_iY=\mu Y^-\). Set \(P=(Y^+)^-\), \(Q=(Y^-)^+\), \(Y^0=P+Q\), so \(y_i^2Y=Y^{++}+sY^0+s^2Y^{--}\) and \(y_i\partial_iY=\mu(Q+sY^{--})\). Computing \(\partial_i(y_iY)\) in two ways gives \(Y+\mu Q=(\mu+2)P+2Q\), hence
\[
 (\mu+2)Y^0=Y+2\mu Q. \tag{2.3}
\]
*Sphere side.* \(X_iY=\omega_i\partial_iY-n\omega_i^2Y\) (\(\partial_i\) of the polynomial \(Y\)). So \(\mathcal O_iY=(-\lambda-i\zeta(2n+p))\omega_i^2Y+2i\zeta\,\omega_i\partial_iY+i\zeta Y\), with components
\(\mathcal H_{n+2}\): \(-(\lambda+i\zeta(2n+p))Y^{++}\);
\(\mathcal H_{n}\): \(-\lambda Y^0+i\zeta(2\mu Q+Y-(\mu+2)Y^0)=-\lambda Y^0\) by (2.3);
\(\mathcal H_{n-2}\): \((-\lambda+i\zeta(2n+p-4))Y^{--}\).
Taking \(\lambda=0\) gives the last claim of the lemma.
*Physical side.* With \(\Phi:=4\varphi_n''+\zeta^2\varphi_n\) and \(\partial_i^2Y=\mu(\mu-2)Y^{--}\),
\[
\mathsf H_i(Y\varphi_n)=\Phi\,Y^{++}+\bigl[4\mu\varphi_n'Q+2\varphi_n'Y+s\Phi Y^0\bigr]+\Theta\,Y^{--},\qquad \Theta=\mu(\mu-2)\varphi_n+4\mu s\varphi_n'+s^2\Phi .
\]
By (2.1), \(s\Phi=-\lambda\varphi_n-2(\mu+2)\varphi_n'\), so by (2.3) the middle bracket equals \(-\lambda\varphi_nY^0\), as required. Let \(D_n=4s\partial_s^2+2(2n+p)\partial_s+\lambda+\zeta^2s\). Differentiating \(D_n\varphi_n=0\) gives \(D_n\varphi_n'=-\Phi\). Hence \(D_n(s\Phi)=2(2n+p)\Phi\), which is the statement \(D_{n+2}\Phi=0\). So \(\Phi=\Phi(0)\varphi_{n+2}\), and from the first two coefficients of (2.1)
\(\Phi(0)=\frac{\lambda^2+\zeta^2(2n+p)^2}{(2n+p)(2n+p+2)}\). With (2.2), \(c_n\Phi(0)=-(\lambda+i\zeta(2n+p))c_{n+2}\). For \(n\ge2\), \(D_{n-2}=D_n-8\partial_s\) and one finds
\(D_{n-2}\varphi_n=-8\varphi_n'\), \(D_{n-2}(s\varphi_n)=2(\mu-2)\varphi_n\), \(D_{n-2}(s\varphi_n')=\lambda\varphi_n+4\mu\varphi_n'\).
Since \(\Theta=(\mu-2)(\mu\varphi_n+2s\varphi_n')-\lambda s\varphi_n\), this gives \(D_{n-2}\Theta=0\), so \(\Theta=\mu(\mu-2)\varphi_{n-2}\). By (2.2), \(c_n\mu(\mu-2)=-(\lambda-i\zeta(2n+p-4))c_{n-2}\), which matches. For \(n<2\), \(Y^{--}=0\). \(\square\)

Put \(V(r,\omega)=\sum_ib_i\omega_i^2\in(0,1]\) and \(\mathcal X=\sum_ib_i(X_i+\frac12\operatorname{div}X_i)\). By Lemma 2, if \(u(r,\cdot)\) is a finite sum of harmonics then
\[
 \mathcal L\mathcal Tu=\mathcal T\mathcal Mu,\quad
 \mathcal Mu=\frac1W(Wu_r)_r+\sum_{i<j}\frac{r^2}{d_id_j}L_{ij}^2u-\lambda Vu+2i\zeta\mathcal Xu+\zeta^2r^2u . \tag{2.4}
\]
We write \(B=-\sum_{i<j}\frac{r^2}{d_id_j}L_{ij}^2\ge0\). It preserves every \(\mathcal H_n\), while \(V\) and \(\mathcal X\) map \(\mathcal H_n\) into \(\mathcal H_{n-2}\oplus\mathcal H_n\oplus\mathcal H_{n+2}\).

**Size of \(\mathcal T\).** *Let \(M\ge1\), \(|\lambda|\le M^2\), \(|\zeta|\le M\). For every \(A\) there are \(C_A,\beta_A\) with*
\[
 \sup_{|y|\le A}\bigl(|\mathcal TU|+|\nabla\mathcal TU|\bigr)\le C_Ae^{C_AM}\beta_A^{\,n}\|U\|_{L^2(S)},\qquad U\in\mathcal H_n. \tag{2.5}
\]
*Proof.* \(\theta(w)=\varphi_n(w^2)\) solves \(\theta''+\frac{2n+p-1}{w}\theta'+(\lambda+\zeta^2w^2)\theta=0\), \(\theta(0)=1\), \(\theta'(0)=0\). As \(2n+p-1\ge0\), \(e=|\theta'|^2+M^2|\theta|^2\) satisfies \(e'\le M(2+w^2)e\) for \(w\geq 0\). So \(|\theta|+|\theta'|/M\le2e^{M(w+w^3/6)}\). Next, \(|c_n|\le\prod(1+\frac{M}{2j+p})^2\) over \(j=n-2,n-4,\dots\ge0\). As \(2j+p\ge 4k+1\) for the \(k\)-th smallest \(j\) (\(k=0,1,\ldots\)), this is at most \((1+M)^2\prod_{1\le k\le n/2}(1+M/k)^2\le(1+M)^2\,4^{n/2+M+1}\), a binomial coefficient bound. Finally \(|U(y)|\le(\dim\mathcal H_n)^{1/2}|y|^n\|U\|\), and \(|\nabla U(y)|\le p\sup_{B(y,1)}|U|\). \(\square\)

## 3. The transverse problem: coercivity

Fix a constant \(C_0\ge1\), to be chosen depending only on the paraboloid. We call \((\lambda,\zeta)\) **admissible** if \(\lambda=\zeta=0\), or
\[
 \lambda\neq0,\quad|\arg\lambda|\le 2\pi/3,\quad|\lambda|\ge C_0|\zeta|^2 . \tag{3.1}
\]
Throughout, \(M\ge\max(1,|\lambda|^{1/2},n)\). Constants \(C\) depend on the paraboloid, \(C_\sigma\) also on \(\sigma\), and so on, never on \(\lambda,\zeta,n,M\). Let \(d_{\max}=r_0^2+\max\delta_i\).

For functions on \((0,r_0)\times S\) let
\(E(u)=\int_0^{r_0}W(\|u_r\|^2+\langle Bu,u\rangle)dr\), \(\mathcal V(u)=\int_0^{r_0}W\langle Vu,u\rangle dr\). Let \(\mathfrak H\) be the Hilbert space of \(u\) with \(E(u)+\int W\|u\|^2<\infty\) and \(u(r_0)=0\). If \(m_*=1\) we also require that the part of \(u\) odd under the reflection \(\rho:\omega_1\mapsto-\omega_1\) vanishes at \(r=0\) (traces exist since then \(W\ge c>0\)). As \(W\) is nondecreasing, Cauchy–Schwarz gives
\[
 \int W\|u\|^2dr\le r_0^2\int W\|u_r\|^2dr\qquad(u(r_0)=0). \tag{3.2}
\]

**Lemma 3.** For \(0<r\le r_0\) and smooth \(f,g\) on \(S\):
(a) \(r^2\le d_{\max}V\).
(b) \(|\langle\mathcal Xf,g\rangle|\le C(\langle Bf,f\rangle^{1/2}\langle Vg,g\rangle^{1/2}+\langle Vf,f\rangle^{1/2}\langle Bg,g\rangle^{1/2})\).
(c) For \(f\in\mathcal H_n\), \(n\ge2\) (so \(p\ge2\)): \(\langle Bf,f\rangle\ge c\,n^2\langle Vf,f\rangle\) with \(c=1/(2d_{\max})\).

*Proof.* (a) \(b_i\ge r^2/d_{\max}\). (b) The field \(\sum b_iX_i\) equals \(-\sum_{i<j}(b_i-b_j)\omega_i\omega_jL_{ij}\), and \(b_i-b_j=r^2(\delta_j-\delta_i)/(d_id_j)\). By Cauchy–Schwarz \(|\langle\sum b_iX_if,g\rangle|\le\langle Bf,f\rangle^{1/2}\bigl(\sum_{i<j}\int\frac{r^2(\delta_j-\delta_i)^2}{d_id_j}\omega_i^2\omega_j^2|g|^2\bigr)^{1/2}\). If \(\delta_j\ge\delta_i\), then \((\delta_j-\delta_i)^2\le d_j^2\), so the coefficient is at most \(d_{\max}r^2\omega_i^2/d_i\le d_{\max}V\). Now use \(\langle\mathcal Xf,g\rangle=\frac12(\langle\sum b_iX_if,g\rangle-\langle f,\sum b_iX_ig\rangle)\).
(c) For \(v\perp\omega\),
\[
\sum_{i<j}\tfrac{r^2}{d_id_j}(\omega_iv_j-\omega_jv_i)^2=V\Bigl(v^{\mathsf T}D^{-1}v-\tfrac{(v^{\mathsf T}D^{-1}\omega)^2}{\omega^{\mathsf T}D^{-1}\omega}\Bigr)=V\min_{\tau}(v+\tau\omega)^{\mathsf T}D^{-1}(v+\tau\omega)\ge V|v|^2/d_{\max}.
\]
So \(\langle Bf,f\rangle\ge d_{\max}^{-1}\int V|\nabla_Sf|^2\). With \(\lambda_n=n(n+p-2)\), \(\int V|\nabla_Sf|^2=\lambda_n\int V|f|^2+\frac12\int(\Delta_SV)|f|^2\) and \(\Delta_SV=2\sum b_i-2pV\ge-2pV\). Finally \(\lambda_n-p\ge n^2/2\) for \(n,p\ge2\). \(\square\)

The sesquilinear form of \(-W\mathcal M\) is
\[
 a(u,v)=\int_0^{r_0}W\bigl[\langle u_r,v_r\rangle+\langle Bu,v\rangle+\lambda\langle Vu,v\rangle-2i\zeta\langle\mathcal Xu,v\rangle-\zeta^2r^2\langle u,v\rangle\bigr]dr,
\]
with \(\langle Bu,v\rangle\) and \(\langle\mathcal Xu,v\rangle\) understood as forms (in (b) above).

**Proposition 4.** If \(C_0\) is large enough, then for admissible \((\lambda,\zeta)\) and \(Y\in\mathcal H_n\), \(\|Y\|=1\), there is a unique \(u\) with \(u(r_0)=Y\), \(u-\chi Y\in\mathfrak H\) (\(\chi\) a cutoff, \(\chi=1\) near \(r_0\), \(\chi=0\) for \(r\le r_0/2\)), and \(a(u,v)=0\) for \(v\in\mathfrak H\). For every \(S\ge0\), with \(u_k=\Pi_ku\),
\[
 \sum_ke^{2Sk}\int_0^{r_0}W\bigl(\|\partial_ru_k\|^2+\langle Bu_k,u_k\rangle+\|u_k\|^2\bigr)dr\le e^{C_SM}. \tag{3.3}
\]

*Proof.* *Existence.* Since \(|\arg\lambda|\le2\pi/3\), \(|E+\lambda\mathcal V|\ge\frac12(E+|\lambda|\mathcal V)\). By Lemma 3(a),(b) the \(\zeta\)-terms of \(a(w,w)\) are at most \(C|\zeta|E^{1/2}\mathcal V^{1/2}+C|\zeta|^2\mathcal V\le\frac1{16}E+C'|\zeta|^2\mathcal V\le\frac18(E+|\lambda|\mathcal V)\) if \(C_0\ge16C'\). So \(|a(w,w)|\ge\frac14(E(w)+|\lambda|\mathcal V(w))\) on \(\mathfrak H\), and by (3.2) Lax–Milgram applies.

*Weights.* Let \(N=\lceil C_S'M\rceil+3\) with \(C_S'\ge1\) to be chosen, so \(N\ge n+2\). For \(J\in\mathbb N\) let \(Q\) multiply \(\mathcal H_k\) by \(Q_k=\exp(S\min((k-N)^+,J))\). \(Q\) is bounded with bounded inverse, commutes with \(\partial_r\), \(L_{ij}\) and \(\rho\), hence preserves \(\mathfrak H\). Let \(G=\chi Y\), \(w=u-G\), \(\tilde w=Qw\). Then
\[
 a(w,Q^2w)=a(\tilde w,\tilde w)+R,
\]
where \(R\) collects the terms with \(V\) and \(\mathcal X\) between \(\mathcal H_k\) and \(\mathcal H_{k'}\) with factor \(Q_k/Q_{k'}-1\). This factor is zero unless \(|k-k'|=2\) and both \(k,k'\ge N-1\), and is at most \(e^{2S}+1\) in modulus. So by Lemma 3
\[
 |R|\le C_S\sum_{k\ge N-1}\bigl(|\lambda|\mathcal V(\tilde w_k)+|\zeta|E(\tilde w_k)^{1/2}\mathcal V(\tilde w_k)^{1/2}\bigr)
 \le C_S\Bigl(\frac{|\lambda|}{N^2}+\frac{|\zeta|}{N}\Bigr)E(\tilde w)\le\tfrac18E(\tilde w)
\]
when \(C_S'\) is large (neighbouring \(k,k'\) were separated by \(2ab\le a^2+b^2\) and by Lemma 3(c); also \(E(\tilde w)=\sum_k E(\tilde w_k)\)). For \(p=1\), \(R=0\). Hence \(|a(w,Q^2w)|\ge\frac18(E+|\lambda|\mathcal V)(\tilde w)\). On the other hand \(a(w,Q^2w)=-a(G,Q^2w)=-a(G,\tilde w)\), because \(Q=1\) in degrees \(n,n\pm2\). By Lemma 3 this is at most \(C(E(G)+|\lambda|\mathcal V(G))^{1/2}(E+|\lambda|\mathcal V)^{1/2}(\tilde w)\), and \(E(G)+|\lambda|\mathcal V(G)\le C(1+n^2+|\lambda|)\le C M^2\). So \(E(\tilde w)\le CM^2\) uniformly in \(J\). Let \(J\to\infty\), use (3.2) for \(\tilde w\), add \(G\), and note \(e^{Sk}\le e^{SN}e^{S(k-N)^+}\). \(\square\)

**The mode equations.** Testing with \(v\) in one \(\mathcal H_k\) shows that \(u_k\in C^\infty((0,r_0];\mathcal H_k)\) and
\[
 u_k''=-\tfrac{W'}{W}u_k'+Bu_k+\lambda\Pi_k(Vu)-2i\zeta\Pi_k(\mathcal Xu)-\zeta^2r^2u_k, \tag{3.4}
\]
a system in which \(u_k\) is coupled only to \(u_{k\pm2}\). On a compact interval of \((0,\infty)\) the coefficients are smooth, \(\|B|_{\mathcal H_k}\|\le Ck^2\), \(\|\Pi_k\mathcal X\Pi_{k'}\|\le C(k+1)\), \(\|V\|\le1\). So (3.3) with \(S+1\) in place of \(S\) bounds \(u_k''\), and for each \(r_1\in(0,r_0)\)
\[
 \sup_{[r_1,r_0]}\sum_ke^{2Sk}(\|u_k\|^2+\|u_k'\|^2)\le C_{S,r_1}e^{C_{S,r_1}M}. \tag{3.5}
\]
If \(m_*=1\), then \(W(0)>0\) and all coefficients are smooth on \([0,r_0]\). So \(u_k\) is smooth on \([0,r_0]\) and (3.5) holds with \(r_1=0\). The space \(\mathfrak H\) imposes \(u(0)=0\) on the \(\rho\)-odd part, and the weak equation gives \(u_r(0)=0\) on the \(\rho\)-even part.

## 4. Continuation beyond the wall and the solution \(H^{\lambda,\zeta}\)

**Lemma 5.** The functions \(u_k\) extend to \(C^2\) solutions of (3.4) on \((0,\infty)\), and for all \(T,S\): \(\sup_{[r_0,T]}\sum_ke^{2Sk}(\|u_k\|^2+\|u_k'\|^2)\le C_{S,T}e^{C_{S,T}M}\).

*Proof.* For \(J\in\mathbb N\) solve (3.4) on \([r_0,T]\) for \(k\le J\), dropping \(u_{J+1},u_{J+2}\), with the initial values \(u_k(r_0),u_k'(r_0)\). Let \(v_k=((k+M)u_k,u_k')\) and \(Y_J(r)=\sum_{k\le J}e^{2\sigma(r)k}\|v_k\|^2\) with \(\sigma(r)=\sigma_0-C_T(r-r_0)\). In \(v_k'\) the terms \((k+M)u_k'\), \(-\frac{W'}Wu_k'\), \(Bu_k\) are bounded by \(C(k+M)\|v_k\|\). The \(V\), \(\mathcal X\) and \(r^2\) terms are bounded by \(C\frac{|\lambda|+|\zeta|(k'+1)+|\zeta|^2}{k'+M}\|v_{k'}\|\le CM\|v_{k'}\|\) with \(|k'-k|\le2\). (We take \(C_0\ge1\), so \(|\zeta|\le M\).) Choosing \(C_T\) larger than the constant in front of \(k\), the derivative of the weight absorbs that term, so \(Y_J'\le C_{T,\sigma_0}MY_J\), and Gronwall with (3.5) bounds \(Y_J\) uniformly in \(J\). The exponent \(\sigma_0\) is arbitrary, so \(\sigma(T)\ge S+1\) can be arranged. For \(J<J'\) the difference of the two truncated solutions in degrees \(\le J\) has zero initial values and a source formed from degrees \(J+1,J+2\) of the second. Comparing with the bound for \(\sigma_0+1\), the source is \(O(e^{-J})\) in the weighted norm. So the solutions converge, the limit solves (3.4), and it obeys the bound. It fits with \(u\) to a \(C^2\) solution since values and first derivatives agree at \(r_0\). \(\square\)

If \(m_*=1\), extend to \(r<0\) by \(u(-r,\omega)=u(r,\rho\omega)\). By the parity conditions at \(0\) and evenness of the coefficients, this is a \(C^2\) solution on \(\mathbb R\).

**Proposition 6.** Let \((\lambda,\zeta)\) be admissible, \(Y\in\mathcal H_n\), \(\|Y\|=1\), \(M=\max(1,|\lambda|^{1/2},n)\). There is a smooth \(H=H^{\lambda,\zeta}_Y\) on \(\mathbb R^{p+1}\) with \((\Delta_{x,z}+\zeta^2)H=0\) and
\[
 H(\Psi(r_0,y))=c_n(\lambda,\zeta)\,\varphi_n(|y|^2;\lambda,\zeta)\,Y(y)\quad(y\in\mathbb R^p),\qquad \sup_{|(x,z)|\le A}|H|\le C_Ae^{C_AM}. \tag{4.1}
\]
It depends continuously on admissible \((\lambda,\zeta)\), uniformly on compact sets of \((x,z)\).

*Proof.* Put \(h(r,y)=\sum_k\mathcal Tu_k(r)(y)\). By (2.5), (3.5) and Lemma 5 (take \(e^S>2\beta_A\)) the series converges uniformly on compact subsets of \((0,\infty)\times\mathbb R^p\) (of \(\mathbb R\times\mathbb R^p\) if \(m_*=1\)). For the partial sum over \(k\le J\), (2.4) shows that \(\mathcal L\) gives only \(\mathcal T\) of coupling terms between degrees \(J-1,\dots,J+2\), which tends to 0 locally uniformly. So \(\mathcal Lh=0\) in the sense of distributions, and \(h\) is smooth wherever \(\Psi\) is a local diffeomorphism (elliptic regularity). For \(m_*=1\), \(\mathcal T\) commutes with \(\rho\), so \(h(-r,\rho y)=h(r,y)\), and \(h=H\circ\Psi\) for a well-defined \(H\) on \(\mathbb R^{p+1}\) which is smooth off \(\Sigma:=Z\). For \(m_*\ge2\), \(H=h\circ\Psi^{-1}\) is smooth off \(\Sigma:=F\). In both cases \((\Delta+\zeta^2)H=0\) off \(\Sigma\). \(\Sigma\) is closed and lies in a closed submanifold of codimension at least 2: \(Z\) itself, or the subspace \(\{x_i=0,i\in I_*\}\).

*\(H\in W^{1,2}(U\setminus\Sigma)\) for bounded \(U\).* By Lemma 1 the relevant \((r,y)\) are bounded. For \(r\) away from \(0\) use the locally uniform bounds. For \(0<r<r_1\) use Lemma 1(b), \(b_i\le1\), \(L_{ij}\mathcal T=\mathcal TL_{ij}\), (2.5) and (3.3): with \(S\) large,
\[
 \int_0^{r_1}\!\!\int_{|y|\le A'}W\Bigl(|h|^2+|h_r|^2+\sum b_i|\partial_ih|^2+\sum\tfrac{r^2}{d_id_j}|L_{ij}h|^2\Bigr)dy\,dr\le C_{A'}e^{C_{A'}M}. \tag{4.2}
\]
*Removal of \(\Sigma\).* Since \(\Sigma\) lies in a submanifold of codimension \(\ge2\), there are cutoffs \(\eta_\varepsilon\) vanishing near \(\Sigma\cap\overline U\), \(0\le\eta_\varepsilon\le1\), \(\eta_\varepsilon\to1\) a.e., \(\|\nabla\eta_\varepsilon\|_{L^2(U)}\to0\) (logarithmic cutoffs in the distance). For \(\phi\in C_c^\infty(U)\), test the equation with \(\phi\eta_\varepsilon\) and let \(\varepsilon\to0\): \(\int\nabla H\cdot\nabla\phi=\zeta^2\int H\phi\). Also \(\int\eta_\varepsilon\nabla H\cdot\nabla\phi=-\int H\eta_\varepsilon\Delta\phi-\int H\nabla\eta_\varepsilon\cdot\nabla\phi\), so \(\int\nabla H\cdot\nabla\phi=-\int H\Delta\phi\). Hence \((\Delta+\zeta^2)H=0\) in distributions on \(U\), and \(H\) is smooth after a change on \(\Sigma\).

*Bounds.* \(H(x,z)e^{\zeta\tau}\) is harmonic on \(\mathbb R^{p+2}\), so by the mean value property \(\sup_{|(x,z)|\le A}|H|\le C_Ae^{C|\zeta|}\|H\|_{L^2(|(x,z)|\le A+1)}\), and the \(L^2\) norm is bounded by (4.2) near \(r=0\) and by the uniform bounds elsewhere. The trace formula is \(\mathcal TY\) at \(r=r_0\), since \(u(r_0)=Y\).

*Continuity.* The solution \(w\in\mathfrak H\) depends continuously on \((\lambda,\zeta)\) by Lax–Milgram, for \(M\) bounded. The uniform bounds with \(S+1\) control tails, so continuity holds in the weighted norms, then by (3.4) for \(u_k(r_0),u_k'(r_0)\), then for the truncated solutions of Lemma 5 and, by their uniform convergence, for \(u\) on \([r_0,T]\). So \(H\) is continuous in \(L^2\) of balls, and by the mean value property for the harmonic functions \(H^{\lambda,\zeta}e^{\zeta\tau}\) also locally uniformly. \(\square\)

## 5. Exact monomial traces by a double contour

**A coefficient functional.** Let \(K\ge1\), \(\Lambda>0\), and let \(\Gamma=\Gamma_\Lambda\) come from \(\infty e^{-2\pi i/3}\) along the ray \(\arg\lambda=-2\pi/3\) to \(|\lambda|=\Lambda\), then along the arc \(|\lambda|=\Lambda\), \(|\arg\lambda|\le2\pi/3\), then to \(\infty e^{2\pi i/3}\). For \(j\ge0\) put
\[
 T_j(\lambda)=\sum_{i=0}^j\frac{(-\lambda/K)^i}{i!},\qquad \mathsf L_j f=\frac1{2\pi i}\int_\Gamma f(\lambda)\,e^{\lambda/K}\,T_j(\lambda)\,\lambda^{-j-1}\,d\lambda .
\]
**Lemma 7.** If \(f=\sum f_j\lambda^j\) is entire and \(|f(\lambda)|\le Ce^{C|\lambda|^{1/2}}\), then \(\mathsf L_jf=f_j\).
*Proof.* On \(2\pi/3\le|\arg\lambda|\le\pi\) we have \(|e^{\lambda/K}|\le e^{-|\lambda|/2K}\), so \(\Gamma\) can be closed by large arcs through the negative axis. The integrand has its only pole at \(0\), and \(e^{\lambda/K}T_j(\lambda)=1+O(\lambda^{j+1})\). \(\square\)

**Expansion of \(s^k\tau^\kappa\).** Let \(P_n=4s\partial_s^2+2(2n+p)\partial_s+s\partial_\tau^2\) and write \(\varphi_n(s;\lambda,\zeta)e^{\zeta\tau}=\sum_{j,i\ge0}\lambda^j\zeta^ig_{j,i}(s,\tau)\). The \(g_{j,i}\) are polynomials.

**Lemma 8.** For \(k,\kappa\ge0\),
\[
 s^k\tau^\kappa=\sum_{0\le e\le\kappa/2}\mathsf m_e\;g_{k+2e,\,\kappa-2e}(s,\tau),\qquad \mathsf m_e=\bigl[\partial_\tau^{\kappa-2e}(-P_n)^{k+2e}s^k\tau^\kappa\bigr](0,0),
\]
and \(|\mathsf m_e|\le8^{k+2e}K^{2k+2e+\kappa}\) whenever \(K\ge n+2k+\kappa+p+1\).
*Proof.* By (2.1), \(P_n(\varphi_ne^{\zeta\tau})=-\lambda\varphi_ne^{\zeta\tau}\). So \(-P_ng_{j,i}=g_{j-1,i}\), \(\partial_\tau g_{j,i}=g_{j,i-1}\) (zero for negative index), and \(g_{j,i}(0,0)=\delta_{j0}\delta_{i0}\). Therefore the functionals \(\ell_{j,i}(\Psi)=[\partial_\tau^i(-P_n)^j\Psi](0,0)\) satisfy \(\ell_{j,i}(g_{j',i'})=\delta_{jj'}\delta_{ii'}\). They separate polynomials: if \(s^{k_0}\psi(\tau)\), \(\psi\ne0\), is the lowest \(s\)-term of \(\Psi\), then \(P_n^{k_0}\Psi|_{s=0}\) is a nonzero multiple of \(\psi\). On \(s^k\tau^\kappa\), \((-P_n)^j\) is a sum over words with \(e\) factors \(s\partial_\tau^2\) and \(j-e\) factors \(4s\partial_s^2+2(2n+p)\partial_s\). A nonzero value at \(0\) needs \(j-e=k+e\) and \(i=\kappa-2e\). There are at most \(2^j\) words. The \(\tau\)-derivatives give \(\kappa!\le K^\kappa\) in total. Each of the \(k+e\) lowering steps gives a factor \(4a(a+n+\frac p2-1)\le4K^2\) with \(a\le k+e\). \(\square\)

**Proposition 9.** For every \(Y\in\mathcal H_n\) with \(\|Y\|=1\), all \(k,\kappa\ge0\) (\(\kappa=0\) if \(l=0\)) and every unit vector \(v\in\mathbb R^l\) there is a harmonic function \(G\) on \(\mathbb R^{p+1+l}\) with
\[
 G(\Psi(r_0,y),t)=Y(y)\,|y|^{2k}(v\cdot t)^\kappa,\qquad \sup_{|(x,z,t)|\le A}|G|\le C_A^{\,n+2k+\kappa+1},
\]
\(C_A\) depending only on \(A\), the paraboloid and \(l\).

*Proof.* Let \(K=n+2k+\kappa+p+1\), \(\Lambda=C_1K^2\) with \(C_1=\max(C_0,8)\), \(\Gamma=\Gamma_\Lambda\). For \(|\zeta|=K\) and \(\lambda\in\Gamma\) the pair \((\lambda,\zeta)\) is admissible and \(|\lambda|^{1/2}\ge K\ge n\), so \(M=|\lambda|^{1/2}\). Also \(|c_n(\lambda,\zeta)|\ge1\): for \(j\le n-2\), \(|\zeta|(2j+p)\le2K^2\le|\lambda|/2\) and \((2j+p)(2j+p+2)\le4K^2\le|\lambda|/2\), so each factor in (2.2) has modulus at least 1. Define
\[
 G=\sum_{0\le e\le\kappa/2}\mathsf m_e\,\frac1{2\pi i}\oint_{|\zeta|=K}\frac{d\zeta}{\zeta^{\kappa-2e+1}}\ \mathsf L_{k+2e}\Bigl[\lambda\mapsto\frac{H^{\lambda,\zeta}_Y(x,z)}{c_n(\lambda,\zeta)}\Bigr]e^{\zeta v\cdot t}.
\]
*Bound.* On \(\Gamma\), \(|T_j(\lambda)\lambda^{-j-1}|\le\sum_{i\le j}\frac{|\lambda|^{i-j-1}}{K^ii!}\le\Lambda^{-j-1}e^{\Lambda/K}\). By (4.1),
\[
 \int_\Gamma e^{\mathrm{Re}\lambda/K}C_Ae^{C_A|\lambda|^{1/2}}|d\lambda|\le C_A'\Lambda e^{C_A'K},
\]
because on the arc \(\mathrm{Re}\lambda/K\le C_1K\), and on the rays \(\mathrm{Re}\lambda=-|\lambda|/2\) and \(C_A|\lambda|^{1/2}\le|\lambda|/(4K)+C_A^2K\). So with \(j=k+2e\) the \(e\)-th term is at most
\(8^{j}K^{2k+2e+\kappa}\cdot K^{-(\kappa-2e)}\cdot(C_1K^2)^{-j}\cdot e^{C_A''K}\), and the powers of \(K\) cancel: \(2k+2e+\kappa-(\kappa-2e)-2(k+2e)=0\). There are at most \(K\) terms.
*Harmonicity.* For each \((\lambda,\zeta)\), \(H^{\lambda,\zeta}(x,z)e^{\zeta v\cdot t}\) is harmonic, since \(\Delta_te^{\zeta v\cdot t}=\zeta^2e^{\zeta v\cdot t}\). The integrand is continuous in the parameters and dominated, so \(G\) is continuous with the mean value property.
*Trace.* At \((\Psi(r_0,y),t)\) the integrand is \(\varphi_n(|y|^2;\lambda,\zeta)Y(y)e^{\zeta v\cdot t}\) by (4.1). For fixed \(\zeta\) it is entire in \(\lambda\) with growth \(e^{C|\lambda|^{1/2}}\) (proof of (2.5)). By Lemma 7 and Cauchy's formula the integrals extract the coefficient of \(\lambda^{k+2e}\zeta^{\kappa-2e}\), so \(G=Y(y)\sum_e\mathsf m_eg_{k+2e,\kappa-2e}(|y|^2,v\cdot t)\), and Lemma 8 applies. If \(l=0\), use \(\zeta=0\), \(\kappa=0\) and omit the \(\zeta\)-integral. \(\square\)

## 6. Conclusion of case A

Let \(f\) be entire on \(\mathbb C^{d}\), \(d=p+1+l\), and \(\hat f(y,t)=f(A(r_0)y,\frac{y\cdot y-r_0^2}2,t)\), entire on \(\mathbb C^{p+l}\). Write \(\hat f=\sum_{\alpha,s}t^\alpha\hat f_{\alpha,s}(y)\) with \(\hat f_{\alpha,s}\) homogeneous of degree \(s\), and by Gauss' decomposition \(\hat f_{\alpha,s}=\sum_{n+2k=s}|y|^{2k}\sum_jb_{\alpha,n,j,k}Y_{n,j}\), \((Y_{n,j})_j\) an orthonormal basis of \(\mathcal H_n\) in \(L^2(S)\). On \(S\) this is the orthogonal expansion, so by Cauchy's estimates, for every \(\varrho>0\),
\[
 |b_{\alpha,n,j,k}|\le\sup_S|\hat f_{\alpha,s}|\le\varrho^{-|\alpha|-n-2k}\sup_{|y|\le\varrho,|t_i|\le\varrho}|\hat f|.
\]
By polarisation, with \(\kappa=|\alpha|\ge1\) and \(t^\alpha=t_{i_1}\cdots t_{i_\kappa}\),
\[
 t^\alpha=\frac1{2^\kappa\kappa!}\sum_{\epsilon\in\{\pm1\}^\kappa}\Bigl(\prod\epsilon_\nu\Bigr)\Bigl(\sum_\nu\epsilon_\nu t_{i_\nu}\Bigr)^\kappa
\]
is a combination of powers \((v\cdot t)^\kappa\) with unit \(v\) and total coefficient at most \(\kappa^\kappa/\kappa!\le e^\kappa\). Let \(G_{\alpha,n,j,k}\) be the corresponding combination of the functions in Proposition 9. Its trace is \(Y_{n,j}(y)|y|^{2k}t^\alpha\) and \(|G_{\alpha,n,j,k}|\le(eC_A)^{|\alpha|+n+2k+1}\) on \(|(x,z,t)|\le A\). The number of indices with \(|\alpha|+n+2k=N\) is polynomial in \(N\). Taking \(\varrho=2eC_A\) we see that
\[
 h=\sum b_{\alpha,n,j,k}\,G_{\alpha,n,j,k}
\]
converges uniformly on every ball. So \(h\) is harmonic on \(\mathbb R^d\) and \(h=f\) on the wall. A harmonic function on \(\mathbb R^d\) extends to an entire function on \(\mathbb C^d\). The functions \(G\) do not depend on \(f\) or \(A\), so \(f\mapsto h\) is linear, depends only on the trace, and is continuous for locally uniform convergence. With §0 this proves the Theorem in case A, for all \(p\ge1\), \(l\ge0\). \(\square\)

## 7. Case B: ellipsoids, ellipsoidal cylinders, slabs

Now the wall is \(\partial\mathcal E\times\mathbb R^l\), \(\mathcal E=\{X\in\mathbb R^p:\sum X_i^2/A_i<1\}\), \(p=m\ge1\), \(l=d-p\ge0\). (For slabs and ellipsoids this is known; the argument below covers them too.) Use the same \(r_0,\delta_i,A(r),W,V,B\), and \(X=A(r)\omega\), \(r>0\), \(\omega\in S\). The radial derivative \(rA^{-1}\omega\) has squared length \(V\) and is orthogonal to \(A\eta\), \(\eta\perp\omega\). The volume density is \(WV\), and by the identity in the proof of Lemma 3(c) \(|\nabla U|^2WV=W(|u_r|^2+\sum_{i<j}\frac{r^2}{d_id_j}|L_{ij}u|^2)\) for \(u(r,\omega)=U(A(r)\omega)\). So \((\Delta_X-\lambda)U=0\) is exactly \(\mathcal Mu=0\) with \(\zeta=0\).

**Proposition 6′.** For \(\lambda=0\) or \(|\arg\lambda|\le2\pi/3\), and \(Y\in\mathcal H_n\), \(\|Y\|=1\), there is a smooth \(U^\lambda_Y\) on \(\mathbb R^p\) with \((\Delta-\lambda)U^\lambda_Y=0\), \(U^\lambda_Y(A(r_0)\omega)=Y(\omega)\), \(\sup_{|X|\le A}|U^\lambda_Y|\le C_Ae^{C_AM}\), \(M=\max(1,|\lambda|^{1/2},n)\), continuous in \(\lambda\neq0\).
*Proof.* Use Proposition 4 and Lemma 5 with \(\zeta=0\), and \(U(A(r)\omega)=\sum_ku_k(r)(\omega)\). The map \((r,\omega)\mapsto A(r)\omega\) is a diffeomorphism of \((0,\infty)\times S\) onto the complement of \(F'=\{X_i=0\,(i\in I_*),\sum_{\delta_i>0}X_i^2/\delta_i\le1\}\). If \(m_*\ge2\), \(F'\) has codimension at least 2. If \(m_*=1\), the reflection argument applies, and the singular set is \(\{r=0,\omega_1=0\}\), i.e. \(\{X_1=0,\sum_{i\ge2}X_i^2/\delta_i=1\}\), a closed submanifold of codimension 2 (empty for \(p=1\)). Then argue as in Proposition 6: on \(\mathcal H_k\) the sup norm costs only a polynomial factor in \(k\); (3.3) gives \(W^{1,2}\); and \(U(X)e^{i\sqrt\lambda\tau}\) is harmonic, which gives the sup bound. \(\square\)

If \(l=0\) (ellipsoid), take \(\lambda=0\): \(U^0_Y\) is harmonic on \(\mathbb R^p\) with trace \(Y(\omega)\) and bound \(C_A^{n+1}\). If \(l\ge1\), let \(\kappa=2j+\epsilon\), \(\epsilon\in\{0,1\}\), and \(\mathsf S_\epsilon(\lambda,\tau)=\sum_i\frac{(-\lambda)^i\tau^{2i+\epsilon}}{(2i+\epsilon)!}\), that is \(\cos\sqrt\lambda\tau\) or \(\sin(\sqrt\lambda\tau)/\sqrt\lambda\). Then \(\partial_\tau^2\mathsf S_\epsilon=-\lambda\mathsf S_\epsilon\) and \(|\mathsf S_\epsilon|\le(1+|\tau|)e^{|\lambda|^{1/2}|\tau|}\). With \(K=n+\kappa+1\), \(\Lambda=K^2\),
\[
 G(X,t)=(-1)^j\kappa!\;\mathsf L_j\bigl[\lambda\mapsto U_Y^\lambda(X)\,\mathsf S_\epsilon(\lambda,v\cdot t)\bigr]
\]
is harmonic, has trace \(Y(\omega)(v\cdot t)^\kappa\) at \((A(r_0)\omega,t)\) by Lemma 7, and is bounded on balls by \(\kappa!\,\Lambda^{-j}e^{C_AK}\le K\,e^{C_AK}\), as in Proposition 9.

For entire \(f\) write \(f(A(r_0)y,t)=\sum t^\alpha f_{\alpha,s}(y)\). On \(S\), \(\sum_sf_{\alpha,s}=\sum_{n,j}b_{\alpha,n,j}Y_{n,j}\), and only \(s\ge n\) contribute to degree \(n\), so \(|b_{\alpha,n,j}|\le\sum_{s\ge n}\varrho^{-s-|\alpha|}\sup|f|\le2\varrho^{-n-|\alpha|}\sup_{|y|,|t_i|\le\varrho}|f(A(r_0)y,t)|\) for \(\varrho\ge2\). Polarise and sum as in §6. This proves case B. \(\square\)

## 8. Cases C and D

**D.** Let \(q=Q+\gamma\) with \(Q=\sum_{j\le m}a_j^2x_j^2\), \(\gamma>0\). Put \(\tilde f(y)=f(iy)\). Case B for \(Q-\gamma\) gives \(\tilde f=(Q-\gamma)\tilde g+\tilde h\). Substituting \(y=-ix\): \(f(x)=(-Q(x)-\gamma)\tilde g(-ix)+\tilde h(-ix)\), and \(\tilde h(-ix)\) is harmonic because \(\Delta\) only changes sign.

**C.** Let \(q=Q\) be homogeneous. Let \(f=\sum f_N\) be the homogeneous expansion. The map \(g\mapsto\Delta(Qg)\) on homogeneous polynomials of degree \(N-2\) is injective: if \(Qg\) is harmonic of degree \(N\), it is orthogonal on \(S^{d-1}\) to \(g\), whose restriction has degree \(\le N-2\), so \(\int Q|g|^2=0\) and \(g=0\). So it is bijective and \(f_N=Qg_{N-2}+h_N\) with \(h_N\) harmonic. As \(h_N\perp g_{N-2}\), Theorem 3 of the source (\(\langle x_1^2g,g\rangle\ge\frac{\pi^2}{4(m'+2d+1)^2}\langle g,g\rangle\) for \(g\) homogeneous of degree \(m'\)) gives
\(a_1^2\frac{\pi^2}{4(N+2d)^2}\|g_{N-2}\|\le\|f_N\|\) in \(L^2(S^{d-1})\). The loss is polynomial in \(N\), so \(g=\sum g_{N-2}\) and \(h=\sum h_N\) are entire.
(For the real trace alone Theorem 3 is not needed: \(\{q=0\}=\{x_1=\dots=x_m=0\}\), and with \(f_0(x_{m+1},\dots,x_d)=f(0,\dots,0,x_{m+1},\dots,x_d)\) the series \(h=\sum_k(-1)^k\frac{x_1^{2k}}{(2k)!}\Delta^kf_0\) is entire, harmonic, and equals \(f\) there. It converges since \(\sup_{|x|\le A}|\Delta^kf_0|\le C(2k)!\,\varepsilon^{2k}\) for every \(\varepsilon>0\) by Cauchy's estimates.) \(\square\)

This completes the proof of the Theorem.

---

## What a referee should check first

1. **Lemma 2** (the intertwining \(\mathsf H_i\mathcal T=\mathcal T\mathcal O_i\)), including the normalisation (2.2). This is the step that makes the second frequency harmless.
2. **Proposition 4**: the weight is flat up to degree \(N\sim M\), so that the band terms of size \(|\lambda|\) are only hit in degrees where the angular energy dominates; and coercivity uses the same degenerate weight \(V\) in Lemma 3(b),(c) down to \(r=0\).
3. **Regularity across the focal set** in Proposition 6, in particular \(m_*=1\), where \(r=0\) is a fold and the parity condition in \(\mathfrak H\) is essential.
4. **Lemma 7 / Proposition 9**: exact extraction although the contour is not closed, and the cancellation of powers of \(K\).

## What was checked by computer

- `verify_exact.py` (exact, sympy): formula (1.1) for \(p=1,2,3\) at random rational points; Lemma 2 coefficientwise with symbolic \(\lambda,\zeta\) for \(p=1\) (\(n\le1\)), \(p=2\) (\(n\le4\)), \(p=3\) (\(n\le3\)), \(p=4\) (\(n\le2\)); the identities for \(\Phi\) and \(\Theta\); Lemma 8 with its bound for \(p\le3\), \(n\le2\), \(k\le3\), \(\kappa\le5\); the elliptic coordinates of §7 for \(p=2,3\). Expected last line: `ALL EXACT CHECKS PASSED`.
- `verify_numeric.py` (floating point, illustration only): for \(p=2\), \(A=(1,1.7)\), \(\lambda=9e^{1.9i}\), \(\zeta=0.55e^{0.7i}\), the function \(H\) is built from (3.4) and satisfies \((\Delta+\zeta^2)H=0\) by finite differences inside, across the focal set, across the wall and outside, with the stated trace; for the parabola times a line the double contour reproduces the traces \(\xi^2\), \(\xi t^2\), \(\xi^2t^2\) at a test point to about 11 digits. Running time about five minutes.

## Literature search (22 December 2026)

Searched: web (three queries), arXiv API (author Render; "entire data" with Dirichlet), OpenAlex, Crossref, Zenodo, zbMATH Open (seven title-word queries; several zbMATH queries returned "not found" and one OpenAlex and Crossref query failed or was rate limited), hexagonmath.org search (four queries). OpenAlex citing lists: none for arXiv:2404.16735, two for arXiv:2209.03134, six for arXiv:1602.02837. No solution without order restriction was found for paraboloids of dimension at least three, for ellipsoidal cylinders, or for paraboloids with flat directions. Citing papers were seen by title only (for example Gardiner–Render, *Harmonic extension through cylindrical and conical surfaces*, 2024). An empty result is weak evidence.

---

## Remarks added after the review

An independent AI referee rederived every item by hand and found **no gap**; it judges the theorem correct in every
case ([report](../aldazrender-review/REPORT.md)). This is one reader's hand check plus floating-point tests, not a
formal verification and not human peer review.

1. **Constants.** In Proposition 4 the coercivity constant C₀ does not depend on the weight S, and in Lemma 5 the loss
   in the weight does not depend on the starting exponent; both facts are used and should be stated.
2. **Lemma 7** is applied only at wall points, where the integrand is entire in λ; its growth hypothesis holds there.
3. **Decisive bound (Proposition 9), recounted by the referee.** With K = n+2k+κ+p+1, Λ = C₁K², j = k+2e: the moment
   bound is 8^j K^{2k+2e+κ}, the ζ-circle gives K^{−(κ−2e)}, the λ-contour gives Λ^{−j}e^{O(K)}; all powers of K
   cancel, leaving C_A^{n+2k+κ+1} with no factorial. The contours do not depend on the ball, so one series works on
   all of ℂ^d.
4. **The solution is not the polynomial one.** For polynomial data the contour solution G differs from the polynomial
   harmonic solution by a nonzero entire harmonic function vanishing on the quadric (for data ξ² on parabola × line
   in ℝ³: 0.0638 against 1.4 at one point; the difference was matched to a residue sum over the Dirichlet
   resonances). This matters: the polynomial solutions grow factorially (for data ξ^N, |h|^{1/N} is 2.8, 4.7, 6.6,
   12.2 at N = 8, 16, 24, 48), so summing them fails for general entire data, while the contour solutions stay at
   1.05–1.19 for N = 8–24. No uniqueness is claimed.
5. **Wording.** In §1, "scaling" means only that q is divided by a constant. The normal forms use rotations and
   translations only, so the Laplacian is unchanged.
6. **Outside input.** Only Theorem 3 of the source (used in case C) is taken without proof; it was not rechecked.
7. **Priority.** Nothing found in arXiv, OpenAlex, Crossref, zbMATH, Zenodo or web searches; weak evidence. Gardiner
   and Render treat circular cylinders (extension of harmonic functions vanishing there); their 2018 survey, seen in
   abstract only, cites entire solutions only for order below 1 and treats ellipsoidal cylinders as a conjecture.
8. **Literature search of the author.** The author's list mentions four queries to hexagonmath.org's search page; this
   project's rules were changed afterwards to exclude automated queries there, and the referee made none.

## Remarks added after the second review

A second independent AI referee rederived every displayed identity and estimate by hand, in every normal form, and
found **no gap** ([report](../aldazrender-review2/REPORT.md)). Its verdict and line-by-line check were written before
it opened the first referee's folder or the remarks above; the two referees have no mathematical disagreement. This
is not human peer review.

1. **Verdict by case.** A (parabola, elliptic paraboloids, with or without flat directions): correct. B (slab,
   ellipsoidal cylinder, ellipsoid): correct; the ellipsoid case gives back the theorem of Khavinson and Shapiro.
   C (homogeneous q, including x₁² alone): correct. D (no real zeros): correct. The growth estimate (Propositions 4,
   6, 9): correct, the bound is C_A^{N+1}. The list of normal forms is complete (q = x₁, products and cones fall
   outside Definition 1 of the source), and division by q is legitimate in every case.
2. **Where a factorial could hide (Proposition 9).** All powers of K cancel; the contour stays in a region where the
   solution exists for every degree by coercivity, so no small denominators appear; the loss in Proposition 4 is
   e^{CM}, with M of the size of the degree.
3. **Scope (for any public wording).** The source's Theorem 2 also bounds the order of h by the order of f. This text
   proves existence with no order bound, and says so; whether the order can be controlled for data of larger finite
   order is still unanswered. The headline should keep the words "existence" and "no order bound".
4. **Theorem 3 of the source** is quoted in case C without proof (the source proves it through a zero estimate
   stated for n ≥ 3 but applied for n ≥ 1). The second report, Section 4, gives a short self-contained replacement,
   and the inequality held in its numerical check. Remark 6 above ("not rechecked") is superseded by this.
5. **A citation to add.** D. Khavinson, E. Lundberg and H. Render (arXiv:1602.02837, concluding remarks) conjecture
   that for arbitrary entire data on ellipsoidal cylinders *every* solution is entire. This text gives one entire
   solution, not that stronger statement.
6. **Numerics by the second referee** (own code, 230–700 bit floating point, p = 2 only; illustration, not proof).
   ℝ³, round paraboloid and circular cylinder, degrees 20–40: trace errors at most 5·10⁻⁵⁹. ℝ⁴, paraboloid × line,
   full double contour, degrees 5–28: at most 9·10⁻²⁹. ℝ³, elliptic sections, degrees 8–30: at most 10⁻²⁴, and the
   equation also holds across the focal set. The N-th roots of the sampled sizes stay flat as the degree grows. For
   the infinite-order datum exp(exp(x₁/2) − 1) the series summed to degree 36 has last term 9·10⁻¹⁸ and trace error
   2·10⁻²¹. The coordinating session reran two of the shorter scripts. Some early runs of the referee exceeded the
   project's fifteen-minute rule and were stopped and split by it.
7. **Not checked:** p ≥ 3 numerically (it rests on the hand derivation and, for Lemma 2, on the author's exact
   script); the Gardiner–Render paper, the journal version of the source and the citing papers (titles only).
