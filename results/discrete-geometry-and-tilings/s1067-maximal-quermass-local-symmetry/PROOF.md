# Nonlinear local symmetry from maximal quermassintegrals of sections

Research draft, 18 December 2026. The conclusion holds in a fixed $C^2$ neighborhood of a ball. No global answer for arbitrary convex bodies, or assertion for a prescribed anisotropic mixed-volume functional, is made.

[Makai–Martini–Ódor, *Maximal sections and centrally symmetric bodies*, Mathematika 47 (2000), 19–30, Problem 3.10](https://www.renyi.hu/~makai/maxsect.pdf#page=10) ask whether origin symmetry follows if the central section maximizes the quermassintegral $W_\ell$ among parallel sections for every direction, for $1\le\ell\le d-2$. Their volume case is already global. [Makai–Martini (2012), theorem in Section 3](https://arxiv.org/pdf/1507.01467#page=3) treat all indices around a ball infinitesimally: a family satisfying maximality has an even first parameter derivative of its radial function at the ball. This is not a conclusion that a given body in an open neighborhood is symmetric. [Stephen, Theorem 1](https://arxiv.org/pdf/1803.01506#page=2) proves the unrestricted polytopal case for perimeter ($\ell=1$). Here the nonlinear perturbation estimate gives a true open neighborhood, using only the radial second jet even for the higher indices.

**Theorem.** Let $d\ge k+1\ge3$, and $1\le\ell\le k-1$. For every origin-centered ball there is a radial $C^2$ neighborhood of that ball such that the following holds. If $K$ belongs to the neighborhood and, for every $k$-dimensional linear subspace $S$, the intrinsic $W_\ell$ of $K\cap S$ is maximal among its parallel $k$-sections, then $K=-K$. It suffices that the intrinsic $W_\ell$ have zero first derivatives at the central section in every transverse translation direction.

More quantitatively, in the hyperplane case $d=k+1$, set $s=(d-2)/2$ and let $r$ be the radial function of $K$. Using the ordinary intrinsic $W_\ell$ on each hyperplane, with its ambient Euclidean metric, put
\[
 H_\ell(r)(u)=\left.\frac{d}{dt} W_\ell\big((K\cap(u^\perp+tu))-tu\big)\right|_{t=0}.
\]
Then in such a neighborhood
\[
 \|r-r(-\,\cdot)\|_{H^1(\mathbb S^{d-1})}
                       \le C\|H_\ell(r)\|_{H^s(\mathbb S^{d-1})}.          \tag{1}
\]
For $k<d-1$ the qualitative conclusion follows by restricting to every $(k+1)$-dimensional linear subspace, since each parallel family considered there is a subfamily of the original one. Thus we prove the hyperplane case. Rescale to the unit ball.

## 1. A radial second variation involving only first jets of the variations

Fix $u$, write $V=\mathbb S^{d-1}\cap u^\perp$, and denote by $J(r_V)$ the intrinsic $W_\ell$ of the radial body in $u^\perp$ with profile $r_V$. Profiles close to $1$ in $C^2$ give positively curved bodies, as do their central sections. In this section first use smooth profiles. Write $h(n)=\max_{x\in V}r_V(x)(x\cdot n)$ for the support function, with $n\in V$, and denote its unique maximizer by $x=x(n)$. Conversely
\[
  n(x)=\frac{r_V x-\nabla_Vr_V}{(r_V^2+|\nabla_Vr_V|^2)^{1/2}} .
\]
This is the Gauss diffeomorphism in radial variables. For $c=x\cdot n(x)>0$, differentiating the envelope at fixed $n$ gives
\[
 D_r h[f] (n)=c f(x),\qquad
 D_r^2h[f,g] (n)=
    \left\langle \nabla_x\big(f(x)(x\cdot n)\big),
    M^{-1}\nabla_x\big(g(x)(x\cdot n)\big)\right\rangle,                   \tag{2}
\]
where in the gradients $n$ is held fixed and $M=-\nabla_x^2(r_V(x)(x\cdot n))$ at the maximizer. The matrix $M$ is positive definite on $T_xV$ by positive curvature, and near the sphere it is uniformly positive. To see the second formula, differentiate the vanishing $x$-gradient of the envelope objective in direction $g$; it gives the maximizing-point variation $M^{-1}\nabla_x(g(x)(x\cdot n))$. Then differentiate $D_rh[f]$. The first spherical normal-variable derivative of $D_rh[f] (n)$ uses only $f,\nabla_V f$ and the derivative of the inverse Gauss map, hence coefficients depending on the second jet of $r_V$.

For completeness, the support-coordinate variations of $W_\ell$ can be described by the mixed area density. Put $j=k-1-\ell$ and $A=\nabla_n^2h+h I$ on $T_nV$. In the standard normalization $W_\ell=V(K[k-\ell],B[\ell])$, its first differential in support direction $b$ is a fixed positive constant times $\int_V b\,\sigma_j(A)\,dn$: this is the mixed-volume first variation with $j$ copies of $A$ and $\ell$ identity matrices in the area measure. For $j=0$ the weight is constant. When $j\ge1$, the second variation in support directions $a,b$ is that same positive constant times
\[
 \int_V a\,T_{j-1}(A):(\nabla_n^2 b+b I)\,dn
   =\int_V\left[-T_{j-1}(A)(\nabla_n a,\nabla_n b)
                         +ab\,\operatorname{tr} T_{j-1}(A)\right]\,dn,   \tag{3}
\]
where $T_{j-1}=D_A\sigma_j$. For $j=0$ the second support variation is zero. The tensor $A$ is Codazzi on a unit sphere: the commutator of third derivatives of $h$ is canceled by that of $h I$. The Newton tensor of a Codazzi tensor has zero divergence. In its alternating-index expansion, each term differentiating a factor of $A$ cancels by exchanging the differentiated index with the first index of that factor, using Codazzi and antisymmetry. This proves the integration by parts in (3).

Now use (2) and the chain rule to compute $DJ$ and $D^2J$ in radial variables. For $D^2J$, apply (3) with $a=D_rh[f], b=D_rh[g]$ and add the first support differential evaluated at $D_r^2h[f,g]$. Pull both integrals back from $n$ to $x$ by $n(x)$. Every coefficient is a smooth function of the profile's second jet and of the angular incidence $(u,x)$, uniformly for $r$ in a sufficiently small $C^2$ neighborhood of $1$. In particular $A$ is the derivative of $n\mapsto r_V(x(n))x(n)$ as a tangent-space endomorphism, and the Gauss Jacobian, $A$, and the inverse derivatives of the Gauss map require only the second jet of $r_V$; no derivatives of $A$ are used after (3). We obtain
\[
 \begin{split}
 DJ(r_V)[f]&=\int_V w_r(u,x) f(x)\,dx,\\
 D^2J(r_V)[f,g]&=\int_V \mathcal B_r(u,x)
                 \big((f,\nabla_Vf),(g,\nabla_Vg)\big)\,dx,              \tag{4}
 \end{split}
\]
with $w_r>0$ and bilinear coefficient $\mathcal B_r$. At the ball $w_1$ is a positive constant. This explicit chain-rule description will be used only for the smooth dependence of these coefficients on the radial second jet.

## 2. Exact offset linearization and Sobolev perturbation

For the radial function $r_t$ of the section after translation back by $tu$, directions $x\in V$ can be written as
\[
 t=r(x\cos\psi+u\sin\psi)\sin\psi,\qquad
 r_t(x)=r(x\cos\psi+u\sin\psi)\cos\psi .
\]
For small $|t|$ this equation solves uniquely near $\psi=0$, uniformly in $(u,x)$, since $r>0$. It describes the radial boundary in the translated slice (which contains the sliced origin for small $t$). Hence $\partial_t r_t|_0=q_r(u,x)=\nabla r(x)\cdot u/r(x)$. Consequently
\[
 H_\ell(r)(u)=DJ(r_V)[q_r],\quad
 D H_\ell(r)[f] (u)=D^2J(r_V)[f,q_r]
              +DJ(r_V)\!\left[\frac{\nabla f\cdot u}{r}
                               -\frac{f\,\nabla r\cdot u}{r^2}\right].  \tag{5}
\]
By (4), this last derivative is a sum of equatorial averages of $f$ and the components of its spherical gradient as an ambient vector, with coefficients smooth in the radial second jet. In particular $\nabla_V q_r$ costs at most two radial derivatives. At the ball, $q_1=0$ and (5) becomes the positive constant $w_1$ times
\[
                            \mathcal L f(u)=\int_V \nabla f(x)\cdot u\,dx.             \tag{6}
\]

We record why (5) gives the required Sobolev smallness without additional radial derivatives. Extend each coefficient from the incidence $x\perp u$ smoothly in the normal variable by substituting $\widehat u=(I-xx^\top)u/|(I-xx^\top)u|$ for $u$ in the formulas, and use a smooth cutoff supported near unit $u$ and $x\cdot u=0$ on which the denominator is bounded below. Here $u$ can be regarded as an ambient vector in a fixed box. The section tangent projections and all the inverse matrices in (2) and (4) are smooth in $(x,\widehat u)$ and the second jet; these inverses can equally be taken in ambient coordinates by extending by the identity on the orthogonal complement of the tangent space. On a fixed bounded second-jet neighborhood, every derivative of the extended coefficients in the ambient $u$ variable is Lipschitz in that jet, uniformly in $x$. In particular the difference from the ball coefficients is $O(\|r-1\|_{C^2})$ in each of these norms.

For any coefficient with these bounds, take a periodic Fourier series in the ambient normal box after a cutoff. Each coefficient then separates into a sum $a_\nu(x)e^{\mathrm{i}c\nu\cdot u}$ with $\|a_\nu\|_\infty$ bounded by its finite derivative bound times $(1+|\nu|)^{-N}$ for arbitrarily large fixed $N$, by integration by parts only in the normal variable. The unweighted Funk transform $F:L^2(\mathbb S^{d-1})\to H^s(\mathbb S^{d-1})$ has spherical harmonic eigenvalues $C_j^{(d-2)/2}(0)/C_j^{(d-2)/2}(1)$, zero for odd $j$ and of size comparable to $(1+j)^{-s}$ for even $j$. Multiplication by $e^{\mathrm{i}c\nu\cdot u}$ costs at most polynomial growth on $H^s$, so each separated series gives a weighted Funk bound $L^2\to H^s$ with the asserted smallness. Apply this to each function $f$ and $(\nabla f)_j$ in (5) to conclude
\[
         \|D H_\ell(r)-w_1\mathcal L\|_{H^1\to H^s}
                               \le C\|r-1\|_{C^2}.                       \tag{7}
\]

The formulas and estimates extend from smooth profiles to $C^2$ profiles. In particular for a $C^2$ radial profile, the small-offset profiles $r_t$ obtained by the displayed implicit equation are $C^2$ in the spatial variables and depend continuously in that topology on $r$ and $t$; their first $t$ derivative is continuous in the spatial $C^1$ topology. Smoothly approximate $r$ in $C^2$, preserving the neighborhood of positive curvature. For these approximations the derivative of section $W_\ell$ at any sufficiently small offset is the first formula in (4) with the corresponding profile and its $t$ derivative. It converges uniformly in offset and direction by the second-jet formula and compactness. The section quantities themselves converge (or use the continuous area/mixed-volume support formulas). The fundamental theorem of calculus then gives the derivative for the original body and exactly the first identity of (5). Finally the fundamental-theorem difference identity along a segment of radial profiles, using the second formula of (5), passes to the $C^2$ limit in $H^s$ by the same separated coefficient estimates. Thus (7) can be used on such segments without assuming third derivatives.

## 3. Coercivity on the odd part

The original Makai–Martini–Ódor transform in (6) acts on degree $j$ by the derivative at zero of the normalized Gegenbauer polynomial; this follows by differentiating the spherical mean over the latitude $x\cdot u=t$. For odd $j=2p+1$ its eigenvalue has absolute value comparable to $(1+j)^{1-s}$: use $(C_j^\gamma)'(0)=2\gamma C_{j-1}^{\gamma+1}(0)$ and the explicit values and gamma ratios, with $\gamma=(d-2)/2=s$. Every odd eigenvalue is nonzero. Therefore
\[
                    \|f\|_{H^1}\le C\|\mathcal L f\|_{H^s}
                         \qquad(f\text{ odd}).                          \tag{8}
\]
Let $\bar r(x)=(r(x)+r(-x))/2$ and $f=r-\bar r$. The even radial profile has $H_\ell(\bar r)=0$, as its parallel section sizes are even in the offset. Along the straight segment $\bar r+\tau f$, all profiles remain in the specified $C^2$ neighborhood. By (7) and the difference identity,
\[
 \|H_\ell(r)-w_1\mathcal L f\|_{H^s}
                  \le C\|r-1\|_{C^2}\|f\|_{H^1}.
\]
Apply (8) and absorb the right-hand error by choosing a fixed sufficiently small neighborhood. This proves (1); in particular zero central offset derivatives force $r$ to be even.

For general $k$, intersect with an arbitrary $(k+1)$-dimensional linear subspace; its radial restrictions retain the same $C^2$ control since the great spheres are totally geodesic. For each $k$-plane in that subspace apply the proven hyperplane assertion, testing the one offset direction inside the subspace. Every resulting $(k+1)$-dimensional section is centrally symmetric about zero, so the original radial function is even as well.
