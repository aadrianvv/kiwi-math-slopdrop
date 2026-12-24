# Local rigidity of symmetric homothetic floating bodies, uniformly at endpoint scales

Research draft. Proposed proof, pending independent review.

## 1. Statement and comparison

Use the absolute-volume convention: for a convex body \(K\subset\mathbb R^n\), \(K_\delta\) is the intersection of closed halfspaces omitting volume at most \(\delta\) of \(K\). Write \(B\) for the Euclidean unit ball and \(S=S^{n-1}\) for its sphere. If \(K=-K\) and \(0<\delta<|K|/2\), the intersection is origin-symmetric and contains a neighborhood of zero. Thus if it is homothetic to \(K\), it equals \(cK\) with \(0<c<1\).

**Theorem.** Suppose \(n\ge3\), \(K=-K\), \(0<\delta<|K|/2\) and \(K_\delta=cK\).

* **A.** For each \(c_0<1\), if \(c\le c_0\) and \((1-\epsilon)B\subset K\subset(1+\epsilon)B\) for sufficiently small \(\epsilon=\epsilon(n,c_0)>0\), then \(K\) is an ellipsoid. This neighborhood is uniform down to \(c\downarrow0\), and no regularity of \(K\) is assumed. Equivalently one can impose a fixed positive lower bound on \(\delta/|K|\), with no separation from \(1/2\).
* **B.** If the support function \(h_K\) satisfies \(\|h_K-1\|_{C^2(S)}\le\eta(n)\) for sufficiently small \(\eta(n)>0\), then \(K\) is an ellipsoid, **uniformly for every** \(0<c<1\).

In either part the neighborhood condition may be imposed after an invertible linear map \(T\), since \((TK)_{|\det T|\delta}=T(K_\delta)\). We do not claim a uniform Hausdorff neighborhood as \(c\uparrow1\), or unrestricted global rigidity.

For the problem see [Schütt and Werner (1994)](https://doi.org/10.1007/BF01264033) and [Werner and Ye, pp. 1–4](https://arxiv.org/pdf/0911.0642); small-cut rigidity with a threshold depending on \(K\) does not supply the uniformity above. [Alfonseca, Nazarov, Ryabogin, Stancu and Yaskin, Theorem 1.1](https://inmabb.criba.edu.ar/revuma/pdf/v69n1/v69n1a07.pdf#page=2) establish a planar symmetric Hausdorff-neighborhood theorem for densities in any compact subinterval of \((0,1/2)\). Here the dimension is higher, and the two endpoint regimes require different arguments. Symmetry is essential to A: the nonsymmetric examples of their Theorem 1.2 in the plane and of the [companion draft](PROOF.md) in higher dimensions approach \(c=0\). The proof below is independent of the companion.

## 2. Zonal estimates

Use ordinary surface measure \(\sigma\). Denote by \(P_j^{(d)}\) the zonal spherical harmonic polynomial of degree \(j\) in ambient dimension \(d\), normalized to 1 at 1. Put
\[
 A(c)=\kappa_{n-1}(1-c^2)^{(n-1)/2},\qquad
 C_c\phi(u)=\int_{u\cdot v\ge c}\phi(v)\,d\sigma(v),
\]
where \(\kappa_k\) is the \(k\)-dimensional unit ball volume. On degree \(m\ge1\), \(C_c\) acts by
\[
                     A(c)P_{m-1}^{(n+2)}(c).                     \tag{1}
\]
Indeed the latitude mean at \(u\cdot v=t\) acts by \(P_m^{(n)}(t)\), by averaging over rotations fixing \(u\). The spherical harmonic equation is
\((1-t^2)P''-(n-1)tP'+m(m+n-2)P=0\);
differentiating gives \(P'=\frac{m(m+n-2)}{n-1}P_{m-1}^{(n+2)}\), using the equation at 1. Integrating the divergence form on \([c,1]\) with weight \((1-t^2)^{(n-3)/2}\) gives (1).

For odd \(j\ge3\) we claim
\[
 \left|P_j^{(n+2)}(c)\right|<c\quad(0<c<1),\qquad
 \left|(P_j^{(n+2)})'(0)\right|<1,                              \tag{2}
\]
and, uniformly for \(1/2\le c<1\),
\[
 c-P_j^{(n+2)}(c)\ \gtrsim_n\ \min\{1,j^2(1-c)\}.                \tag{3}
\]
In contrast \(P_1^{(n+2)}(c)=c\) identically; this is the affine mode \(m=2\).

The kernel \(P_j^{(n+2)}(u\cdot v)\) is positive semidefinite by the harmonic addition formula, hence remains so on a great \(S^3\). Consequently its expansion
\[
 P_j^{(n+2)}=\sum_{\substack{1\le l\le j\\l\ {\rm odd}}}w_l P_l^{(4)}
\]
has \(w_l\ge0\): test the restricted integral operator on degree \(l\), using orthogonality and the addition formula in dimension four. The coefficients sum to 1 and \(w_j>0\) by polynomial degree. For \(c=\cos\theta\), \(0<\theta<\pi/2\), put \(y=2\theta,\ M=(l+1)/2\). The explicit dimension-four formula, also obtained directly from the differential equation, gives
\[
 \frac{P_l^{(4)}(c)}{c}
 =\frac{\sin((l+1)\theta)}{(l+1)\sin\theta\cos\theta}
 =\frac{\sin(My)}{M\sin y}.
\]
This is a mean of \(M\) unit complex numbers with successive ratio \(e^{2iy}\ne1\), so its absolute value is strictly below 1 for \(l\ge3\).

To treat zero, use the harmonic representation
\[
 P_j^{(d)}(t)=\mathbb E(t+i\sqrt{1-t^2}\,Z)^j,
 \qquad Z\ \text{a coordinate of a uniform point of }S^{d-2}.
                                                                    \tag{4}
\]
This follows by averaging the harmonic homogeneous polynomial \((x_1+ix_2)^j\) over rotations fixing the first coordinate. For \(d=n+2\) the derivative at zero has absolute value \(j\,\mathbb E Z^{j-1}\), starting at \(3/(n+1)<1\) for \(j=3\); the ratio on incrementing \(j\) by two is \((j+2)/(j+n)\) by the spherical moment formula (or one beta integral). This proves (2).

For (3), \(y\le2\pi/3\). If \(My\ge3\), the absolute ratio above is at most \(1/(3\cdot0.4)<1\), since \(\sin y/y\ge3\sqrt3/(4\pi)>0.4\). If \(My\le3\) and \(M\ge2\), then
\[
 1-\left|\frac{\sin(My)}{M\sin y}\right|^2
   =\frac4{M^2}\sum_{a=1}^{M-1}(M-a)\sin^2(ay)
   \ \gtrsim\ M^2y^2,
\]
by taking \(1\le a\le M/2\). Thus the deficit from 1 of the ratio is \(\gtrsim\min\{1,l^2(1-c)\}\) for \(l\ge3\). Differentiating the expansion at 1 gives
\[
 \sum_l w_l l(l+2)=\frac{3j(j+n)}{n+1}.
\]
Removing \(l=1\) costs at most 3, so \(\sum_{l\ge3} w_l l^2\gtrsim_n j^2\). Since \(l\le j\), the minimum for \(l\) is at least \(l^2/j^2\) times that for \(j\). Multiplying by \(c\ge1/2\) proves (3).

## 3. A normalized central-slab equation without active-cut assumptions

Suppose A fails, taking a sequence of nonellipsoids converging to \(B\) with \(0<c\le c_0<1\); we suppress sequence indices. By a linear transformation tending to the identity we may arrange \(|K|=|B|\) and \(\int_K xx^{\mathsf T}dx\) scalar, using the inverse square root of this matrix followed by a scalar normalization. Write \(\rho\) for the radial function of \(K\), and set
\[
 \epsilon=\|\rho-1\|_\infty>0,\qquad f=(\rho-1)/\epsilon.
\]
Thus \(\epsilon\to0\), \(f\) is even, \(\|f\|_\infty=1\), and the constant and degree-two components of \(f\) are \(O(\epsilon)\) in any fixed norm. Indeed volume and second moments are proportional to the integrals of \(\rho^n\) and \(\rho^{n+2}vv^{\mathsf T}\), respectively; expand to first order. Also
\[
                   \operatorname{Lip} f\le C/\sqrt\epsilon.
\]
To see this, \(1/\rho\) is the support function of the polar body between concentric balls of radii \(1\pm O(\epsilon)\). Every supporting point has tangential component \(O(\sqrt\epsilon)\) by Pythagoras. This bounds the derivatives of the support function along great circles wherever they exist, hence its Lipschitz constant, and gives the required bound after inversion and rescaling.

Let \(s(u)>0\) be the unique height such that the cap of \(K\) in direction \(u\) has volume \(\delta\); by strict variation of cap volume through the interior, \(s\) is continuous. By symmetry,
\[
 S_K(u,s(u))=\Lambda:=|K|-2\delta,\qquad
 S_K(u,a)=|\{x\in K:|u\cdot x|\le a\}|.
\]
The ball slab function is denoted by \(S_B(a)\), with derivative \(2A(a)\). From the intersection definition of \(K_\delta=cK\) we get
\[
 s(u)\ge c h_K(u),\qquad
      \rho(u)=\min_{v:\,u\cdot v>0}\frac{s(v)}{c\,u\cdot v}.         \tag{5}
\]
The minimum is attained since \(s\) is continuous and bounded below by \(c(1-\epsilon)>0\). We do not yet replace the inequality by equality.

For \(a\le c_1=(1+c_0)/2\),
\[
             |S_K(u,a)-S_B(a)|\le C\epsilon a.
\]
Indeed bound the former by the corresponding slabs
\((1\pm\epsilon)^n S_B(a/(1\pm\epsilon))\). By (5), at least one height belongs to \([c(1-\epsilon),c(1+\epsilon)]\); hence \(\Lambda=S_B(c)+O(c\epsilon)\). The fixed gap \(S_B(c_1)-S_B(c_0)>0\) forces all heights below \(c_1\). As \(S_B'\) is bounded below there,
\(|s(u)-c|\le C\epsilon(s(u)+c)\), or \(s(u)/c=1+O(\epsilon)\) uniformly.

Define the scalar \(b\) and function \(y\) by
\[
 b=\frac{\Lambda-S_B(c)}{2c A(c)\epsilon},\qquad
 y=b-T_c f,\qquad
 T_c f(u)=\frac{\int_{|u\cdot v|\le c} f(v)\,d\sigma(v)}{2c A(c)} .
\]
Then \(b\) is bounded and
\[
               \frac{s(u)/c-1}{\epsilon}=y(u)+O(\epsilon).         \tag{6}
\]
In fact
\[
 S_K(u,s)=\frac1n\int_S\min\{\rho(v)^n,(s/|u\cdot v|)^n\}\,d\sigma(v).
\]
For \(s=s(u)\) in the estimated range, the integrand including \(1/n\) differs from the ball integrand by \(\epsilon f(v)+O(\epsilon^2)\) when \(|u\cdot v|\le c(1-C\epsilon)\), and by zero above \(c(1+C\epsilon)\), with \(C\) sufficiently large. The intermediate band has measure \(O(c\epsilon)\) and the difference there is \(O(\epsilon)\). The integrated error is \(O(c\epsilon^2)\). Taylor expansion of \(S_B(s)\) at \(c\) gives (6).

The positive operator \(T_c\) has mass \(m(c)=T_c1=O(1)\) for \(0<c\le c_0\). Comparing at two points by the rotation taking one to the other in their span shows \(\operatorname{Lip}y\le C/\sqrt\epsilon\); also \(y\) is uniformly bounded. In (5) the minimizing \(v\) satisfies \(u\cdot v\ge1-C\epsilon\). Thus, with spherical distance \(d\),
\[
 \inf_{d(u,v)\le C\sqrt\epsilon} y(v)-O(\epsilon)
                  \ \le f(u)\le\ y(u)+O(\epsilon).                 \tag{7}
\]

## 4. Compactness, and exclusion of defects at the envelope scale

Write \(\mathcal R_t\) for the latitude probability mean on \(u\cdot v=t\). Each \(T_c\) is a positive weighted integral of these over \([-c,c]\), of total mass \(m(c)\), extending to \(T_0=(n-1)\mathcal R_0\). The operators \(T_c\) form a norm-continuous compact-operator family on \(L^2(S)\) for \(0\le c\le c_0\). Indeed (4) bounds the absolute eigenvalues of \(\mathcal R_t\) on degree \(l\) by
\[
          \mathbb E\big(c_0^2+(1-c_0^2)Z^2\big)^{l/2}=o(1)
\]
uniformly for \(|t|\le c_0\), since \(n\ge3\) gives \(|Z|<1\) almost surely. This permits uniform finite-degree approximation, and each fixed eigenvalue is continuous, including at zero. On even degree \(m\ge2\) the two omitted caps and (1) give the eigenvalue of \(T_c\) as
\[
       -P_{m-1}^{(n+2)}(c)/c,\quad
       \text{interpreted as }-(P_{m-1}^{(n+2)})'(0)\text{ at zero}. \tag{8}
\]

Take a subsequence \(c\to c_*\), \(b\to b_*\), \(y\to y_*\) strongly in \(L^2\), possible by compactness. The oscillation of \(y\) on \(B_S(u,C\sqrt\epsilon)\) tends to zero in measure as a function of \(u\). Here the Lipschitz estimate at exactly this scale is useful. Fix \(\tau>0\) and approximate \(y_*\) in \(L^2\) by a continuous function \(g\). If the oscillation exceeds \(\tau\), then, for all sufficiently small \(\epsilon\) depending on \(g\), some \(v\) in that ball has \(|y(v)-g(v)|>\tau/3\). On a whole ball about \(v\) of radius \(a_\tau\sqrt\epsilon\) the error is at least \(\tau/6\), with \(a_\tau>0\) independent of the approximation, by the Lipschitz bound and uniform continuity of \(g\). Therefore the integral of \(|y-g|^2\) on \(B_S(u,(C+a_\tau)\sqrt\epsilon)\) is at least \(b_\tau\epsilon^{(n-1)/2}\) for some \(b_\tau>0\). Integrating in \(u\) and reversing order bounds the exceptional measure by \(C_\tau\|y-g\|_2^2\). Take the upper limit and then approximate arbitrarily closely.

By (7) and boundedness, \(f-y\to0\) strongly in \(L^2\). Hence \(f_*=y_*\) satisfies
\[
                    f_*=b_*-T_{c_*} f_* .
\]
It is even with zero constant and degree-two components. Its mean gives \(b_*=0\), and (2), (8) imply \(f_*=0\).

To pass to the uniform norm we need just
\[
                       \|T_c^2 f\|_\infty\longrightarrow0.          \tag{9}
\]
For \(|s|,|t|\le c_0\), the probability measure of \(\mathcal R_s\mathcal R_t\) from \(u\) is invariant under rotations fixing \(u\); its last coordinate along \(u\) has law
\[
               st+\sqrt{1-s^2}\sqrt{1-t^2}\, Z
\]
with \(Z\) a coordinate of a uniform point on \(S^{n-2}\), by resolving the second latitude inside the first point's perpendicular space. This \(Z\) has an \(L^1\) density even for \(n=3\). The dilation factors stay bounded away from zero, so the scalar densities form a compact set in \(L^1(\mathbb R)\) by translation and dilation continuity. For fixed \(u\), lifting to rotation-invariant measures gives \(L^1(\sigma)\) densities whose \(L^1\) distances are exactly those of the scalar densities, by latitude disintegration (the surface coordinate density is positive in the open interval). Allowing all \(u\) preserves compactness by rotation continuity. This family is uniformly absolutely continuous with respect to \(\sigma\); since \(|f|\le1\) and \(f\to0\) in measure, its integrals of \(|f|\) tend uniformly to zero. The masses \(m(c)\) are bounded, proving (9).

Finally (7) and positivity give
\[
 y=b-T_c f\ \ge\ (1-m(c))b+T_c^2f-O(\epsilon)\ \ge\ -o(1)
\]
uniformly. The lower bound in (7) now gives \(f\ge-o(1)\); then \(y\le o(1)\) and \(f\le o(1)\), contradicting \(\|f\|_\infty=1\). This proves A. For the density formulation, comparison with balls using \(s\ge c(1-\epsilon)\) shows that \(c\to1\) forces \(\delta/|K|\to0\); conversely for \(c\le c_0<1\) the bound \(s\le c(1+O(\epsilon))\) keeps the relative cap volume bounded below.

## 5. The small-cap endpoint in a uniform \(C^2\) neighborhood

It suffices by A to treat \(1/2\le c<1\). By another linear normalization we may assume
\[
                 h=h_K=1+g,\qquad g_0=g_2=0,\qquad
                 \eta=\|g\|_{C^2(S)}\ll1,
\]
where the subscripts denote harmonic components. Indeed project \(h_K(Mu)-1\), with \(h_K\) extended homogeneously, onto degrees zero and two. The derivative with respect to symmetric \(M\) at the unit ball and \(M=I\) sends \(D\) to \(u^{\mathsf T}Du\), an isomorphism onto those components. The projected map is continuously differentiable for \(h_K\) near 1 in \(C^2\), so the implicit function theorem gives \(M\) near \(I\), and the transformed support function is still close in \(C^2\). Evenness is preserved.

The positive curvature-radius matrix \(\nabla_S^2 h+hI\) implies a smooth normal parametrization with a unique normal at each boundary point (here \(C^2\) regularity suffices). For each \(u\), at the boundary point of \(cK\) with this normal, some sharp defining halfspace for \(K_\delta\) must be active: otherwise by compactness and continuity of \(s\) that point is interior. Its outer normal must equal \(u\). Hence \(s(u)=c h(u)\), so all cap volumes at heights \(c h(u)\) equal \(\delta\).

Put \(h_t=1+t g\), \(0\le t\le1\), \(K_t\) the corresponding convex body. For any \(C^2\) function \(\phi\), write \(X_\phi(v)=\phi(v)v+\nabla_S\phi(v)\). For the cap of \(K_t\) cut at \(c h_t(u)\), use
\[
 \begin{split}
 D_t(u)&=\{v\in S:u\cdot X_{h_t}(v)\ge c h_t(u)\},\\
 J_t(v)&=\det(\nabla_S^2 h_t(v)+h_t(v)I),\\
 A_t(u)&=\operatorname{vol}_{n-1}(K_t\cap\{x:u\cdot x=c h_t(u)\}).
 \end{split}
\]
The derivative of its cap volume in support direction \(\phi\) is
\[
 L_t\phi(u)=\int_{D_t(u)}\phi(v) J_t(v)\,d\sigma(v)
                                      -c A_t(u)\phi(u).            \tag{10}
\]
Indeed surface area is \(J_t\,d\sigma\) in the normal parametrization, and normal velocity is \(\phi\). More explicitly, on a ray \(w\) with boundary normal \(v\), the radial derivative is \(\phi(v)/(w\cdot v)\) by differentiating the minimum defining the radial function, which has a unique minimizing normal. In polar integration the moving endpoint contributes this velocity times \(\rho_t(w)^{n-1}d\sigma(w)\), giving the first term by the radial surface element. The moving plane contributes minus its height velocity times section area. The edge is transverse for each \(c<1\) by strict convexity and the plane meeting the interior; thus the edge has measure zero in either parametrization, and differentiation follows by dominated convergence, with continuous derivative along the path. No uniform transversality at \(c=1\) is used.

The divergence theorem on the cap gives the exact cancellation
\[
                      \int_{D_t(u)} v J_t(v)\,d\sigma(v)=A_t(u)u.
\]
Consequently
\[
 L_t\phi(u)=\int_{D_t(u)}[\phi(v)-v\cdot X_\phi(u)]J_t(v)\,d\sigma(v)
                                             +(1-c)A_t(u)\phi(u). \tag{11}
\]
In particular the first-order jet, not merely the value, can be subtracted at no cost.

Set \(r=\sqrt{1-c}\), \(A=A(c)=A_0\asymp_n r^{n-1}\). We show uniformly in \(c,t\) that
\[
 \begin{split}
 \|(L_t-L_0)\phi\|_2 &\le C_n\eta A\|\phi\|_2,\\
 \|(L_t-L_0)\phi\|_2 &\le C_n\eta A r^2\|\phi\|_{W^{2,2}}.         \tag{12}
 \end{split}
\]
Along the unit-speed shortest arc \(\gamma\) from \(u\) to \(v\) of length \(\beta\), solving the scalar equation for \(\phi\circ\gamma\) gives
\[
 \phi(v)-v\cdot X_\phi(u)
   =\int_0^\beta\sin(\beta-a)
       [\nabla_S^2\phi(\dot\gamma,\dot\gamma)+\phi] (\gamma(a))\,da. \tag{13}
\]
Applying this with \(u,v\) interchanged to \(h_t\) gives
\[
 h_t(u)-u\cdot X_{h_t}(v)=(1-u\cdot v)(1+O_n(\eta)).
\]
Membership in \(D_t(u)\) means the left side is at most \(r^2 h_t(u)\). Thus \(D_t(u)\subset\{\beta\le Cr\}\) and
\[
            D_t(u)\triangle D_0(u)\subset
             \{|1-u\cdot v-r^2|\le C\eta r^2\}.
\]
The latter shell has surface measure \(O_n(\eta A)\) by the latitude density. Since \(J_t=1+O_n(\eta)\), the absolute difference of the two integral kernels in (10), or of the two weights in (11), is bounded by the zonal kernel
\[
 H(u,v)=C\eta\,\mathbf1_{\beta\le Cr}
           +C\,\mathbf1_{|1-u\cdot v-r^2|\le C\eta r^2}.
\]
Both row and column mass are \(O_n(\eta A)\). The divergence identity gives \(|A_t(u)-A|\le C_n\eta A\) as well. Schur's estimate in (10) proves the first inequality of (12).

For the second, use (11) and weight (13) by \(H\). At fixed \(\beta\), average in the initial unit tangent direction. For \(0\le a\le\beta\) the average of \((|\nabla_S^2\phi|+|\phi|)(\gamma(a))\) is the latitude mean at \(u\cdot w=\cos a\), an \(L^2\) contraction by rotation invariance and Jensen. Thus the \(L^2\) norm in \(u\) of the directional average of the absolute jet remainder is at most \(C\beta^2\|\phi\|_{W^{2,2}}\). Integrate in \(\beta\) against the zonal weight, supported at \(\beta\le C r\), of total mass \(O_n(\eta A)\). The multiplication term in (11) already carries \(r^2\). This proves (12).

## 6. Matching the degenerating spectral gap

For \(g=\sum_{m\ge4,\ m\ {\rm even}}g_m\), define
\[
              E_r(g)^2=\sum_m \min(1,m^2 r^2)^2\|g_m\|_2^2.
\]
Split at \(m\le1/r\). For the low part the second bound of (12) applies, since its squared \(W^{2,2}\) norm is at most \(C_n\sum_{m\le1/r}m^4\|g_m\|_2^2\) by the integrated Bochner identity and the spherical eigenvalues \(m(m+n-2)\). For the high part apply the first bound. Together they give
\[
                \|(L_t-L_0)g\|_2\le C_n\eta A E_r(g).
\]
On the other hand (1), (3) give
\[
                        \|L_0g\|_2\ge b_n A E_r(g),\qquad b_n>0,
\]
since the degree-\(m\) multiplier is \(A(P_{m-1}^{(n+2)}(c)-c)\).

The cap volumes for both endpoints of the path are constant in \(u\). If \(\Pi\) removes the mean, then \(\Pi\int_0^1 L_t g\,dt=0\) and \(\Pi L_0 g=L_0g\). Hence
\[
 b_n A E_r(g)\le \left\|\Pi\int_0^1(L_0-L_t)g\,dt\right\|_2
                       \le C_n\eta A E_r(g).
\]
Taking \(\eta\) sufficiently small independent of \(r>0\) forces \(g=0\). This proves B.
