# The small-cap endpoint: local Hausdorff rigidity without symmetry

Research draft. Proposed proof, pending independent review.

## 1. The result

Write \(B\subset\mathbb R^n\) for the unit ball, \(S=S^{n-1}\), and \(K_\delta\) for the intersection of all closed halfspaces omitting volume at most \(\delta\) of a convex body \(K\). We use **absolute** cap volumes. A homothety here has positive scale. We allow an arbitrary homothety center.

**Theorem.** In each \(n\ge2\) there are \(\gamma>0\) and \(c_0<1\) such that
\[
 (1-\gamma)B\subset K\subset(1+\gamma)B,\qquad
 K_\delta=(1-c)p+cK,\qquad c_0<c<1,\qquad 0<\delta<|K|/2
\]
imply that \(K\) is an ellipsoid. Neither smoothness nor symmetry is assumed.

The neighborhood may be imposed after any invertible affine change of variables (rescale \(\delta\) by the absolute determinant). For bodies sufficiently close to \(B\), one can equivalently require that \(\delta/|K|\) be sufficiently small, with a uniform threshold. Indeed if \(K\to B\) and \(\delta/|K|\to0\), comparison with inscribed balls gives \(K_\delta\to B\), hence \(c\to1\); conversely \(c\to1\) forces \(\delta\to0\) by \(K_\delta\subset K\) and \(|K|-|K_\delta|\ge\delta\).

**Corollary.** In \(n\ge3\), there is a single Hausdorff neighborhood of the ball in which every origin-symmetric \(K\) homothetic to \(K_\delta\) for **any** \(0<\delta<|K|/2\) is an ellipsoid. Indeed the range \(0<c\le c_0\) follows from [Theorem A of the symmetric companion](SYMMETRIC.md). In \(n=2\) the present theorem and [Alfonseca, Nazarov, Ryabogin, Stancu and Yaskin, Theorem 1.1](https://inmabb.criba.edu.ar/revuma/pdf/v69n1/v69n1a07.pdf#page=2) give the corresponding statement for origin-symmetric bodies with \(c\) bounded below by any fixed positive number. We make no planar symmetric assertion uniform as \(c\downarrow0\).

For the homothety question see [Schütt and Werner (1994)](https://doi.org/10.1007/BF01264033) and [Werner and Ye, pp. 1–4](https://arxiv.org/pdf/0911.0642). Small-cut rigidity with a threshold depending on the individual body is different from a uniform endpoint neighborhood. The [nonsymmetric counterexamples](PROOF.md) in higher dimensions and the cited planar paper's Theorem 1.2 involve \(c\to0\), not \(c\to1\).

## 2. Two comparisons and the center

Use ordinary surface measure \(\sigma\) on \(S\), and put
\[
 \begin{gathered}
 r=\sqrt{1-c},\qquad A=A(c)=\kappa_{n-1}(1-c^2)^{(n-1)/2},\qquad
 V=V(c)=\int_c^1 A(s)\,ds,\qquad d=(\delta/V)^{1/n},\\
 J=\sigma\{v:u\cdot v\ge c\}=cA+nV,\qquad
 M\phi(u)=J^{-1}\int_{u\cdot v\ge c}\phi(v)\,d\sigma(v).
 \end{gathered}
\]
Here \(\kappa_k\) is the unit \(k\)-ball volume and the identity for \(J\) is the divergence theorem on the ball cap. As \(c\uparrow1\),
\[
 J\asymp_n r^{n-1},\qquad V/(Ar^2)\longrightarrow 2/(n+1),
 \qquad V/(Jr^2)\longrightarrow 2/(n+1).                          \tag{1}
\]
Write \(h=h_K\) and \(\rho=\rho_K\) for the support and radial functions when \(0\in\operatorname{int}K\).

For a homothety as in the theorem the following support inequality is exact:
\[
   J(Mh-h)(u)\ \ge\ nV(d-h(u))+r^2 A\,p\cdot u .                  \tag{2}
\]
Indeed let \(s(u)\) be the unique height cutting volume \(\delta\) in direction \(u\). It is continuous by strict variation of cap volume through the interior. The intersection definition gives \(s(u)\ge c h(u)+r^2p\cdot u\), so the cap at the latter height has volume **at least** \(\delta\); not all directions need be known active. For \(0\le t\le1\) take the body \(K_t=(1-t)B+tK\) and the cap of this body at height
\(c(1+t(h(u)-1))+t r^2 p\cdot u\). This cap contains the corresponding Minkowski combination of the two endpoint caps. By Brunn–Minkowski its volume is at least \(V(1+t(d-1))^n\), with equality at \(t=0\).

The right derivative of the cap volume at zero is
\[
 J M(h-1)(u)-A\big[c(h(u)-1)+r^2 p\cdot u\big].
\]
For completeness, the radial function \(\rho_t(w)\) of \(K_t\) is the minimum of \((1+t(h(v)-1))/(w\cdot v)\) over \(w\cdot v>0\). At \(t=0\) the minimizing \(v=w\) is unique, so the right derivative is \(h(w)-1\) by squeezing, bounded difference quotients following by ball comparison. Polar integration at fixed height \(c\) gives the first term by dominated convergence since \(w\cdot u=c\) is null. The plane motion gives the second term by slicing, since areas at heights tending to \(c\) tend to \(A(c)\) as \(t\to0\), by ball comparison at fixed \(c<1\). Comparing derivatives yields (2). In particular
\[
                            d\le\fint_S h\,d\sigma                \tag{3}
\]
by symmetry of the averaging operator.

A complementary geometric observation is that **every boundary point of \(K_\delta\) has some active defining plane**, by continuity and compactness of the family of sharp cuts. Therefore if an inner ball \(z+R B\subset K\) touches \(K\) at \(z+R u\), the only supporting normal there is \(u\). At the image of the contact under the homothety, the active plane necessarily has normal \(u\). The cap of \(K\) of volume \(\delta\) in this direction contains the cap of the inner ball at depth
\[
                       r^2\big(R+(z-p)\cdot u\big).               \tag{4}
\]
This statement needs no smoothness of \(K\).

Suppose now the theorem fails through a sequence of nonellipsoids with \(K\to B\) in Hausdorff distance and \(c\uparrow1\). We suppress indices. The centers \(p\) belong to \(\operatorname{int}K\), since \(K_\delta\) lies strictly inside \(K\) in every support direction. We claim \(p\to0\). Otherwise pass to a subsequence with \(p\to P\ne0\). For any fixed \(0<t<1/2\), choose the largest ball centered at \(z=-t P/|P|\) contained in \(K\). Its radius tends to \(1-t\), and any contact normal tends to \(-P/|P|\), by the unique contact for the limiting unit ball. From (4) and \(V(1-a)\sim C_n a^{(n+1)/2}\) as \(a\downarrow0\), with \(C_n>0\),
\[
          \liminf d^n\ge(1-t)^{(n-1)/2}(1+|P|)^{(n+1)/2}.
\]
This contradicts (3) as \(t\downarrow0\).

Translate each body by \(-p\); now \(p=0\), \(K\to B\). Apply a linear map tending to the identity to make \(|K|=|B|\) and \(\int_K xx^{\mathsf T}\,dx\) a scalar matrix (inverse square root followed by scalar normalization). Recompute all quantities in these coordinates. With \(p=0\), (4) applied to the largest centered inner ball and (3) show
\[
                       \min_S\rho\le d\le\max_S\rho .             \tag{5}
\]
No centroid condition is required; the degree-one term will be dealt with by the equation itself. Set
\[
 \epsilon=\|\rho-1\|_\infty=\|h-1\|_\infty,\quad
 f=(\rho-1)/\epsilon,\quad g=(h-1)/\epsilon,\quad b=(d-1)/\epsilon .
\]
The equality of norms follows by comparing concentric inner and outer radii. Here \(\epsilon>0\) tends to zero, \(\|f\|_\infty=\|g\|_\infty=1\), and \(|b|\le1\). The mean and degree-two components of \(f\) are \(O(\epsilon)\), by first-order expansion in \(\int_S\rho^n\,d\sigma\) and \(\int_S \rho^{n+2}vv^{\mathsf T}d\sigma(v)\). Also
\[
 \operatorname{Lip}\rho\le C_n\sqrt\epsilon,\qquad
          (M-I)g\ge(nV/J)(b-g).                                  \tag{6}
\]
Indeed \(1/\rho\) is the support function of the polar body between concentric balls of radii \(1\pm O(\epsilon)\), so its supporting points have tangential component \(O(\sqrt\epsilon)\) by Pythagoras, bounding the derivatives on great circles. The second inequality is (2).

## 3. Opposite comparison in the radial variable

We prove, uniformly in \(u\), writing \(R=\rho(u)\),
\[
 (M-I)\rho(u)
 \le \frac{V}{J}R^{1-n}(d^n-R^n)
       +C_n\sqrt\epsilon\, r\, M\!\left(|\rho-\rho(u)|\right)(u).  \tag{7}
\]
It is important that the error involve a **difference**, not \(\|\rho-1\|_\infty\).

Work in \(K/R\) with radial function \(1+q=\rho/R\), so \(q(u)=0\). In coordinates \(y+zu\), \(y\in u^\perp\), write \(z=F(y)\) for its top boundary. On \(|y|\le\sqrt{1-c^2}\le\sqrt2\,r\), put \(a=(1-|y|^2)^{1/2}\), \(w=y+au\), and write \(y+F(y)u=(1+q(v))v\). For all large sequence indices both \(w,v\) are near \(u\), by ball comparison. Their projections differ by at most \(C r|q(v)|\), hence \(|v-w|\le C r|q(v)|\) by the Lipschitz graph chart on this spherical patch. Thus
\[
 |q(v)-q(w)|\le C\sqrt\epsilon\, r\, |q(v)|,
 \qquad |q(v)|\le 2|q(w)|.
\]
Expanding the square root in \(F(y)=\sqrt{(1+q(v))^2-|y|^2}\) gives
\[
 F(y)=a+q(w)/a+O_n(\sqrt\epsilon\, r\,|q(w)|).
\]
Indeed the second derivative with respect to \(q(v)\) is \(O_n(r^2)\), and \(\|q\|_\infty=O(\epsilon)\).

At \(cu\) on the boundary of \(cK/R\), choose an active defining plane. Its normal supports \(K/R\) at \(u\) and therefore has dot product at least \(1-O(\epsilon)\) with \(u\) by the inner ball. The plane is \(z=c+\ell\cdot y\) with \(|\ell|=O(\sqrt\epsilon)\). On the disk above, it is higher than the lower boundary of \(K/R\) for all sufficiently large indices. The cap of \(K/R\) has volume \(\delta/R^n\); ignoring points outside the disk and allowing signed heights inside gives
\[
 \delta/R^n\ge\int_{|y|\le\sqrt{1-c^2}}(F(y)-c-\ell\cdot y)\,dy
 \ge V+J M q(u)-C_n\sqrt\epsilon\,r\,J M|q|(u).
\]
Here the tilt has zero integral by disk symmetry, and \(dy=a\,d\sigma(w)\) on the spherical cap. Rearranging proves (7).

Since \(\operatorname{Lip}\rho\le C\sqrt\epsilon\), (1), (5), (7) give
\[
                (M-I) f\le C_n r^2,\qquad
                (M-I) g\ge-C_n r^2.                             \tag{8}
\]
Multiplying the first by \(1-f\ge0\) and integrating, using preservation of constants, gives
\[
 \langle f,(I-M)f\rangle
 =\frac1{2J}\int_S\int_{u\cdot v\ge c}|f(v)-f(u)|^2\,d\sigma(v)d\sigma(u)
 \le C_n r^2.                                                     \tag{9}
\]
Consequently \(\int_S M(|f-f(u)|)(u)\,d\sigma(u)\le C_n r\) by Cauchy–Schwarz. On dividing (7) by \(\epsilon r^2\), the last term therefore has \(L^1\) norm \(O_n(\sqrt\epsilon)\). Taylor expansion of \(R^{1-n}(d^n-R^n)=n\epsilon(b-f(u))+O_n(\epsilon^2)\) and (6) now give the two comparisons
\[
 \frac{(M-I) f}{r^2}\le\frac{nV}{Jr^2}(b-f)+E,\qquad
 \frac{(M-I) g}{r^2}\ge\frac{nV}{Jr^2}(b-g),
 \qquad \|E\|_1=o(1).                                            \tag{10}
\]
All these estimates hold without prescribing any relative rate between \(\epsilon\) and \(r\).

## 4. Spectral estimates for a shrinking cap

Let \(\lambda_m\) be the eigenvalue of \(M\) on degree \(m\) spherical harmonics. Uniformly for \(1/2\le c<1\),
\[
 1-|\lambda_m|\ \ge\ a_n\min(1,m^2r^2)\quad(m\ge1),\qquad
 \frac{\lambda_m-1}{r^2}\longrightarrow-\frac{m(m+n-2)}{n+1}
                        \quad(m\text{ fixed})                    \tag{11}
\]
with \(a_n>0\). Here and below degree zero has \(\lambda_0=1\).

To prove this, write \(P_j^{(D)}\) for the degree-\(j\) zonal harmonic polynomial in ambient dimension \(D\), normalized at 1. Then
\[
                \lambda_m=(A/J)P_{m-1}^{(n+2)}(c)\quad(m\ge1).
\]
Indeed the latitude mean on \(u\cdot v=t\) acts by \(P_m^{(n)}(t)\), by averaging over the orthogonal group fixing \(u\), including the circle case. Its differential equation
\((1-t^2)P''-(n-1)tP'+m(m+n-2)P=0\)
gives \(P'=\frac{m(m+n-2)}{n-1}P_{m-1}^{(n+2)}\) by differentiation and normalization at 1. Integrating the divergence form with weight \((1-t^2)^{(n-3)/2}\) on \([c,1]\) gives the formula. Now \(J/A=1+\frac{n-1}{n+1}r^2+o(r^2)\) by (1), which together with the derivative formula gives the fixed-\(m\) limit. For \(m=1\), \(0<A/J<1\) by averaging the coordinate \(u\cdot v\); the expansion and compactness yield the asserted lower bound.

For \(j=m-1\ge1\), expand
\[
 P_j^{(n+2)}=\sum_{l=0}^j w_l P_l^{(4)} .
\]
These coefficients are nonnegative: by the addition formula the original zonal kernel is positive semidefinite, so its restriction to a great \(S^3\) remains so. Testing this restricted integral operator against harmonics of each degree proves the sign by orthogonality. Also
\[
       \sum_l w_l=1,\qquad
       \sum_l w_l l(l+2)=3j(j+n)/(n+1)
\]
by values and derivatives at 1. For \(c=\cos\theta\), \(0<\theta\le\pi/3\), \(L=l+1\ge2\),
\[
 P_l^{(4)}(c)=\frac{\sin(L\theta)}{L\sin\theta},\qquad
 1-|P_l^{(4)}(c)|\gtrsim\min(1,l^2\theta^2).
\]
The formula solves the dimension-four differential equation. For \(L\theta\ge3\) its absolute value is bounded away from 1 since \(\sin\theta\ge (3\sqrt3/(2\pi))\theta\). Otherwise use
\(1-|P_l^{(4)}(c)|^2=4 L^{-2}\sum_{a=1}^{L-1}(L-a)\sin^2(a\theta)\),
keeping \(a\le L/2\) where \(a\theta\le3/2\). Since \(\theta\asymp r\) and
\(\min(1,l^2 r^2)\ge(l^2/j^2)\min(1,j^2r^2)\), the weighted second moment gives \(1-|P_j^{(n+2)}(c)|\gtrsim_n\min(1,j^2 r^2)\). This proves (11).

We record two consequences. First, (9) and (11) imply strong \(L^2\) precompactness along the sequence: for every \(N\ge1\) and \(r\le1/N\), the sum of squared \(L^2\) norms of the components of \(f\) above \(N\) is \(O_n(N^{-2})\).

Second, for each fixed \(\alpha>0\), \(k=\lceil\alpha/r^2\rceil\), we have
\[
                       \|M^k\|_{2\to\infty}\le C_{n,\alpha}       \tag{12}
\]
for all sufficiently small \(r\). The squared norm is bounded by
\(\sigma(S)^{-1}\sum_{m\ge0} D_m|\lambda_m|^{2k}\), by the addition formula and Cauchy–Schwarz, with \(D_m=O_n((1+m)^{n-2})\) the harmonic dimensions. Finite harmonic sums suffice first, as \(M\) itself maps \(L^2\) boundedly into continuous functions for each \(r>0\). For \(m\le1/r\), sum the bound \(\exp(-2a_n\alpha m^2)\). For \(m>1/r\), the sum before dividing by \(\sigma(S)\) is bounded by
\[
 (1-a_n)^{2k-2}\sum_{m\ge0}D_m|\lambda_m|^2
                  =(1-a_n)^{2k-2}\sigma(S)/J,
\]
using the Hilbert–Schmidt norm of the cap kernel; this stays bounded by (1).

## 5. Squeezing the limit and transmitting the extremes

Pass to a subsequence with \(f\to f_*\) strongly in \(L^2(S)\), \(b\to b_*\). We claim \(g\to f_*\) strongly as well. Indeed \(h(u)=\max_{v\in S}\rho(v)u\cdot v\), and every maximizing \(v\) lies within distance \(C\sqrt\epsilon\) of \(u\) by the ball sandwich. Thus
\[
      f(u)\le g(u)\le \sup_{\operatorname{dist}(u,v)\le C\sqrt\epsilon} f(v).
\]
The oscillation on these balls tends to zero in measure. To verify this, fix \(\tau>0\) and approximate \(f_*\) in \(L^2\) by a continuous \(\psi\). If the oscillation exceeds \(\tau\), there is \(v\) in the ball with \(|f(v)-\psi(v)|>\tau/3\) for sufficiently small \(\epsilon\), by uniform continuity. On a ball about that \(v\) of radius \(a_\tau\sqrt\epsilon\) the error is at least \(\tau/6\), since \(\operatorname{Lip} f\le C/\sqrt\epsilon\). The radius coefficient \(a_\tau>0\) can be fixed independently of \(\psi\), with only the cutoff on \(\epsilon\) depending on \(\psi\). Hence the integral of \(|f-\psi|^2\) over the ball about \(u\) of radius \((C+a_\tau)\sqrt\epsilon\) is at least \(b_\tau\epsilon^{(n-1)/2}\) for some \(b_\tau>0\). Fubini bounds the measure of exceptional \(u\) by \(C_\tau\|f-\psi\|_2^2\). Pass to the upper limit and approximate arbitrarily closely. Boundedness now proves the claim.

Test (10) against any nonnegative finite sum of harmonics (meaning the function is nonnegative), moving \(M\) to the test function by self-adjointness. By (1), (11) and the common strong limit, the two inequalities have opposite signs and identical limits. Thus
\[
                      \Delta_S f_*=2n(b_*-f_*)
\]
against all finite harmonic sums, since one may add a large constant to a test. The mean and degree-two components of \(f_*\) vanish. The mean gives \(b_*=0\), and \(m(m+n-2)=2n\) only for \(m=2\) among nonnegative integers. Hence \(f_*=0\).

It remains to exclude the sup norm being carried by vanishingly small exceptional sets. For any fixed \(\alpha>0\) let \(k=\lceil\alpha/r^2\rceil\) as above. Iterating (8), using positivity and \(M1=1\), yields
\[
             M^k f-C_n k r^2 \ \le f\le g\le M^k g+C_n k r^2.
\]
Both averages tend uniformly to zero by (12) and the strong \(L^2\) limits. Thus \(\limsup\|f\|_\infty\le C_n\alpha\) for every \(\alpha>0\), contradicting \(\|f\|_\infty=1\). This proves the theorem.
