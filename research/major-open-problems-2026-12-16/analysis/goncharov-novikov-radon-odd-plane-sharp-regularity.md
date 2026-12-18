# Sharp half-integer regularity for rotation-invariant weighted odd-plane Radon transforms

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. This is the independently readable odd-dimensional-plane companion to the [even-dimensional-plane result](goncharov-novikov-radon-even-plane-sharp-regularity.md).

## 1. The two endpoint assertions

Fix \(k\ge0\) and \(d>2k+1\). Parametrize an affine \((2k+1)\)-plane by \(P=L+p\), \(p\perp L\). The weight is rotation invariant if on the incidence manifold \(\{(x,P):x\in P\}\) it depends only on \((|x|,|p|)\); regularity is imposed on the actual function on that manifold. Denote the integral of \(Wf\) over \(P\) by \({\cal R}_Wf(P)\), with Euclidean volume.

**Endpoint support theorem.** Let \(W>0\) be rotation invariant, locally \(C^{k,1/2}\). For every compactly supported \(f\in L^{4/3}(\mathbb R^d)\), if \({\cal R}_Wf(P)=0\) on almost every \(P\) of distance greater than \(s_0\ge0\) from the origin, then \(f=0\) almost everywhere on \(\{|x|>s_0\}\). In particular this is an injectivity theorem on compact \(L^2\) as well. No \(L^1\) endpoint is asserted for these odd plane dimensions.

**Sharpness.** For every such \(k,d\) there is a real nonzero radial \(f\in C_c^\infty(\mathbb R^d)\) and a single strictly positive rotation-invariant \(W\in\bigcap_{0<\alpha<1/2}C^{k,\alpha}\) with \({\cal R}_W f=0\) on every plane. The weight may be made uniformly as close to 1 as desired, and equals 1 when \(|x|\ge1\).

[Goncharov–Novikov, Rotation invariant weighted Radon transforms with non-trivial kernels (2018), p. 2](https://arxiv.org/pdf/1709.09954) explicitly anticipated rotation-invariant positive-weight nonuniqueness on arbitrary \(n\)-planes after proving it for 2-planes; their [separate ray result, Theorem 1](https://arxiv.org/pdf/1711.06163) gives one weight in all \(C^\alpha\), \(\alpha<1/16\), for \(n=1\) in every ambient \(d\ge2\). Thus line nonuniqueness itself is prior, and the ray paper's goal there is not an unsolved yes/no question. The new line scope is the sharp \(1/2\) regularity boundary, with a single counterweight simultaneously below it. For odd \(n\ge3\), this gives both the requested extension of positive-weight nonuniqueness and the sharp boundary. The even-plane companion gives the corresponding integer thresholds \(C^{k-1,1}\) and all lower Hölder exponents for \(n=2k\), so together the examples cover every plane dimension. [Quinto (1983)](https://www.sciencedirect.com/science/article/pii/0022247X83901658) introduced the smooth harmonic/Volterra reduction, used below. The radial correction is in the spirit of Goncharov–Novikov and Boman; we use a continuously accelerating flat primitive and one global correction.

## 2. The critical Abel remainder estimate

We first record the one-dimensional estimate which distinguishes the critical half derivative from a strictly stronger Hölder hypothesis. Set \( \|g\|_{\dot H^{-1/4}}^2=\int_{\mathbb R}|\xi|^{-1/2}|\widehat g(\xi)|^2\,d\xi\). Suppose \(E(r,s)\), \(r>s\), is supported in a fixed compact square, and, for each dyadic \(h\le1\) and \(r-s\asymp h\), it has the bounds
\[
 |E(r,s)|\le C h^\eta,\qquad
 |E(r',s')-E(r,s)|\le C h^\eta (|(r',s')-(r,s)|/h)^{1/2}
 \tag{10}
\]
for displacements \(\le c h\) within a slightly wider comparable strip, where \(\eta>0\). Constants and comparability factors can be fixed. Let \(g\in L^{4/3}(\mathbb R)\) be supported in one interval \(I\) of length \(\delta\le \delta_0\). Then
\[
 \left|\int_{s<r}(r-s)^{-1/2}E(r,s)g(r)\overline{g(s)}\,dr\,ds\right|
 \le C'\delta^\eta \|g\|_{\dot H^{-1/4}}^2.
 \tag{11}
\]
To prove this first take \(g\in L^2\) with compact support. Insert a smooth dyadic partition in \(r-s>0\) with scale factors supported where \(r-s\asymp h\), and write \(T_h\) for the resulting kernel operator. The pointwise kernel bound is \(C h^{-1/2+\eta}\). Every row and column has support length \(O(h)\), so Schur's test gives \(\|T_h\|_{2\to2}\le Ch^{1/2+\eta}\). In either the input or output variable, a translation of distance \(v\) changes the operator by norm at most
\[
 C h^{1/2+\eta}\min(1,(|v|/h)^{1/2}).
 \tag{12}
\]
For \(|v|\le c h\) this follows by the same Schur test and (10), including the smooth derivative of the cutoff and of the power kernel (use the slightly wider strip). For larger \(v\) the triangle inequality and translation invariance of the \(L^2\) norm suffice.

Take smooth homogeneous Littlewood–Paley frequency projections \(P_j\) to annuli \(|\xi|\asymp2^j\) with \(\sum_jP_j=1\) at nonzero \(\xi\), and slightly enlarged smooth projections identically one on their frequency supports. Either enlarged projection has a mean-zero Schwartz convolution kernel at scale \(2^{-j}\). Thus (12), for either side, gives the bound
\[
 C h^{1/2+\eta}\min(1,(h\,2^{\max(j,\ell)})^{-1/2})
\]
for the operator norm between an input \(P_\ell\) block and an output \(P_j\) block, by inserting the enlarged projections and using cancellation on the larger-frequency side. In the weighted quadratic form multiply this by \(2^{(j+\ell)/4}\). For \(x=h\,2^j,\ y=h\,2^\ell\), the resulting coefficient is
\[
 C h^\eta (xy)^{1/4}\min(1,\max(x,y)^{-1/2})
 \le C h^\eta 2^{-|j-\ell|/4}.
\]
This summable convolution estimate and \(\sum_j 2^{-j/2}\|P_jg\|_2^2\asymp\|g\|_{\dot H^{-1/4}}^2\) prove the claim scale by scale. Only \(h\lesssim\delta\) occur in the original quadratic form. Summing \(h^\eta\) gives (11). The same inequality holds by density for \(L^{4/3}\) supported on \(I\): the absolute kernel of each aggregate form is bounded by \(C|r-s|^{-1/2}\), whose quadratic pairings are continuous on \(L^{4/3}\) by one-dimensional Hardy–Littlewood–Sobolev. That inequality also identifies the continuous \(\dot H^{-1/4}\) embedding by the Riesz kernel Fourier identity.

On the other hand
\[
 \operatorname{Re} \int_{s<r}(r-s)^{-1/2}g(r)\overline{g(s)}\,dr\,ds
 = \frac12 \iint |r-s|^{-1/2}g(r)\overline{g(s)}\,dr\,ds
 = c_0\|g\|_{\dot H^{-1/4}}^2
 \tag{13}
\]
with \(c_0>0\), also by the Riesz kernel identity and density. Crucially no pointwise half derivative of a Hölder-\(1/2\) coefficient is invoked.

## 3. Reduction to the Abel principal form and support theorem

First take \(d=2k+2\), so the planes are hyperplanes. Work on \(a\le s\le r\le R\), with \(0<a<R\), \(a>s_0\), \(R\) outside the support. For a spherical harmonic \(Y_\ell\) in the normal coordinate, put \( a_\ell(r)=\int_{S^{d-1}} f(r\omega)\overline{Y_\ell(\omega)}\,d\omega\). Hölder and polar Fubini give \(a_\ell\in L^{4/3}(a,R)\). As in the classical harmonic reduction, polar coordinates in the hyperplane give \(r(r^2-s^2)^{(d-3)/2}dr\) and a subsphere average at angle \(s/r\); the averaging operator is self-adjoint by symmetry of the joint angular measure and its multiplier on degree \(\ell\) harmonics is the zonal polynomial \(Z_\ell(s/r)\), normalized by \(Z_\ell(1)=1\). When \(d=2\), use \(Z_\ell(\cos\theta)=\cos(\ell\theta)\) (the two-direction average). Thus the data imply
\[
 0=F_\ell(s)=\int_s^R (r-s)^{k-1/2} K(r,s)a_\ell(r)\,dr,
 \quad
 K(r,s)=r(r+s)^{k-1/2} Z_\ell(s/r)
 W\bigl(se_d+\sqrt{r^2-s^2}e_1,H(e_d,s)\bigr).
 \tag{14}
\]
The fixed sphere-area factor is suppressed, and \(K(r,r)>0\) uniformly on \([a,R]\). The weight in this formula is a \(C^{k,1/2}\) function of its Cartesian fixed-normal chart variables \((s,y)\), with \(y=\sqrt{r^2-s^2}\) on the indicated path.

Put \(q=r-s\). The \(k\)-th distribution derivative in \(s\) of (14) (no derivative if \(k=0\)), divided by the nonzero constant \(c_k=\partial_s^k q^{k-1/2}/q^{-1/2}\), yields the a.e. equation
\[
 0=\int_s^R q^{-1/2}\bigl(1+E(r,s)\bigr)g(r)\,dr,\qquad
 g(r)=K(r,r)a_\ell(r),\qquad
 E(r,s)=\frac{K(r,s)-K(r,r)+\sum_{\nu=1}^k c_{k,\nu}q^\nu\partial_s^\nu K(r,s)}{K(r,r)}.
 \tag{15}
\]
The \(c_{k,\nu}\) are fixed real Leibniz coefficients. There are no diagonal trace terms: for any derivative of order \(j<k\) of the kernel in (14), the term with no derivatives on \(K\) has order \(q^{k-1/2-j}\), and a term with \(\nu\ge1\) derivatives on \(K\) is bounded by \(Cq^{k-j}\). The latter follows from \(\partial_s^\nu K=O(q^{1/2-\nu}+1)\), which is just the chain rule in \(y=\sqrt{r+s}\sqrt q\) as detailed below. Thus all these traces vanish, and the \(k\)-th differentiated kernel has a uniform integrable \(q^{-1/2}\) bound. Test against compactly supported smooth functions of \(s\) and use Fubini against \(a_\ell\in L^1(a,R)\) to justify (15).

We verify (10), with \(\eta=1/4\), for this remainder in all strips \(q\asymp h\le h_0\). Take a fixed slightly larger positive radii interval first, on which the same regularity, bounded derivatives of the smooth factors and positive diagonal hold, and extend the remainder by zero using smooth cutoffs in both radii equal to one over \([a,R]\). The distance between \((s,y(r,s))\) and \((r,0)\) is \(O(\sqrt h)\). On a strip, a change of \((r,s)\) by distance \(v\le c h\) changes \((s,y)\) by \(O(v/\sqrt h)\). The weight and all its Cartesian derivatives through order \(k\) are \(1/2\)-Hölder on this compact chart (lower orders are locally Lipschitz). Therefore the numerator \(K(r,s)-K(r,r)\) itself has amplitude \(O(h^{1/4})\) and changes by \(O(h^{1/4}(v/h)^{1/2})\), using the two path estimates. The diagonal denominator and its reciprocal are bounded and \(1/2\)-Hölder in \(r\).

For the terms with \(\nu\ge1\), the chain rule writes \(q^\nu\partial_s^\nu K\) as a bounded sum of smooth prefactors times derivatives of the chart weight composed with the path. A differentiated \(y\) factor of order \(j\ge1\) is \(O(h^{1/2-j})\) and has gradient \(O(h^{-1/2-j})\) in the strip. If a term has \(b\ge1\) such factors, their total derivative order is at most \(\nu\), so after multiplying by \(q^\nu\) the smooth coefficient is \(O(h^{b/2})\) or better, with gradient smaller only by a factor \(h^{-1}\). If there are none, that coefficient is \(O(h^\nu)\) and obeys the same gradient conclusion. The weight derivatives at the path are bounded and have variation \(O((v/\sqrt h)^{1/2})\). The product rule for finite differences gives amplitude \(O(h^{1/2})\) and variation \(O(h^{1/2}(v/h)^{1/2})\) for every \(\nu\ge1\) term. This also proves the derivative estimates used to justify (15). Smooth cutoff and division by \(K(r,r)\) preserve (10) with \(\eta=1/4\).

Now take a terminal interval \(I=[R-\delta,R]\) within \([a,R]\). For \(s\in I\) only \(r\in I\) contributes in (15). Test by \(\overline{g(s)}\) for \(s\in I\), taking its zero extension. The pairings are legitimate on \(L^{4/3}\) as justified in (11)–(13). Taking real parts, (11)–(13) yield
\[
 c_0\|g\mathbf1_I\|_{\dot H^{-1/4}}^2
 \le C'\delta^{1/4}\|g\mathbf1_I\|_{\dot H^{-1/4}}^2 .
\]
For small fixed \(\delta\), this implies vanishing on \(I\). Repeat with shorter right endpoints, since \(g\) is already zero to the right, and the constants are uniform within \([a,R]\). Hence \(a_\ell=0\) on that annulus. Use a countable basis of harmonics and their density in continuous sphere functions, then let \(a\downarrow s_0\).

If \(d>2k+2\), disintegrate the planes of positive distance as \(P=H_E(\theta,s)\) for \(E=\operatorname{span}P\) the unique linear \((2k+2)\)-plane containing \(P\), with \(\theta\in S(E),s>0\). This is a smooth diffeomorphism of the corresponding bundles, so the positive smooth measures in their charts have the same null sets. For \(a>s_0\), the restriction to almost every Haar \(E\) of \(f\mathbf1_{\{|x|>a\}}\) is in \(L^{4/3}(E)\), since a uniformly random unit direction in a Haar \(E\) is Haar in the ambient sphere and the radial powers are comparable on \([a,R]\). The restricted weight is still \(C^{k,1/2}\) and rotation invariant. Apply the hyperplane theorem in \(E\) (for distances \(>a\) the truncation has no effect), then polar Fubini back to \(\mathbb R^d\) and let \(a\downarrow s_0\).

## 4. The simultaneous sharpness example

Use squared distances \(u=|p|^2\le t=|x|^2\), and \(m=k+1/2\). In these variables polar integration over \(P\) has weight \((t-u)^{m-1}dt\) times a fixed positive factor. For \(0\le t<1\) set
\[
 \tau=1-t,\qquad A=e^{-\tau^{-2}},\qquad
 \varphi=Le^{1/\tau},\qquad B=\varphi'=Le^{1/\tau}\tau^{-2},\qquad
 \Psi=\chi(t)A\sin\varphi ,
\]
where \(\chi\) is smooth, zero near 0 and one near 1, and \(L\ge1\) is large. Extend \(\Psi\) by zero outside \((0,1)\). Flatness of \(A\) overcomes all the growth in derivatives of the phase, so \(\Psi\in C_c^\infty\). Set \(b=\Psi^{(k)}\), \(f(x)=b(|x|^2)\). For \(u<1\) write
\[
 \begin{split}
 G(u)&=\int_u^1(t-u)^{m-1}b(t)\,dt
    =c\int_0^\infty z^{-1/2}\Psi(u+z)\,dz,\\
 H(u)&=\int_u^1(t-u)^{m-1}b(t)^2\,dt,\qquad
 \widetilde W(u,t)=1-\frac{G(u)b(t)}{H(u)}.
 \end{split}\tag{16}
\]
The identity for \(G\) is \(k\) integrations by parts (the preceding kernel derivatives have positive powers at \(t=u\)), including \(k=0\) without differentiation. \(H(u)>0\) because otherwise \(b=0\) on \((u,1)\) would make the flat oscillating \(\Psi\) polynomial and then identically zero there. Set \(\widetilde W=1\) when \(u\ge1\); it is also 1 for \(t\ge1\). The actual weight \(W(x,P)=\widetilde W(|p|^2,|x|^2)\) is rotation invariant, and (16) gives exact cancellation of the plane transform. It remains to bound its regularity and size.

All following estimates near 1 hold for \(1-\tau_0\le u<1\), with fixed \(\tau_0\) small, chosen so that \(\chi=1\) there. Temporarily use \(\tau=1-u,\ \ell=\tau^3,\ M=A(u)B(u)^k\). Direct differentiation gives, for \(j\le 2k+1\),
\[
 |\Psi^{(j)}(t)|\le C_j A(t)B(t)^j,\quad
 b(t)=A(t)B(t)^k\left(\sin(\varphi(t)+k\pi/2)+O_k\bigl((1-t)^{-3}/B(t)\bigr)\right).
 \tag{17}
\]
Every differentiation of an amplitude factor, rather than adding a phase derivative \(B\), costs at most \(C(1-t)^{-3}\). More precisely \(A^{(j)}=O_j(A(1-t)^{-3j})\), \(B^{(j)}=O_j(B(1-t)^{-2j})\), and in the complex form \(\Psi^{(j)}=\operatorname{Im}(e^{i\varphi}a_j)\) the amplitude satisfies
\[
 |a_j|\le C A B^j,\qquad |a_j'|\le C A B^j (1-t)^{-3}.
 \tag{18}
\]
These follow by product rule or by the finite expansion \(a_{j+1}=a_j'+iBa_j\), where derivatives of each amplitude product have the stated cost. For the finitely many exponents \(j\) in use (including \(-1\)), \((\log(AB^j))'\le-c(1-t)^{-3}\) near 1, since \((\log B)'=(1-t)^{-2}+2(1-t)^{-1}\) but \((\log A)'=-2(1-t)^{-3}\).

We claim the uniform bounds
\[
 |G^{(j)}(u)|\le C A(u)B(u)^{j-1/2}\quad(0\le j\le k+1),\qquad
 H(u)\asymp M^2\ell^m,\qquad |(1/H)^{(j)}(u)|\le C H(u)^{-1}B(u)^j\quad(0\le j\le k+1).
 \tag{19}
\]
For \(G^{(j)}\), differentiate the right-hand convolution in (16) on \(\Psi\), not on \(z^{-1/2}\); this is legitimate since \(\Psi\) is smooth and flat with compact support. Split at \(z_0=B(u)^{-1}\). On \(0<z<z_0\) the absolute bound in (17) proves the first claim. On \(z>z_0\) integrate \(e^{i\varphi(u+z)}\) by parts using \(iB(u+z)\). The lower endpoint and the derivative of \(z^{-1/2}\) give \(O(z_0^{-1/2} A(u)B(u)^{j-1})\). By (18) and the logarithmic decrease just proved, \(\int_u^1 |(a_j/B)'(t)|dt\le C A(u)B(u)^{j-1}\), so the differentiated amplitude has the same bound, including the factor \(z_0^{-1/2}\). The upper endpoint is zero by flatness. This proves the first claim.

For \(H\), the upper bound follows by \(A(t)B(t)^k\le M e^{-c(t-u)/\ell}\) and direct integration. For the lower bound use \([u+\ell,u+2\ell]\), where \(A B^k\asymp M\), \(B\asymp B(u)\), and the phase interval has length \(\gtrsim B(u)\ell\) uniformly as large as needed. The main sine in (17) thus has \(L^2\) norm \(\gtrsim\ell^{1/2}\) in \(dt\) on this interval by change of phase; its error there is \(O(L^{-1})\) pointwise after normalization. Since the kernel factor is comparable to \(\ell^{m-1}\), this gives the lower bound. For \(0\le j\le k\), direct derivative of the kernel in \(H\) yields an integral with power \(m-1-j\ge-1/2\) and bound \(CM^2\ell^{m-j}\le C H B(u)^j\). For \(j=k+1\), write \(H^{(k)}\) as the Abel integral of \(b^2\) and differentiate once on \(b^2\). The integrand is bounded by \(C z^{-1/2} M^2 B(u)e^{-cz/\ell}\), since \(A^2B^{2k+1}\) obeys the same log decrease. Its integral \(CM^2B(u)\ell^{1/2}\le C H B(u)^{k+1}\) uses \(\ell^{-1}\lesssim B(u)\). Differentiate \(H(1/H)=1\) to obtain the last bound in (19).

For \(a+b'=j\le k+1\), applying (17)–(19), including \(|\Psi^{(k+b')}(t)|\le C A(u)B(u)^{k+b'}\) on \(t\ge u\), yields
\[
 |\partial_u^a\partial_t^{b'}(\widetilde W-1)|\le C \tau^{-3m} B(u)^{j-m}.
 \tag{20}
\]
For \(u\le1-\tau_0\), one fixed subinterval of \((1-3\tau_0/4,1-\tau_0/2)\) has phase average bounded below and \(t-u\) bounded away from zero, so \(H\ge c L^{2k}\). Also \(\sup |b|\le C L^k\) and \(\sup |G|\le C L^{-1/2}\). The latter follows in (16) by splitting at \(z_0=L^{-1}\) and using the same phase integration by parts, with \(\|\chi A/B\|_\infty+\|(\chi A/B)'\|_1\le C L^{-1}\) on \([0,1]\). This verifies the bound also for \(k=0\). Together with (20) at \(j=0\) it gives \(\|\widetilde W-1\|_\infty\le C L^{-m}\) on the incident wedge and proves strict positivity for large \(L\).

Finally the derivatives of orders at most \(k\) in (20) are flat as \(u\uparrow1\). For derivatives of order \(k\), the amplitude and gradient bounds are respectively \(C\tau^{-3m}B^{-1/2}\) and \(C\tau^{-3m}B^{1/2}\). For two points with \(u<1\) near the rim and distance \(h<\tau_{\min}^2/2\), \(\tau\) and \(B\) are comparable to their endpoint values along the segment in the incident wedge, since \((\log B)'=O(\tau^{-2})\). Interpolate the two bounds for a difference (the smaller of twice the amplitude and the gradient bound times \(h\)) to obtain \(C\tau_{\min}^{-3m}B^{\alpha-1/2}h^\alpha\le C_\alpha h^\alpha\) for any \(\alpha<1/2\). If \(h\ge \tau_{\min}^2/2\), then \(\tau_{\max}\le \sqrt{2h}+h\), so flatness alone gives the same bound. If one point has \(u\ge1\), use its distance to the interface and flatness at the other point. Off the rim the formula is smooth, even locally across \(t=u\). Thus these jets extend by zero for \(\widetilde W-1\); after composition with the smooth squared distances on the incidence manifold the extended jets are ordinary derivatives (by the same flat limits and difference quotients at \(u=1\)). The correction is supported in a compact subset of that manifold. This proves all asserted \(C^{k,\alpha}\) classes of one weight.