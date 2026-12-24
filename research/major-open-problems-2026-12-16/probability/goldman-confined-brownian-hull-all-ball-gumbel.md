# Goldman's confined Brownian hull: the sharp Gumbel law in every ball

Let \(d\ge2\), \(m=d-1\), \(p=(m+2)/2\), \(\gamma=m/(m+2)\), and let \(B^d\) be the Euclidean unit ball. Write \(v_m\) for unit \(m\)-ball volume and \(\sigma_m\) for the area of \(S^m=\partial B^d\). Let \(B\) be standard Brownian motion from a fixed interior point, or a Brownian bridge between fixed interior endpoints, on \([0,T]\). Put \(R_T=\max_{t\le T}|B_t|\), \(K_T=\operatorname{conv}\{B_t:t\le T\}\), and \(H_T=d_H(K_T,B^d)\). Use any of these conditionings: \(R_T\le1\); the shell \(1-a/T<R_T\le1\) for fixed \(a>0\); or either canonical one-sided shrinking-shell law at exact radius \(R_T=1\) from the [exact-radius annex](goldman-brownian-hull-exact-radial-conditioning.md).

Write \(\lambda=\lambda_1(B^d)\) for the Dirichlet eigenvalue of \(-\Delta\), \(c=\lambda/\sigma_m\), and \(q=c\,2^{m/2}v_m\,2/(m+2)\). Define \(U=\sqrt{U_0}\) for \(U_0\) uniform on \([0,1]\), and set
\[
 J_m=\frac{1}{m!}
   \left(\frac{\sqrt\pi\,\Gamma(m/2+1)}{\Gamma((m+1)/2)}\right)^{m-1}
      \frac{(EU^{m-1})^m}{(EU^m)^{m-1}},\qquad EU^b=\frac{2}{b+2}\quad(b\ge0).
\]
Then under each conditioning,
\[
 q T H_T^p-\gamma\log T-(m-\gamma)\log\log T
        -\log\!\big[J_m\lambda q^{-1/p}\gamma^{\,m-\gamma}\big]
    \ \xrightarrow{\mathrm d}\ \mathrm{Gumbel},
 \qquad \Pr(\mathrm{Gumbel}\le x)=e^{-e^{-x}}.
\tag{1}
\]
For unit-time origin motion or origin-to-origin bridge at exact small radius \(r\), set \(T=r^{-2}\) and replace \(H_T\) by \(d_H(K_1,rB^d)/r\). In \(d=2\), (1) is the same as the direct [circular-arc proof](goldman-confined-planar-brownian-hull-gumbel.md). This is one Goldman package with the [leading all-body result](goldman-confined-brownian-hull-sharp-hausdorff-and-parabolic-limit.md); no Gumbel claim is made for nonspherical \(K\). The reference coverage limit is the classical [Janson, *Acta Math.* 156 (1986), Lemma 8.1 and (9.24)](https://projecteuclid.org/journals/acta-mathematica/volume-156/issue-none/Random-coverings-in-several-dimensions/10.1007/BF02399201.pdf#page=27). The new step is the finite-cap transfer of the continuum extreme to one confined Brownian path.

## 1. Reference Poisson caps and the classical normalization

Let \(\Pi_T\) be a Poisson process on \(B^d\) with intensity \(cT\,d\rho\,dS(u)\) in polar coordinates \(z=\rho u\). Put \(C(u,h)=\{z\in B^d:u\cdot z>1-h\}\). For each fixed \(k\), for all unions of at most \(k\) caps with depths at most \(h=O((\log T/T)^{1/p})\), the avoidance probabilities satisfy
\[
 |P_{\rm BM}(A)-P_{\Pi_T}(A)|\le C_k T^{-b_d} P_{\Pi_T}(A)
\tag{2}
\]
for some \(b_d>0\) and for each proposed conditioning. Indeed, the exact radial functional \(\Lambda\) of (3) in the confined theorem is \(2c\int b(u)\,dS(u)\), since \(|\partial_n\phi|^2=2c\) by Rellich. Thus \(P_{\Pi_T}(A)=e^{-T\Lambda/2}\). The exponent error of (4) there is \(O_k(T h^{p+1/2})\). The zero-extended cut ground state has \(L^2\)-distance \(O_k(h^{p/2})\) to \(\phi\), by the uncut spectral gap and its Rayleigh quotient \(\lambda+O_k(h^p)\). Interior elliptic estimates give the same pointwise rate at fixed endpoints, as in the circular-arc proof, and the gap bounds the relative spectral remainder exponentially. For exact radius use the same log-concavity secants as in its annex, with \(\epsilon=T^{-1/(2p)}\): the error in the slope divided by \(T\) is \(O_k(\epsilon+\epsilon^{p-1}+h^p/\epsilon+1/(T\epsilon))\), polynomially small. Endpoint bridge-density factors cancel in the secants. Threshold sandwiches preserve this relative bound. For the natural shell, scaling \(1-a/T\) changes the exponent by \(O_k(h^{m/2}+Th^{p+1/2})\), by the radial-length comparison of §5 of the confined theorem; subtraction retains the bound since the normalized shell has positive limiting mass.

Let \(h=h_T(x)\) be the depth making the left of (1), with \(H_T=h\), equal to a fixed \(x\). The reference spherical coverage process consists of the points of \(\Pi_T\) with \(\rho>1-h\), with center intensity \(\beta=cTh\) on \(S^m\) and independent angular radii \(a(\rho)=\arccos((1-h)/\rho)\). Put \(r=\sqrt{2h}\), \(\tau=\beta r^m\) and \(\ell=r/\tau\). If \(\rho=1-hv\) with \(v\) uniform, then \(a(\rho)=(1+O(h))r\sqrt{1-v}\), uniformly including vanishing marks, by the expansion of \(\arccos(1-t)\) at zero. Thus one may couple all caps between the two geodesic-ball processes with radii \((1\pm C h)rU\) at the same centers. Let \(B_m=v_m EU^m/\sigma_m\). Janson's Lemma 8.1 gives full coverage probability \(e^{-e^{-x}}\) when
\[
 \beta\,\sigma_m B_m r^m-\log(1/(B_mr^m))
        -m\log\log(1/(B_m r^m))-\log J_m\longrightarrow x .
\tag{3}
\]
Its moment and compact-manifold assumptions hold for \(0<U\le1\) a.s. on the sphere and (9.24) is exactly the displayed \(J_m\). The radius perturbations above change this centering by \(O(h\tau)=o(1)\). To check (3), put \(z=q T h^p=\beta \sigma_m B_m r^m\). Then \(\log(1/(B_m r^m))=\log(\beta\sigma_m)-\log z\), \(z\sim\log\beta\sim\gamma\log T\), and \(\beta\sigma_m=\lambda q^{-1/p}T^\gamma z^{1/p}\). Thus the left side in (3) is
\[
 z-\log(\beta\sigma_m)-(m-1)\log\log\beta-\log J_m+o(1)
 =z-\gamma\log T-(m-\gamma)\log\log T
     -\log[J_m\lambda q^{-1/p}\gamma^{m-\gamma}]+o(1).
\]
The mean measure of a single directional cap is \(z+O(h\tau)\), by the same uniform angular-radius expansion and the small geodesic-ball area asymptotic. Hence the vacancy probability \(p_0\) satisfies \(p_0=e^{-z+o(1)}\) and \(p_0\ell^{-m}=O(1)\), since \(\ell^{-m}=\beta\tau^{m-1}\) and \(z\asymp\tau\asymp\log T\).

## 2. Two-cap excess and local vacancy anchors

For angle separation \(s\) on \(S^m\), the measure of the union of two depth-\(h\) caps in the polar reference law is at least their common single-cap measure plus
\[
                 c_1\min(s/\ell,\tau).
\tag{4}
\]
To see this, restrict radii to \(1-h/2\le\rho\le1\), where \(a(\rho)\) is between fixed positive multiples of \(r\). In the plane of the two axes write sphere points as \((\sqrt{1-|w|^2}\cos t,\sqrt{1-|w|^2}\sin t,w)\), \(w\in\mathbb R^{m-1}\). The area element here is \(dt\,dw\) by the orthogonal \(t\)- and \(w\)-Gram determinants. On \(|w|\le a(\rho)/4\), the angular slices of the two center balls are arcs of the same half-width at least a constant times \(a(\rho)\), at circle distance \(s\le\pi\). Their difference in length is at least a constant times \(\min(s,r)\). Integrating the \(w\)-ball and the radial interval proves the measure lower bound \(c_2\beta r^{m-1}\min(s,r)\), equal to (4) after reducing its constant. For \(m=1\) the \(w\)-measure is one.

Fix a mesh multiplier \(\eta>0\) and take a maximal \(\eta\ell\)-separated grid on \(S^m\), with \(M\le C_\eta\ell^{-m}\), and an arbitrary deterministic order of the sites. It is an \(\eta\ell\)-net. Packing gives at most \(C(1+t/(\eta\ell))^m\) sites within radius \(t\) of any site. For a fixed \(L>0\), mark a site as an **anchor** if it is vacant at depth \(h\) and no earlier site within distance \(L\ell\) is vacant. Let \(W_L\) be the count of anchors. There is a vacant grid site if and only if \(W_L>0\), for every \(L\), by the first vacant site. Two anchors have distance \(>L\ell\). Each anchor is a Boolean function of at most \(K_{\eta,L}\) fixed cap-vacancy tests, uniformly in \(T\).

For every fixed integer \(j\ge1\) and fixed \(\eta,L\),
\[
 E_{\rm BM}(W_L)_j-E_{\Pi_T}(W_L)_j\longrightarrow0.
\tag{5}
\]
Expand joint anchor events by inclusion–exclusion over their forbidden earlier vacancies. Each term still includes the \(j\) anchor-center voids. The absolute error is at most \(2^{jK_{\eta,L}}C_{jK_{\eta,L}}T^{-b_d}\) times the probability of those \(j\) center voids in the reference. For this sum over center tuples, join centers at distance at most \(8r\). With \(a\) components one may choose one representative per component and all other centers within \(8jr\) of a representative. Their caps have angular projection radius at most \(2r\), so the representative caps are disjoint and the void probability is at most \(p_0^a\). There are at most \(C_j M^a(1+r/(\eta\ell))^{m(j-a)}\) choices by packing. Since \(M p_0=O_\eta(1)\) and \(r/\ell=\tau=O(\log T)\), the sum of errors is a power of \(\log T\) times \(T^{-b_d}\), proving (5). This deliberately never assumes that relative error against a rare signed inclusion–exclusion difference is uniform.

## 3. Empty-grid probability transfer

Work now in the reference Poisson model. Let \(\mu_{T,L}=E_{\Pi_T}W_L\le M p_0\le C_\eta\). For any fixed \(j,\eta\), the factorial moment admits
\[
 \limsup_{T\to\infty}
        \big|E_{\Pi_T}(W_L)_j-\mu_{T,L}^j\big|
           \le A_{j,\eta}(L),\qquad A_{j,\eta}(L)\to0\ (L\to\infty).
\tag{6}
\]
Indeed, if all tested centers are at mutual distance \(>8r\), their anchor tests involve disjoint portions of the Poisson process: queried directions are within \(L\ell=o(r)\), and their caps project to angular radii \(<2r\). These terms factor exactly. Replacing the sum of factored terms by \(\mu_{T,L}^j\) adds at most \(C_j M(1+r/(\eta\ell))^m p_0^2(1+\mu_{T,L})^{j-2}=o(1)\) for \(j\ge2\), by charging a near pair or a repeated site. The claim is immediate for \(j=1\).

For remaining distinct tuples, form the same proximity components as above. Their center-cap unions are disjoint between components. A component of size \(k\ge2\) can contribute only if its diameter \(D\) exceeds \(L\ell\) (otherwise two anchors are impossible), and by (4) its center-void probability is at most \(p_0\exp[-c_1\min(D/\ell,\tau)]\). For a fixed representative, choose other positions at distance at most \(D\) from it; a connected component has \(D\le8(j-1)r\). In bins \(a\ell\le D<(a+1)\ell\) with \(D\le r\), the packing bound gives at most \(C_{j,\eta}(a+2)^{m(k-1)}\) choices, to be multiplied by \(e^{-c_1 a}\). The sum for \(a\ge\lfloor L\rfloor\) tends to zero with \(L\). The \(D>r\) choices contribute at most \(C_{j,\eta}(1+\tau)^{m(k-1)}e^{-c_1\tau}=o(1)\). Multiplying over components (each representative costs \(Mp_0\) after summation) bounds all tuples with a nonsingleton component by a function tending to zero with \(L\). This proves (6).

Apply the ordinary even and odd Bonferroni bounds to the event \(W_L=0\). For fixed \(\eta\), first choose their orders sufficiently large to approximate \(e^{-\mu}\) uniformly for \(0\le\mu\le C_\eta\). Then choose the fixed \(L\) large so that the finitely many bounds (6) are small. Finally let \(T\to\infty\), using (5). Both empty-grid probabilities differ from \(e^{-\mu_{T,L}}\) by at most an arbitrarily small limsup error; the probabilities themselves are independent of \(L\). Thus at the fixed mesh multiplier \(\eta\), the Brownian and reference empty-grid probabilities differ by \(o(1)\). This argument does not require the grid anchor intensity to converge for fixed \(\eta,L\).

For either model, a continuum vacancy at depth \(h\) implies a grid vacancy at depth \(h-C\eta\ell r-C\eta^2\ell^2\), by the cap containment used in §4 of the confined theorem; a grid vacancy at the same depth is automatically a continuum vacancy. The first depth correction is \(O(\eta)\) in the standardized height variable \(qTh^p\), since \(\ell r=2h/\tau\) and \(qTh^p\asymp\tau\). Sandwich the Brownian continuum distribution between the empty grid probabilities at standardized thresholds \(x\pm C'\eta\), using the net appropriate to each threshold. By the same containment the reference grid probabilities are between the reference continuum probabilities at thresholds differing by \(O(\eta)\). The reference continuum probabilities converge by (3). Let \(\eta\downarrow0\) and use continuity of the Gumbel law. This proves (1).
