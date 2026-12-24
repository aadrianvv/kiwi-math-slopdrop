# The zero-exterior-angle profile: exact Faber norms for every piecewise Dini Jordan curve

This completes the proof of the exact norm-limit theorem in the companion [*Exact Faber-norm limit for piecewise Dini Jordan curves without cusps*](mina-diaz-rubin-wennman-faber-norm-exact-corner-profile.md). Use its notation \(\gamma(t)=\Phi^{-1}(e^{it})\), \(F_n\) and \(M(\kappa)\) for \(0<\kappa<2\). Define
\[
 q_0(u)=-\frac1{u((\log u)^2+\pi^2)},\qquad
 G_0(x)=e^{ix}+\int_0^\infty e^{-ixu}q_0(u)\,du,\qquad
 M(0)=\sup_{x\ge0}|G_0(x)|,\qquad M(2)=2. \tag{1}
\]
For **every** finite piecewise Dini-smooth Jordan curve, allowing both types of cusps, the actual limit is
\[
                     \lim_{n\to\infty}\|F_n\|_\Gamma
                         =\max\{1,\ \max_j M(\kappa_j)\}. \tag{2}
\]
Here \(\pi\kappa_j\) is the exterior angle; if there is any \(2\pi\) exterior angle, the norm limit \(2\) is already a consequence of [Miña-Díaz–Rubin–Wennman, Theorem 2](https://arxiv.org/pdf/2509.22588#page=3). Otherwise the only new case beyond the companion is a cusp of exterior angle **zero**. Its universal profile is (1) with \(1<M(0)<2\). In particular (2) determines the exact limsup left open following their (1.8) throughout their original class. This concerns ordinary Faber polynomials, not convergence rates of the extremal Chebyshev polynomials. No exact profile for the already-settled angle-\(2\pi\) norm case is claimed.

## 1. Canonical strip coordinates at an arbitrary Dini cusp

Translate the cusp to the origin and rotate its common outgoing tangent ray to the positive real axis. On a sufficiently small chart the exterior domain is precisely the thin channel between two graphs
\[
 z_\pm(r)=r+i f_\pm(r),\qquad 0<r<d,\qquad
 f_-(r)<f_+(r),\quad f_\pm(0)=f_\pm'(0)=0.
\]
Indeed each regular \(C^1\) incident arc is a graph there, no other part of the Jordan curve reaches the chart, and exterior angle zero selects the component between the graphs. Changing from the original Dini parametrizations to graph coordinates preserves a Dini modulus \(\omega\) of the graph derivatives. The upper branch is \(\gamma(t_0+s)\) with \(s>0\), since the curve is oriented counterclockwise and the exterior channel is on its right there. Write \(z_s=z_+(r_s)=\gamma(t_0+s)\), \(w_s=f_+(r_s)-f_-(r_s)>0\). Then \(w_s=o(r_s)\) by the common tangent. Put
\[
 \phi_{\pm,s}(X)=\frac{f_\pm(r_s+w_sX)-f_+(r_s)}{w_s}.
\]
On every fixed compact horizontal interval the rescaled top and bottom graphs converge in \(C^1\) to \(0,-1\), respectively. Their derivatives have a common Dini modulus: the original modulus is evaluated at \(w_s|X-X'|\le |X-X'|\) for small \(s\). Every fixed strip window thus eventually lies away from the original cusp tip and the end of the chosen graph chart.

Let \(\omega_0=e^{it_0}\). The analytic chart \(\zeta(z)=-i(\Phi(z)/\omega_0-1)/(\Phi(z)/\omega_0+1)\) takes the exterior unit disk coordinate to the lower half-plane, and on the two boundary sides takes values \(\tan(s/2)\) and \(-\tan(\sigma/2)\) at phases \(t_0+s\) and \(t_0-\sigma\), respectively. Use \(\arg\zeta\in(-\pi,0)\), and let
\[
 G_s(X+iY)=-\log\zeta(z_s+w_s(X+iY))+\log\tan(s/2)=U_s+i V_s.
\]
Near the rescaled cusp strip \(0<V_s<\pi\), with boundary values \(0\) on the top and \(\pi\) on the bottom, and \(U_s(0)=0\) at the top anchor. On compact strip windows, up to both graph boundaries in their moving coordinates,
\[
        V_s\longrightarrow-\pi Y,\qquad
        \nabla V_s\longrightarrow(0,-\pi). \tag{3}
\]

Here are quantitative regularity details for (3). Cover a compact horizontal interval by a finite number of fixed-radius balls at each rescaled graph, small enough not to reach the opposite graph, and use ordinary interior estimates between the graph patches. Near either graph subtract its constant boundary value and flatten it by \((X,Y)\mapsto(X,Y-\phi_{\pm,s}(X))\), reflecting the sign of \(Y\) if necessary. The resulting zero-trace divergence equation has uniformly elliptic coefficient matrices with a common Dini modulus: their entries are polynomials of degree at most two in the respective bounded graph derivative. For each fixed \(s\), these solutions are \(W^{1,2}\) in the boundary patches since the cusp itself lies outside and the Dini boundary conformal map is \(C^1\) at the regular points there. Boundary Caccioppoli on a slightly larger flat half-ball, using the boundedness of \(V_s\) and zero trace, makes the \(L^1\) norms of their gradients uniform. The flat local Dirichlet estimate of [Dong–Escauriaza–Kim, Proposition 2.14, Lemma 2.41 and (2.48)](https://arxiv.org/pdf/1704.01520#page=16) then gives a common gradient bound and modulus up to the flat edge: in that estimate the data term is zero, the ellipticity constants are uniform and the Dini mean oscillations are bounded by a fixed Dini function. Transforming back preserves these estimates. Consequently all subsequential limits are \(C^1\) locally up to both edges of the limiting strip, using for example the vertical affine interpolation of the two graph positions to identify the moving strips with the flat one. A limit is harmonic in \(-1<Y<0\), bounded, and has edge values \(0,\pi\). Its difference from \(-\pi Y\) extends by repeated odd reflection at the edges to an entire bounded harmonic function, which is zero. This proves (3) along the whole sequence.

Cauchy–Riemann gives \(\nabla U_s\to(-\pi,0)\) on these windows. Integrate first on the vertical segment joining the top anchor to the bottom at \(X=0\), then along the bottom graph, to obtain
\[
 U_s(X+i\phi_{-,s}(X))\longrightarrow-\pi X
                           \quad\text{in }C^1_{\mathrm{loc}}(\mathbb R).
\]
The lower phase \(t_0-\sigma_s(X)\) at that bottom point satisfies
\[
 \frac{\tan(\sigma_s(X)/2)}{\tan(s/2)}
      =e^{-U_s(X+i\phi_{-,s}(X))}.
\]
Thus its rescaled phase \(u_s(X)=\sigma_s(X)/s\) tends in \(C^1\) on compact intervals to \(e^{\pi X}\). This conclusion uses only the Dini tangent assumption, not analyticity or a finite cusp order.

## 2. The signed angular density in the cusp layer

The angular representation is (3) of the companion, from [Pommerenke's formula and the exterior-angle atom in Miña-Díaz–Rubin–Wennman](https://arxiv.org/pdf/2509.22588#page=8). As in its proof, for \(z_s\to0\) the density \(k_{z_s}\) tends to \(k_0\) in \(L^1\) off the opposite half-chart: use the same-arc Dini difference bound and a fixed distance bound away from the cusp. On the lower graph, whose direction of increasing \(\gamma\)-phase is decreasing \(r\), the actual angular integral has signed density
\[
  -\Im\frac{1+i f_-'(r)}{z_-(r)-z_s}\,dr
\]
when integrated over increasing \(r\). Set \(r=r_s+w_sX\). On compact \(X\)-windows its density in \(dX\) tends uniformly to \(-1/(1+X^2)\); the denominator becomes \(X+i\phi_{-,s}(X)\to X-i\). In these windows the corresponding density for the vertex \(0\) tends uniformly to zero, since its magnitude is \(O(w_s/r_s)\).

We need tightness of the difference from the vertex density in \(X\), not merely convergence on bounded windows. In physical \(r\) coordinates the absolute density at \(z_s\) is bounded, for \(r\ne r_s\), by
\[
          \frac{w_s}{(r-r_s)^2}
             +\frac{\omega(|r-r_s|)}{|r-r_s|}. \tag{4}
\]
The imaginary numerator is \(w_s+f_-(r_s)-f_-(r)+f_-'(r)(r-r_s)\) up to sign, and the denominator is at least \((r-r_s)^2\); this proves (4). The vertex density itself near \(0\) is bounded by \(\omega(r)/r\). For any small fixed \(d_0\), integrate on \(r<d_0\) with \(|r-r_s|>B w_s\), obtaining \(C/B+C\int_0^{2d_0}\omega(r)\,dr/r\) for the combined absolute values. For \(r\ge d_0\), the *difference* of the two densities tends to zero in \(L^1\) by dominated convergence. Let \(d_0\downarrow0\) after \(s\to0\), and then \(B\to\infty\). This gives the required tightness. Thus the signed rescaled difference converges in \(L^1(dX)\), extending by zero outside the chart, to \(-dX/(1+X^2)\).

Push this signed difference, divided by \(\pi\), forward to \(u=\sigma_s(X)/s=u_s(X)\). On compact \(X\) intervals the increasing diffeomorphisms \(u_s\) converge in \(C^1\) to \(e^{\pi X}\), so their pushforward densities converge in \(L^1(du)\) on the moving images (endpoint motion and the density Jacobian are both controlled). Outside these intervals the total variation stays small by (4), and pushforward does not increase total variation. The full pushed densities therefore converge in total variation to
\[
  -\frac{1}{\pi}\frac{dX}{1+X^2}
                   =-\frac{du}{u((\log u)^2+\pi^2)}=q_0(u)\,du . \tag{5}
\]
The Fourier error for this replacement is uniform in the rescaled frequency \(ns\). The fixed density \(k_0\) contributes \(o(1)\) by Riemann–Lebesgue. At every \(z_s\) the atom of the angular representation has size \(\pi\) because \(s>0\) is regular. It follows, for arbitrary \(s_n\downarrow0\), that
\[
           e^{-int_0} F_n(\gamma(t_0+s_n))=G_0(ns_n)+o(1).
\]
The analogous limit from the lower side is conjugate by reversing both phase coordinates and reflecting the physical diagram. At the exact cusp the angular atom is zero and \(F_n(0)\to0=G_0(0)\). This proves the claimed universal profile even for channel widths vanishing faster than any power.

## 3. Strict universal constant and global conclusion

The positive density \(p_0=-q_0\) has mass \(1\), so \(G_0(0)=0\). It has a strict Fourier triangle deficit at every positive \(x\), and its Fourier transform vanishes at infinity. Hence \(M(0)<2\). In fact
\[
                 \int_0^\infty e^{-ixu}p_0(u)\,du
                         =\frac1{\log x}+O((\log x)^{-2}) .
\]
Indeed the mass on \(u<1/x\) is \(\int_{\log x}^\infty (t^2+\pi^2)^{-1}dt=1/\log x+O((\log x)^{-3})\). Replacing the exponential by \(1\) on that interval costs \(O((\log x)^{-2})\) using \(|e^{-ixu}-1|\le xu\). The rest has modulus at most \(2p_0(1/x)/x=O((\log x)^{-2})\) by integration by parts because \(p_0\) is decreasing: the sign of its derivative is minus the sign of \((\log u+1)^2+\pi^2-1\). Taking \(x=(2j+1)\pi\) implies \(\Re(e^{-ix}G_0(x))>1\) for large \(j\), giving \(M(0)>1\). The zero-angle density is also the \(L^1\) limit of \(q_\kappa\) from positive angles: expand the numerator and denominator pointwise, and use the common sign and convergence of masses \(\kappa-1\to-1\). Thus the constant in (1) agrees with the continuous angle limit.

Finally use the compact-boundary maximum argument of the companion: a maximizing sequence either stays away from all joins or approaches a single join, where the corresponding exact moving profile applies. Test \(x/n\) at each join for the matching lower bound. If a \(2\pi\) exterior angle occurs use the already sharp case of the original theorem, with \(M(\kappa)<2\) for all \(\kappa<2\). These cases prove (2) for the full piecewise Dini class and distinguish the new zero-angle scope from the known \(2\pi\) case.
