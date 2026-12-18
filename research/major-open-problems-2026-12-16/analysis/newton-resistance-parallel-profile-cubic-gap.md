# Cubic loss from restricting thin Newton profiles to parallel inner level sets

**Same-package companion** to [small-height unrestricted Newton resistance](./newton-resistance-small-height-cubic-gap.md); this supersedes the balls-only companion. Let \(\Omega\subset\mathbb R^d\), \(d\ge2\), be a bounded convex domain with \(C^2\) boundary. Write \(I_\Omega(M)\) for the infimum of \(\int_\Omega(1+|\nabla u|^2)^{-1}\,dx\) over all concave \(0\le u\le M\); let \(I_{\rm par}(M)\) be the infimum over admissible \(u(x)=f(\operatorname{dist}(x,\partial\Omega))\). Then for every such fixed \(\Omega\),
\[
 I_{\rm par}(M)-I_\Omega(M)=\Theta_\Omega(M^3)\qquad(M\downarrow0).
\]
For balls this means precisely the order of the unrestricted improvement over Newton's radial optimum; the base note gives an explicit planar constant. No exact unrestricted cubic coefficient or all-height comparison for arbitrary cross-sections is asserted. The lower bound below adapts the angular negative second variation of [Brock–Ferone–Kawohl 1996, Theorem 2.1](https://link.springer.com/article/10.1007/BF01261764), which proves qualitative nonsymmetry on balls; our form is quantitative and localized to every smooth cross-section. The matching upper order uses the unrestricted curvature expansion, not any radial comparison estimate.

## 1. The best parallel profile

Put \(t=\operatorname{dist}(x,\partial\Omega)\) and \(r_*=\max_\Omega t\). An admissible scalar \(f\) is concave and nondecreasing on its actual range: a segment from a closest boundary point to an incenter has \(t\) increasing linearly from \(0\) to \(r_*\) (use the distance Lipschitz bound from the incenter for one inequality and the boundary foot for the other), hence \(f\) is concave. If such an \(f\) decreases somewhere, concavity makes it strictly decreasing just to the left of \(r_*\). The set of incenters is convex and has empty interior, since a ball of centers would yield a larger inscribed ball. Thus a line through an incenter transverse to its affine span has \(t<r_*\) immediately on both sides. The continuity of \(u\) there forces \(f\) continuous at \(r_*\) along the segment just used, so decreasing near \(r_*\) makes this incenter a strict local minimum along the line, contradicting concavity. Conversely a nonnegative, nondecreasing concave \(f\le M\) gives an admissible profile, since distance to the boundary of a convex domain is concave.

Let \(P\) be the perimeter (surface area) of \(\Omega\), and let \(j_0(t)=P^{-1}|\partial\{x:t(x)\ge t\}|\) denote the relative surface area of its inner parallel body, where \(0<t<r_*\). It is nonincreasing by perimeter monotonicity for convex bodies. The gain for a parallel profile divided by \(P\) is, by coarea and \(|\nabla t|=1\) almost everywhere, \(\int_0^{r_*}j_0(t)F(w(t))\,dt\), where \(F(w)=w^2/(1+w^2)\), \(w=f'\ge0\) is nonincreasing, and \(\int w\le M\). In the normal tube,
\[
 j_0(t)=P^{-1}\int_{\partial\Omega}\prod_{i=1}^{d-1}(1-\kappa_i(q)t)\,dS(q)
       =1-\bar H t+O_\Omega(t^2),\qquad
 \bar H=P^{-1}\int_{\partial\Omega}\sum_i\kappa_i\,dS>0.
\]
For positivity, a smallest ball about any fixed interior point containing \(\bar\Omega\) touches the boundary at a maximum-radius point \(q_0\). In tangent graph coordinates the boundary graph lies below the sphere graph with the same value and derivative at \(q_0\), so all principal curvatures there are at least the inverse ball radius. By \(C^2\) regularity they are positive on a fixed patch.

For small tentative \(T\), put \(\lambda=j_0(T)/2\). The pointwise maximum of \(j_0(t)F(w)-\lambda w\) for \(t>T\) is attained at \(w=0\) by \(F(w)\le w/2\). For \(t<T\) any \(0\le w<1\) does worse than \(w=1\) by the same inequality, and the unique maximizer \(w>1\) satisfies \(F'(w)=\lambda/j_0(t)\), since \(F'\) strictly decreases on \([1,\infty)\). This \(w\) decreases with \(t\), and its integral increases continuously and strictly from zero with \(T\). Choose \(T\) giving \(\int w=M\) to obtain an optimal admissible parallel profile \(U_M\) with trace zero. As \(F'(1)=1/2,\ F''(1)=-1/2\), uniformly for \(0<t<T\),
\[
  T=M+O_\Omega(M^2),\quad
  w=1+\bar H(T-t)+O_\Omega(M^2),\quad
  w'=-\lambda j_0'/(j_0^2 F''(w))=-\bar H+O_\Omega(M).
\tag{1}
\]
The first estimate follows by integrating \(w=1+O(T)\); the derivative formula is implicit differentiation.

## 2. Local negative variation on the strictly curved patch

Fix a unit vector \(a\) tangent at \(q_0\) and a nonzero smooth ambient cutoff \(\chi\) supported in a sufficiently small neighborhood of \(q_0\), nonzero on the boundary. For \(q\) in this patch, the principal curvatures are bounded below by a positive constant, \(|a\cdot N(q)|\le1/2\) for outer normal \(N\), and \(q\mapsto a\cdot q\) is a submersion there. Let \(\psi\ne0\) be real smooth with compact support in \((1/4,3/4)\). For fixed \(k>0\) put
\[
 V_M(x)=M^2\psi(t(x)/M)\chi(x)\cos(k\,a\cdot x/M).
\]
This is \(C^2\), extended by zero outside the tubular support, since signed distance is \(C^2\) in the tube. The Hessian of \(V_M\) is \(O_{\Omega,k,\psi,\chi}(1)\): each fast differentiated factor costs at most \(O_k(M^{-1})\), and the first two derivatives of \(t\) and \(\chi\) are bounded. On its support, the normal Hessian eigenvalue of \(U_M\) is \(w'\) and the tangent eigenvalues are \(-w\kappa_i(q)/(1-t\kappa_i(q))\) by the normal tube formula. All are bounded above by a negative constant by (1) and the patch curvature. Also \(U_M,M-U_M\gtrsim M\) there while \(\|V_M\|_\infty=O(M^2)\). Thus for sufficiently small fixed \(\varepsilon>0\) both \(U_M\pm\varepsilon V_M\) are admissible: all Hessians on the perturbation support remain negative definite, and outside it the original linewise concavity, including the plateau jump, is unchanged.

With \(l(p)=(1+|p|^2)^{-1}\) and phase \(\vartheta=k\,a\cdot x/M\), write
\[
 \nabla V_M=M\big[\psi'(t/M)\chi\cos\vartheta\,\nabla t
                    -k\psi(t/M)\chi\sin\vartheta\,a\big]+O_k(M^2).
\]
\(D^2l(\nabla U_M)\) tends uniformly on the band to the quadratic form with eigenvalue \(1/2\) in the normal direction and \(-1/2\) tangentially. Average the two trial resistances; their first variations cancel exactly. The quadratic difference from the optimal parallel value is \(\varepsilon^2/2\) times \(\int(\nabla V_M)^{\!T}D^2l(\nabla U_M)\nabla V_M\,dx\), with \(O_{\Omega,k,\varepsilon}(M^4)\) error by Taylor and the \(O(M)\) volume of the band.

Use \(x=q-M\tau N(q)\) and \(dt=M\,d\tau\). At each fixed \(\tau\), the phase is \(k\,a\cdot q/M-k\tau\,a\cdot N(q)\). Weighted angular or patch integrals of \(\cos^2\vartheta,\sin^2\vartheta\) tend to half the unoscillated integral and those of \(\sin\vartheta\cos\vartheta\) tend to zero: the bounded weighted surface measure (including the factor \(\exp(-2ik\tau\,a\cdot N(q))\)) pushes forward under the submersion \(q\mapsto a\cdot q\) to an \(L^1\) density, so use Riemann–Lebesgue. The cutoff and Jacobian can first be replaced by \(\chi(q)\) and one with uniformly vanishing errors. Dominated convergence applies in the bounded \(\tau\) interval. The resulting limit of the averaged resistance difference divided by \(M^3\) is
\[
 \frac{\varepsilon^2}{8}\left[
   \Big(\int\psi'(\tau)^2\,d\tau\Big)\Big(\int_{\partial\Omega}\chi^2\,dS\Big)
 + k^2\Big(\int\psi(\tau)^2\,d\tau\Big)
       \Big(\int_{\partial\Omega}\chi^2(2(a\cdot N)^2-1)\,dS\Big)
 \right].
\]
The second coefficient is strictly negative. Choose \(k\) large and fixed first, then \(\varepsilon\) small as above. Therefore one of the admissible trials improves on the best parallel profile by \(c_\Omega M^3\) for all sufficiently small \(M\). The opposite bound follows from the unrestricted expansion (1) of the base note and the parallel test \(\min(M,t)\), which agrees with its first two terms and has error \(O_\Omega(M^3)\).