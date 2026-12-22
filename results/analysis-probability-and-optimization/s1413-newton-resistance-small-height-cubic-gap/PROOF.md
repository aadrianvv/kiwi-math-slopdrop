# Small-height asymptotics in the unrestricted convex Newton resistance problem

**Statement.** Let \(\Omega\) be a bounded convex domain in \(\mathbb R^d\), \(d\ge2\), with \(C^2\) boundary. For \(M>0\), let
\[
 I_\Omega(M)=\inf_{0\le u\le M,\ u\ {\rm concave}}
          \int_\Omega\frac{dx}{1+|\nabla u|^2}.
\]
There is no radial constraint or prescribed boundary trace. Write \(P=|\partial\Omega|\) and \(H=\sum_{j=1}^{d-1}\kappa_j\) for the sum of nonnegative principal curvatures. Then
\[
 I_\Omega(M)=|\Omega|-\frac{P}{2}M
                 +\frac{M^2}{4}\int_{\partial\Omega}H\,dS+O_\Omega(M^3)
                \qquad(M\downarrow0).
\tag{1}
\]
For the planar unit disk \(B\), if \(I_{\rm rad}(M)\) is the same infimum restricted to radial concave profiles, then
\[
 0<\frac{7\pi}{200}\le
 \liminf_{M\downarrow0}\frac{I_{\rm rad}(M)-I_B(M)}{M^3}
 \le\limsup_{M\downarrow0}\frac{I_{\rm rad}(M)-I_B(M)}{M^3}<\infty .
\tag{2}
\]
The lower constant in (2) need not be optimal. This identifies the sharp first order at which nonradial profiles can beat the Newton radial optimum, without claiming a limit for the unrestricted cubic coefficient or classifying finite-height optimizers.

For the all-dimensional cubic loss from restricting to distance-to-boundary profiles, see the [parallel-profile companion](newton-resistance-parallel-profile-cubic-gap.md).

**Scope and prior.** The unrestricted minimization is the variational problem in [Hiriart-Urruty (2007), Problem 9, pp. 267–269](https://www.math.univ-toulouse.fr/~jbhu/Potpourri_of_conjectures_and_open_questions_in_nonlinear_analysis_and_optimization.pdf#page=13). [Buttazzo–Ferone–Kawohl (1995), Theorems 2.1, 2.3](https://doi.org/10.1002/mana.19951730106) supply existence and the gradient floor used below; [Buttazzo's survey, §3, Theorems 1–2](https://cvgmt.sns.it/media/doc/paper/1339/BUTTAZZO.PDF#page=11) also states them for convex cross-sections. Radial minimization is Newton's classical calculation; [Buttazzo, *The Problem of Minimal Resistance, Old and New*, §2](https://cvgmt.sns.it/media/doc/paper/7378/B2025.pdf#page=9) includes the parametric solution and its short-body radial asymptotics. Guasoni's 1996 construction and [Brock–Ferone–Kawohl 1996](https://link.springer.com/article/10.1007/BF01261764) already show radial symmetry can fail, with the latter giving strict failure for every fixed height; their Remark 2.3 includes a different polygonal-level trial at a fixed height. See also the direct account in [Buttazzo's survey, Theorem 4](https://cvgmt.sns.it/media/doc/paper/1339/BUTTAZZO.PDF#page=11). The claimed distinction is the unrestricted curvature coefficient and error in (1), together with the rate and explicit small-height competitor in (2), not qualitative symmetry breaking. The large-height asymptotics of [Lokutsievskiy–Wachsmuth–Zelikin (2021)](https://doi.org/10.1007/s00526-021-02118-y) are the opposite regime. Targeted searches found no exact overlap. The original flat-front question at unrestricted heights is not answered here.

## 1. Localizing a minimizer and calibrating its radial derivative

Put \(F(s)=s^2/(1+s^2)\) and
\[
 D(s)=s/2-F(s)=\frac{s(s-1)^2}{2(1+s^2)}\ge0.
\]
We maximize the gain \(G=|\Omega|-I_\Omega(M)=\int_\Omega F(s)\), where \(s=|\nabla u|\). By the cited existence theorem choose a minimizer. It is not constant because \(\min\{M,\operatorname{dist}(x,\partial\Omega)\}\) is admissible with positive gain. Scaling it if necessary shows that its supremum must be \(M\): otherwise multiply nonconstant \(u\) by \(M/\sup_\Omega u>1\), which strictly improves gain. At differentiability points, \(\nabla u=0\) is equivalent to \(u=M\) by the supporting-plane inequality and Fermat's rule. The cited gradient floor gives \(s\ge1\) almost everywhere in the active set \(A=\{u<M\}\).

For an interior differentiability point let \(t=\operatorname{dist}(x,\partial\Omega)\). The affine upper support to \(u\) at \(x\) is nonnegative on \(\Omega\) because \(u\ge0\); testing the radius-\(t\) ball about \(x\) gives \(t s\le u(x)\) (limits at the ball wall suffice). Consequently \(A\) is contained in \(\{t<M\}\) modulo nullsets. By continuity \(u=M\) at all points with \(t>M\), and at the inner endpoint \(t=M\) of each boundary normal ray by approaching from larger \(t\).

The \(C^2\) compact convex boundary has a uniform tubular radius and a uniform interior rolling ball of some radius \(R>0\) (choose \(R\) below the tubular radius). For \(M\) sufficiently small, write \(x=q-tN(q)\) for exterior unit normal \(N(q)\), \(q\in\partial\Omega\), \(0<t<M\). The positive volume Jacobian is
\[
 j(q,t)=\prod_{i=1}^{d-1}(1-\kappa_i(q)t)
        =1-H(q)t+O_\Omega(t^2).
\tag{3}
\]
It is bounded above and below by fixed positive constants. Normal fibers are in the active set for \(0<t<T(q)\) and on the plateau thereafter until \(t=M\), because the restriction is concave, bounded above by \(M\), and equals \(M\) at \(t=M\). In particular \(0\le T(q)\le M\); a fiber can have \(T=0\). The one-sided boundary trace \(b(q)=u(q-)\in[0,M]\) exists by one-dimensional concavity. On a typical fiber, \(w(q,t)=\partial_t u(q-tN(q))\) is defined almost everywhere. Applying the upper support at \(q-tN(q)\) to the ball of radius \(R\) centered at \(q-RN(q)\) gives
\[
  s-w\le \frac{u(q-tN(q))-tw}{R}.
\tag{4}
\]
In particular \(w\ge(Rs-u)/(R-t)\ge1-M/R\) on the active fiber for \(M<R\). Here \(s\ge w\), so both sides of (4) are nonnegative. The local absolute continuity along fibers extends to the endpoint \(0\) using monotonicity on the active fiber, the finite one-sided limit, and the fundamental theorem on \([\epsilon,T]\). Thus \(u(t)=b+\int_0^t w\) and \(\int_0^T w=M-b\). Normal coordinates and all assertions involving \(\nabla u\) are used only on full measure sets. A plateau-only fiber has \(b=M\) and the same empty integrals.

## 2. The error of order \(\boldsymbol{M^3}\)

Write \(\mathcal D=\int_A D(s)\,dx\). Convex coarea gives \(\int_A s\,dx\le PM\): a.e. nonempty level boundary inside \(\Omega\) is a subset of the boundary of the closure of the convex superlevel set, whose perimeter is at most \(P\) by monotonicity. On \(A\), \(s\ge1\) and \(D(s)\ge(s-1)^2/(4s)\), hence
\[
 \int_A(s-1)\,dx\le 2\sqrt{PM\mathcal D}.
\tag{5}
\]
Let \(Z(q)=\int_0^{T(q)} |w-1|\,dt\). Since \(w\le s\) and \(w\ge1-M/R\), the bounded Jacobian yields
\[
 \int_{\partial\Omega} Z\,dS\le C_\Omega\big(M^2+\sqrt{M\mathcal D}\big).
\tag{6}
\]
On each fiber \(|T-M|\le b+Z\), and
\[
 \left|\int_0^T t\,w\,dt-\frac{M^2}{2}\right|\le C M(b+Z).
\]
It follows from (3), \(\int_0^T w=M-b\), and \(w\ge0\), that
\[
 \int_A w\,dx
 =PM-\int_{\partial\Omega} b\,dS
       -\frac{M^2}{2}\int_{\partial\Omega}H\,dS
       +O_\Omega\!\left(M\int_{\partial\Omega}(b+Z)\,dS+M^3\right).
\tag{7}
\]
On each fiber \(u-tw=b+\int_0^t(w(r)-1)\,dr-t(w(t)-1)\); integrating its nonnegative value against \(j\,dt\) bounds the result by \(C M(b+Z)\). This and (4), (6), (7) give
\[
\begin{split}
 G=\tfrac12\int_A s\,dx-\mathcal D
 &\le \frac{P}{2}M-\frac{M^2}{4}\int_{\partial\Omega}H\,dS
       -(\tfrac12-C_\Omega M)\int_{\partial\Omega} b\,dS\\
 &\hspace{15mm}{}+C_\Omega M^{3/2}\sqrt{\mathcal D}
                          -\mathcal D+O_\Omega(M^3).
\end{split}
\tag{8}
\]
Absorbing the mixed term with half of \(\mathcal D\) and an \(O_\Omega(M^3)\) term proves the requisite upper gain estimate. For the matching lower gain, \(\operatorname{dist}(x,\partial\Omega)\) in a convex domain is the infimum of signed distances from the supporting hyperplanes, hence concave, and its minimum with \(M\) is concave. In the \(M\)-strip its gradient has norm one, off the strip it is constant. Its gain is \(\tfrac12\int_{\partial\Omega}\int_0^M j(q,t)\,dt\,dS=PM/2-(M^2/4)\int H+O_\Omega(M^3)\). This proves (1). In fact (8) and the same benchmark give \(\mathcal D+\int b\,dS=O_\Omega(M^3)\) and \(\int_{\partial\Omega}|T-M|\,dS=O_\Omega(M^2)\) for every minimizer, though neither estimate is needed below.

## 3. The disk: a cubic-order nonradial competitor

On the unit disk, use angular variable \(\theta\) and depth \(t=1-|x|\). A generic profile below will have \(b=0\), plateau depth \(T(\theta)=M+O(M^2)\), and active normal derivative \(w=1+O(M)\), uniformly. Since \(\int_0^T w=M\) and \(j=1-t\), its normal contribution has the exact expansion, uniform in \(\theta\),
\[
 \int_0^T w(1-t)\,dt=M-\frac{M^2}{2}
                   +\int_0^T(M-t)(w-1)\,dt+O(M^4).
\tag{9}
\]

For the radial optimum, \(w\ge0\) is nonincreasing in \(t\) and \(\int_0^1 w\le M\). Choose a tentative \(T\) and the multiplier \(\lambda=(1-T)/2\). For \(t\ge T\), the pointwise maximum of \((1-t)F(w)-\lambda w\) over \(w\ge0\) is zero at \(w=0\) by \(F(w)\le w/2\). For \(t<T\), any \(w<1\) does worse than \(w=1\) by the same inequality, and the unique maximizer \(w>1\) solves \(F'(w)=\lambda/(1-t)\), since \(F'\) strictly decreases on \([1,\infty)\). This \(w\) is decreasing in \(t\); its integral is continuous and strictly increases from zero as \(T\) increases from zero. Choose small \(T\) giving integral \(M\), so the global pointwise bound is attained by a radial concave profile. As \(F'(1)=1/2\), \(F''(1)=-1/2\), it gives \(w=1+T-t+O(T^2)=1+M-t+O(M^2)\) on the active interval. Then \(s=w\) and \(D(s)=(w-1)^2/4+O(M^3)\). Using (9), and replacing the \(O(M^2)\) mismatch in active endpoints in the cubic-order integrals, the radial optimum satisfies
\[
 \frac{\pi-I_{\rm rad}(M)}{2\pi}
     =\frac{M}{2}-\frac{M^2}{4}+\frac{M^3}{12}+O(M^4).
\tag{10}
\]

Now let \(a=11/10\), \(c=1+aM\), and \(N_M=\lfloor\pi/(M\sqrt{2a})\rfloor\). For \(M\) small this is positive. Place \(N_M\) equally spaced unit vectors \(e_i\) on the circle. Take the admissible concave function
\[
 u_M(x)=\min\big\{M,\ c(1-|x|),\ \min_i(1-e_i\cdot x)\big\}.
\tag{11}
\]
All terms are nonnegative on the disk and the trace is zero. If \(\delta(\theta)\in[0,\pi/N_M]\) is the angular distance to the nearest vector and \(b_\delta=1-\cos\delta\), the two nonflat competitors at depth \(t\) are \(ct\) and \(t+(1-t)b_\delta\). The active interval reaches the plateau at \(T=M+O(M^2)\) uniformly because \(\delta=O(M)\). Where the first nonflat competitor is selected, \(s=w=c\); where the second is selected, \(s=1,\ w=1-b_\delta\). Equality \(s-w=u_M-tw\) in (4) holds on both branches (here \(R=1\)). Therefore
\[
 \int_0^T(s-w)(1-t)\,dt
    =\int_0^T(T-2t)(w-1)\,dt+O(M^4),
\tag{12}
\]
using \(u_M(t)=\int_0^t w\), \(|w-1|=O(M)\), and \(|u_M-tw|=O(M^2)\). Replacing \(T\) inside the coefficient in (12) by \(M\) changes it by \(O(M^4)\).

At rescaled depth \(t=M\tau\), the angular fraction of the active interval whose branch is \(ct\) tends to \(1-\sqrt{\tau}\) for \(0<\tau<1\). In fact \(ct< t+(1-t)b_\delta\) precisely when \(aM^2\tau<(1-M\tau)b_\delta\), and under uniform \(\theta\), \(\delta/M\) is uniform on \([0,\pi/(N_M M)]\to[0,\sqrt{2a}]\). At a fixed \(\tau<1\), the plateau does not intervene for small \(M\). The rescaled active endpoint differs from 1 by \(O(M)\); since the cubic-order integrands are uniformly bounded after rescaling, dominated convergence applies. From (9), (12), \(w-1=aM\,\mathbf1_{\{ct\ \mathrm{active}\}}+O(M^2)\), and \(D(s)=\tfrac14a^2M^2\,\mathbf1_{\{ct\ \mathrm{active}\}}+O(M^3)\), the cubic gain coefficient per boundary length is
\[
 \int_0^1\left[\frac{a}{2}(2-3\tau)-\frac{a^2}{4}\right]
                   (1-\sqrt{\tau})\,d\tau
 =\frac{11a}{60}-\frac{a^2}{12}=\frac{121}{1200}.
\]
This exceeds \(1/12\) by \(7/400\). Applying (11) as a trial and subtracting (10) gives the lower bound of (2) after multiplying by \(2\pi\). The upper order in (2) follows from (1) and (10) with \(P=\int H=2\pi\). No regularity of actual minimizers other than that used in Sections 1–2 is needed.