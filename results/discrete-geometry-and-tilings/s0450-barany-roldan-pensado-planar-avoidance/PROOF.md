# Planar lattice avoidance: every maximizing profile is given by scalar quadrature

This is a companion to [the sharp large-area variational formula](barany-roldan-pensado-planar-void-variational-maximum.md), not a new problem count. It reduces its sharp constant from a search over convex bodies to a one-real-parameter maximum of explicit quadratures. It characterizes the profiles of asymptotically maximizing bodies, not the exact finite-area argmax. It does not assert uniqueness of the scalar maximizer or a certified numerical optimum.

## Statement

For \(0\le a<1\) set
\[
 F(a)=\sum_{m\in\mathcal P}\big(1-|m|+|m|a\big)_+,
\]
where \(\mathcal P\) consists of primitive unoriented nonzero vectors of \(\mathbb Z^2\). For any \(0<b<1\), put \(\Delta_b(a)=F(b)-F(a)\) on \([0,b)\), and let \(k_b>0\) be the unique solution of
\[
 \int_0^b v_b(a)\,da=1,\qquad
 v_b(a)=\max\{1,\sqrt{k_b/\Delta_b(a)}\}.                       \tag{1}
\]
The sharp constant \(M\) of the companion is exactly
\[
 \boxed{
 M=\max_{0<b<1}\frac{(1-\int_0^b v_b(a)^{-1}\,da)
       (F(b)-\int_0^b\Delta_b(a)v_b(a)\,da)}{\pi}.
 }                                                           \tag{2}
\]
Every globally maximizing normalized profile is, up to the transformations below, obtained by inverting the rising branch defined by \(x=-1+\int_0^a v_b(z)\,dz\) and reflecting it about \(x=0\), for a maximizer \(b\) of (2). In these coordinates the cap has no plateau, has derivative zero at its peak, and is linear or quadratic on each of finitely many intervals. The corresponding limiting physical width parameter is \(t=1-b\). A necessary scalar equation at any maximizing \(b\) is
\[
 k_b=F(b)-\int_0^b(\Delta_b(a)-k_b)_+\,da.                    \tag{3}
\]
All quadratures in (1)–(3) are elementary, since at a specified \(b<1\) only the finitely many thresholds \(a=1-|m|^{-1}\le b\) occur.

## 1. Support function normal form

Use the notation of the companion. Its existence and corner theorem gives a central maximizer \(C=-C\) and \(0<t<1\). On the active support-slope interval \(I=(s_-,s_+)\), put \(h(s)=h_C((s,1))\), with \(h(s_\pm)=H=1/(2t)\). The body is exactly the intersection of the strips \(|sx+y|\le h(s)\) for \(s\) in the closure of \(I\). By replacing the body by an invertible horizontal scaling and shear \((x,y)\mapsto(\alpha x,y+\beta x)\), send the slope interval to \((-1,1)\): the new support value at \(s\) becomes the old support value at \(\alpha s+\beta\). The area multiplies by \(\alpha>0\) and the slope integral by its inverse, so the objective is invariant. The common support value stays \(H\), and the opposed corners now have coordinates \((H,0)\), \((-H,0)\). Set \(u(s)=1-h(s)/H\). Thus \(u\) is concave, 1-Lipschitz, nonnegative, vanishes at \(\pm1\), and has maximum \(b=1-t\), since the minimum support on this slope interval was \(1/2\) by vertical normalization of the original profile.

Conversely, given such a concave \(u\) of peak \(0<b<1\), take \(t=1-b\), \(H=1/(2t)\) and \(h(s)=H(1-u(s))\) for \(-1\le s\le1\). Extend \(h(s)=H|s|\) outside the interval. This is convex and \(H\)-Lipschitz. For each interior \(s\) and \(x\in\partial h(s)\), the point \((x,h(s)-sx)\) obeys every upper strip inequality by the supporting-line inequality. It obeys every lower strip inequality as well: the upper envelope \(g(x)=\inf_{-1\le z\le1}(h(z)-zx)\) is concave on \([-H,H]\), with \(g(\pm H)=0\), because \(h(z)\ge H|z|\) by endpoint Lipschitz. Hence \(g(x)\ge0\), the reflected lower envelope is \(-g(-x)\le0\), and the upper point is in the centrally symmetric strip intersection. This also proves that the support values of the intersection are exactly \(h(s)\). A shear moving a minimum support slope to zero makes the vertical height one and preserves the objective. A zero subgradient at that minimum yields the vertical chord through \(x=0\) of length one. Then restore horizontal width one by horizontal scaling, giving a legitimate profile in the compact domain of the companion. Hence every such cap is realizable.

For \(|x|\le H\), the upper boundary is \(g(x)\). One way to calculate its integral with no smoothness assumption is
\[
 g(x)=h(-1)+x-\int_{-1}^1 (x-h'(s))_+\,ds.
\]
Indeed \(h(s)-sx\) is convex and decreases exactly where \(h'(s)<x\), up to a possibly flat minimum interval. Fubini gives \(\int_{-H}^{H}(x-h'(s))_+\,dx=(H-h'(s))^2/2\); also \(\int h'=h(1)-h(-1)=0\). Thus the area is \(2\int g=2H^2-\int h'^2\). Substituting \(2tH=1\) into the objective gives
\[
 {\cal V}(u)=\frac{(2-\int_{-1}^1 u'^2)\int_{-1}^1F(u)}{4\pi}.    \tag{4}
\]

## 2. Symmetry and peak regularity

The class in (4) can equivalently allow all nonnegative 1-Lipschitz caps with zero endpoints and maximum less than one. In fact replace a cap by its least concave majorant. It agrees at endpoints, is still 1-Lipschitz, and has the same maximum: the minimum of the two affine endpoint Lipschitz bounds and the constant peak is itself a concave majorant. On the open noncontact intervals the majorant is the chord between the endpoints, as follows from the one-dimensional concave-envelope construction by chords between contact points. The energy does not increase, by Cauchy–Schwarz on each such interval and equality a.e. of derivatives on the contact set. The \(F\) integral cannot decrease, as \(F\) is increasing. Consequently every original global optimizer is also optimal in this relaxed class.

Let an optimal concave cap have peak \(b\). On levels \(a\in(0,b)\), the two inverse branches have absolute derivatives \(v_1(a),v_2(a)\ge1\). They are locally absolutely continuous inverses and their derivatives are nondecreasing. All their length integrals are finite: on compact subintervals of \((0,b)\) the inverse branches are convex and locally Lipschitz, and the total variation up to their finite endpoints is the integral of the derivative by monotonicity and continuity there. Their sum and the possible top plateau determine the distribution of values of \(u\). Replacing both derivatives by \((v_1+v_2)/2\) retains the distribution, retains concavity and the Lipschitz constraint, and weakly lowers the energy since \(1/v\) is strictly convex. Equality forces \(v_1=v_2\) almost everywhere. The objective at a maximizer is positive, so this gives actual symmetry.

A positive-width plateau at the peak cannot be optimal: add a small smooth nonnegative bump supported strictly inside that plateau in the relaxed class, with sufficiently small coefficient to preserve \(u<1\) and the Lipschitz bound. The energy rises only quadratically while the \(F\) integral rises at least linearly (the unit primitive vectors alone give slope two). The two one-sided peak slopes must vanish: otherwise by symmetry they have absolute value \(\ell>0\), and clipping at \(b-\epsilon\) removes two peak flanks of length \(O(\epsilon)\) with total energy at least \(2\ell\epsilon\) by change of variables. The loss of \(F\) integral is \(O(\epsilon^2)\) because \(F\) is Lipschitz locally at \(b<1\). Both changes contradict optimality by (4).

## 3. Scalar characterization

By symmetry and no plateau, the derivative \(v\) of the increasing inverse branch of any optimizer satisfies \(\int_0^b v=1\), \(v\ge1\) and \(v(a)\to\infty\) at the peak. With \(A=1-\int_0^b v^{-1}>0\) and \(B=F(b)-\int_0^b\Delta_b\,v>0\), formula (4) is \(AB/\pi\). For fixed \(b\) optimize also against bounded perturbations of \(v\) with integral zero and \(v\ge1\): such perturbed inverse profiles are still 1-Lipschitz in the relaxed class, and need not be concave. The first-variation density is \(B/v^2-A\Delta_b\). Variations supported on regions where \(v\ge1+\eta\) prove it is a common constant there, and then on \(\{v>1\}\) by letting \(\eta\downarrow0\); a transfer from those regions to \(\{v=1\}\) proves the density is at most that constant on \(\{v=1\}\). Near the peak \(v\to\infty\) and \(\Delta_b\to0\), so the constant is zero. Solving these equations gives (1) with \(k_b=B/A\). The left side of (1) is continuous and strictly increasing in \(k_b>0\), goes to \(b<1\) at zero, and goes to infinity. Indeed \(\Delta_b(a)\) is comparable to \(b-a\) with positive constants locally at \(b\), so the singularity is integrable; for strictness use the interval arbitrarily close to \(b\).

Conversely for every \(b\in(0,1)\), the function \(v_b\) in (1) is nondecreasing, is at least one, and has length integral one. Its inverse and reflection give an admissible concave cap. It therefore supplies a value at most \(M\), while at least one global optimizer exists and by the preceding argument must be in this family. This proves (2) and the asserted classification. Substituting \(\Delta_b v_b=k_b/v_b\) on the unsaturated set and \(v_b=1\) on its complement in \(B=k_b A\) gives (3). Finally on an unsaturated interval with no breakpoint of \(F\), the increasing cap satisfies \(u'=\sqrt{\Delta_b(u)/k_b}\); differentiating in its interior gives \(u''=-F'(u)/(2k_b)\), constant. On the saturated interval \(u'=1\). Reflection and the established endpoint behavior give the stated piecewise shape.
