# Santaló's contained-segment problem at the longest-length endpoint

Research manuscript. Independently checked internally; not externally refereed.

For a planar convex body \(K\), write
\[
 M_\ell(K)=\int_0^{2\pi}|K\cap(K-\ell(\cos\theta,\sin\theta))|\,d\theta .
\]
This is the motion-invariant measure of **oriented** segments of length \(\ell\) contained in \(K\). The unoriented measure is half of it in the same convention. Put \(R=P/2\) for the prescribed perimeter \(P\).

**Theorem.** As \(\ell\uparrow R\),
\[
 \sup_{\operatorname{per} K=P}M_\ell(K)
 \ \sim\ \frac{\mathsf C}{R}(R-\ell)^3,\qquad 
 \mathsf C=\frac{8}{3\mathsf B^2},
 \tag{1}
\]
where \(\mathsf B\) is specified below by a unique universal ordinary differential equation. Every near-maximizing sequence has the same normalized diameter deficit and the same two rescaled tip shapes, as specified in §4. This gives the sharp long-segment endpoint, not the optimizers at every fixed length.

The exact target is in Santaló, *Integral Geometry*, §1.3, in Chern (ed.), *Studies in Global Geometry and Analysis* (1967), pp. 147–193; see the [author archive, 1989 reprint p. 307](https://dugifonsespecials.udg.edu/bitstream/handle/10256.2/8234/SANTAL%C3%93%20047.pdf?isAllowed=y&sequence=1#page=5) and the [archive bibliography](https://fonsespecials.udg.edu/lluis-santalo/el-fons/). He asks which convex regions of fixed perimeter maximize this measure for a given length. His [1986 follow-up §3, pp. 680–681](https://dugifonsespecials.udg.edu/bitstream/handle/10256.2/10182/SANTAL%C3%93%20205.pdf?isAllowed=y&sequence=1#page=4) gives chord representations and bounds including (3.8), integrated over **all** lengths; it does not give the sharp pointwise long-length asymptotic. The Enns–Ehlers problem settled there concerns a different chord average. Targeted searches for the endpoint, fixed-perimeter pointwise problem and modern problem/research repositories did not locate an exact prior. This is unrelated to the Santaló diagram's Reuleaux endpoint.

The universal functions \(p,q\) are in \([0,1]\) on \([0,T]\), with \(p\) strictly decreasing and \(q\) strictly increasing. Their endpoint data and interior equation are
\[
 (p(0),q(0))=(1,0),\quad (p(T),q(T))=(0,1),\quad
 q'(0)=p'(T)=0,\qquad
 p''=\frac{q}{\sqrt{1-q^2}},\quad q''=\frac{p}{\sqrt{1-p^2}} .
 \tag{2}
\]
They are \(C^1\) on the closed interval and smooth inside. Existence and uniqueness are proved below (including the unique \(T\)); \(q(s)=p(T-s)\). Define
\[
 \mathsf B=\int_0^T
     \left(\frac{1}{\sqrt{1-p^2}}+\frac{1}{\sqrt{1-q^2}}-1\right)ds,\quad
 t_*=\frac{T}{\mathsf B},\quad
 F_*(x)=\frac{q'(\mathsf B x)}{\mathsf B}\quad (0\le x\le t_*),
 \tag{3}
\]
and extend \(F_*\) constantly for \(x\ge t_*\). Numerically, \(T\approx1.21563\), \(\mathsf B\approx2.35010\), \(t_*\approx0.51727\), and \(\mathsf C\approx0.48283\). These are descriptive approximations; the exact coefficient is (1)–(3).

## 1. Reduction to two half-width profiles

By scaling, take \(P=2\) and \(\ell=1-\epsilon\). A body of diameter \(D<\ell\) has zero measure, so restrict to \(1-\epsilon\le D\le1\), put its diameter endpoints at \((0,0),(D,0)\), and set \(t_\epsilon=(D-\ell)/\epsilon\in[0,1]\). The whole body lies in \(0\le x\le D\) and contains the axial segment. The triangle on these endpoints and \((x,y)\in K\) has perimeter at most 2 by monotonicity of convex perimeter. Thus
\[
 (\sqrt{x^2+y^2}-x)+(\sqrt{(D-x)^2+y^2}-(D-x))\le2\epsilon .
 \tag{4}
\]
In particular \(y^2\le4\epsilon\min(x,D-x)+4\epsilon^2\), and globally \(|y|=O(\sqrt{\epsilon})\). For a segment of length \(\ell\), the squared vertical displacement is initially \(O(\epsilon)\), so the absolute horizontal displacement is at least \(1-O(\epsilon)\). Its endpoints must therefore have \(x=O(\epsilon)\) and \(D-x'=O(\epsilon)\), or the reverse. Equation (4) then improves each endpoint height to \(O(\epsilon)\), and the angle to \(O(\epsilon)\) from \(0\) or \(\pi\). All constants are uniform, even for varying bodies. In particular \(M_\ell(K)=O(\epsilon^3)\).

At each tip rescale both coordinates by \(\epsilon\), reflecting the right tip horizontally. Write the vertical intervals as
\[
 I^{L,R}_\epsilon(x)=[-f^{L,R}_{\epsilon,-}(x), f^{L,R}_{\epsilon,+}(x)],
 \qquad 0\le x\le D/\epsilon .
\]
The four functions are nonnegative concave, zero at the true diameter endpoints, and uniformly bounded on every bounded rescaled \(x\)-interval by (4). Thus along any sequence one can pass to a subsequence on which \(t_\epsilon\to t\) and the functions converge locally uniformly on \(0<x<\infty\). Each limit is nonnegative concave on an entire half-line, hence nondecreasing, with a possibly positive right limit at zero. Set \(F_{L,R}=(f^{L,R}_++f^{L,R}_-)/2\) and use right limits at zero. Let \(I_{L,R}\) denote the limiting intervals.

On the orientation interval near zero, put \(z=\ell\sin\theta/\epsilon\), with bounded \(z\) as proved above. Then \(d\theta=(\epsilon/\ell)(1+O(\epsilon^2))\,dz\) and the rescaled sum of tip coordinates is
\[
 t_\epsilon(z)=(D-\sqrt{\ell^2-\epsilon^2z^2})/\epsilon=t_\epsilon+O(\epsilon).
\]
The overlap area in the integrand of \(M_\ell\) is
\(\epsilon^2\int |I_\epsilon^L(x)\cap(I_\epsilon^R(t_\epsilon(z)-x)-z)|\,dx\), with an interval interpreted as empty outside its domain. For \(x\ne0,t\) the rescaled integrand converges, and it is bounded on a common compact \((x,z)\)-rectangle. Equivalently one can enlarge the rectangle to contain the support of the limiting intervals, which is bounded by (4) on \(0\le x\le1\). If \(t=0\) the nonempty \(x\)-range shrinks to zero. The opposite orientation gives the same integral by evenness of the covariogram. Fubini using the product of the interval lengths gives the exact subsequential limit
\[
 \epsilon^{-3}M_\ell(K)\longrightarrow
 2\int_0^t\!\int_{\mathbb R}|I_L(x)\cap(I_R(t-x)-z)|\,dz\,dx
 =8\int_0^t F_L(x) F_R(t-x)\,dx .
 \tag{5}
\]

For a half-width \(F\) from either tip on \([0,t]\), record the (nonnegative) derivative measure \(\mu\), including an atom \(F(0+)\) at zero; thus \(F(x)=\mu([0,x])\) away from endpoint conventions immaterial to integration. For any positive finite measure \(\mu=a\,dx+\mu_s\) on \([0,t]\) set
\[
 E_t(\mu)=\int_0^t(\sqrt{1+a^2}-1)\,dx+\mu_s([0,t]).
\]
This is the excess of graph length over the horizontal length, including any vertical jump. The sum of the excesses of the upper and lower boundary arcs of \(K\), before rescaling, is \(2-2D=2\epsilon(1-t_\epsilon)\). On disjoint rescaled tip ranges \([0,L]\), Jensen's inequality for the two derivatives at each tip bounds from below twice the excess of the averaged half-width. This passes to the limit: for any \(b>0\), graph length on \([b,L]\) is lower semicontinuous by the polygonal definition of length, and from \((0,0)\) to \((b,F_\epsilon(b))\) its lower bound is the straight-line distance. Sending \(b\downarrow0\) counts the possible height jump \(F(0+)\). There are no interior jumps of the concave limits. In particular restricting to \([0,t]\) gives
\[
 t+E_t(\mu)+E_t(\nu)\le1 .
 \tag{6}
\]
The same argument before Jensen also bounds the sum of the four separate graph excesses over **every** finite rescaled tip range by \(2(1-t)\). The limiting objective in (5) is \(8J_t(\mu,\nu)\), where
\[
 J_t(\mu,\nu)=\iint (t-x-y)_+\,d\mu(x)\,d\nu(y).
 \tag{7}
\]

## 2. Solve the relaxed tip optimization

Maximize (7) under (6) for \(0\le t\le1\) and all positive measures on \([0,t]\), initially without the concavity constraint. A maximizer exists: rescale both measure domains to \([0,1]\) without changing their masses. For a rescaled measure \(\widetilde\mu=\widetilde a\,dx+\widetilde\mu_s\), the energy is
\[
 \int_0^1(\sqrt{t^2+\widetilde a^2}-t)\,dx+\widetilde\mu_s([0,1]),
\]
including the continuous formula in \(t\) for fixed measure at \(t=0\). It is jointly lower semicontinuous as the vector measure total variation of \((t\,dx,\widetilde\mu)\) minus \(t\). Mass is bounded by \(E_t+t\le1\). The objective becomes \(t\iint(1-x-y)_+\,d\widetilde\mu\,d\widetilde\nu\), continuous for weak convergence on a compact square. The maximum is positive, for example take \(t=1/3\) and both measures \((1/3)\delta_0\). Hence \(0<t<1\) at any maximizer.

Scaling all lengths by \(s>0\) sends \(t\mapsto st\), \(\mu\mapsto s(D_s)_*\mu\), \(\nu\mapsto s(D_s)_*\nu\), where \(D_s(x)=sx\), and scales each energy by \(s\) and \(J\) by \(s^3\). The budget is therefore saturated, and an optimizer also maximizes \(J/(t+E_\mu+E_\nu)^3\) over all positive budgets. At an optimizer write \(J=J_t(\mu,\nu)>0\) and \(\lambda=3J\). For fixed \(t,\nu\) put \(k_\nu(x)=\int(t-x-y)_+\,d\nu(y)\). The maximizing \(\mu\) also maximizes
\[
 \int k_\nu\,d\mu-\lambda E_t(\mu)
 \tag{8}
\]
over all positive measures. Indeed, mix \(\mu\) towards any competitor with small mixing weight \(h\). The objective has first difference \(h\int k_\nu\,d(\widetilde\mu-\mu)\), and the new budget is at most \(1+h(E_t(\widetilde\mu)-E_t(\mu))\) by convexity. The normalized ratio cannot increase; divide by \(h\) and take the limit. The same assertion holds with the roles exchanged.

Adding an atom in (8) shows \(k_\nu\le\lambda\) pointwise. Since the positive part of \(k_\nu\) is strictly decreasing, the only possible atom or singular mass is at zero, and only when \(k_\nu(0)=\lambda\). Away from zero the optimal density is the unique scalar optimum
\[
 a(x)=\frac{k_\nu(x)/\lambda}{\sqrt{1-(k_\nu(x)/\lambda)^2}},
\]
including density zero if the kernel is zero. To justify pointwise optimization, on every compact interior interval \(k_\nu<\lambda\) and the prescribed density is bounded; replacing the density there wherever it is not optimal would increase (8). This profile is nonnegative and nonincreasing, so the optimal width is indeed concave and nondecreasing. Do the same for \(\nu\).

Put \(p(x)=k_\nu(x)/\lambda\), \(q(x)=k_\mu(t-x)/\lambda\), \(F(x)=\mu([0,x])\), \(G(x)=\nu([0,t-x])\). Then for \(0<x<t\),
\[
 p'=-G/\lambda,\quad q'=F/\lambda,\quad
 F'=p/\sqrt{1-p^2},\quad G'=-q/\sqrt{1-q^2}.
 \tag{9}
\]
The derivatives and identities are classical in the interior. In particular \(p(t)=q(0)=0\), and
\[
 H=\sqrt{1-p^2}+\sqrt{1-q^2}-1-FG/\lambda
\]
is constant. To find it, stretch only the horizontal coordinates by \(s\), leaving the profile heights (measure masses) unchanged. Then \(J_s=sJ\); the new budget \(B(s)\) is differentiable at 1 with
\[
 B'(1)=\int_0^t(\sqrt{1-p^2}+\sqrt{1-q^2}-1)\,dx.
\]
Indeed the absolutely continuous energy integrand becomes \(\sqrt{s^2+a^2}-s\), its derivative is bounded uniformly near 1, and singular masses are unchanged. Maximality of \(J_s/B(s)^3\) and \(B(1)=1\) give \(B'(1)=1/3=J/\lambda\). Since \(\int_0^t FG=J\), the constant \(H\) is zero.

Now \(H(0+)=0\) reads \(\sqrt{1-p(0)^2}=F(0+)G(0+)/\lambda\), with \(G(0+)>0\). If \(F(0+)>0\) then there is an atom at zero and \(p(0)=1\), a contradiction; therefore \(F(0+)=0\) and \(p(0)=1\). At the right endpoint the same argument gives \(G(t-)=0\), \(q(t)=1\). Both measures have no atoms. From (9), \(q'(0)=p'(t)=0\), and \(p'(0)<0<q'(t)\). The two densities are positive near their own zeros of the width, so both kernels are positive throughout the open interval; \(p\) decreases strictly and \(q\) increases strictly. Rescale \(x=\sqrt{\lambda}\,s\). This gives precisely (2), with \(T=t/\sqrt{\lambda}\).

## 3. Uniqueness, normalization and realization

Uniqueness of (2) follows by cooperative shooting comparison. Any solution has \(p'(0)<0\); in fact \(p''>0\) inside and \(p'(T)=0\). If two solutions have different initial \(p'\), order them with \(p_1'(0)<p_2'(0)\). Initially \(p_1<p_2\); since \(q''\) is strictly increasing in \(p\), and the initial \(q,q'\) are equal, this implies \(q_1<q_2,\ q_1'<q_2'\) on that initial interval. Now \(p''\) is strictly increasing in \(q\), so both strict orders in values and first derivatives persist through the common interior, by integration. This argument is valid at the singular initial endpoint: \(1-p_i(s)\asymp s\) there by the initial derivatives, so \(q_i''=O(s^{-1/2})\) is integrable. If \(T_1<T_2\), then \(p_1'(T_1)=0<p_2'(T_1)\), contrary to strict decrease of \(p_2\). If \(T_2\le T_1\), then \(p_1(T_2)<p_2(T_2)=0\), also impossible. The strict value difference at a finite endpoint follows from the already strict derivative gap on a positive interval. For equal initial derivatives the singular initial-value uniqueness can be seen directly: on a sufficiently small interval both \(1-p_i\asymp s\), \(q_i=O(s^{3/2})\). Put \(D=\sup_{0<s<h}|p_1(s)-p_2(s)|/s\). The mean-value bound for \(p/\sqrt{1-p^2}\) is \(C s^{-3/2}\); integrating twice gives \(|q_1(s)-q_2(s)|\le C D\,s^{3/2}\). The right side of the \(p''\) equation is ordinary Lipschitz near zero, so a further two integrations give \(|p_1(s)-p_2(s)|\le C'D s^{7/2}\). Hence \(D=0\) for sufficiently small \(h\); ordinary uniqueness then holds up to the first endpoint. This proves uniqueness, including \(T\). Swapping \(p,q\) and reversing \(s\) gives another solution, so \(q(s)=p(T-s)\).

In these coordinates the width profiles are \(\sqrt{\lambda}\,q'(s)\) and its reflection about the center of the interval in index \(x\). The budget becomes \(\sqrt\lambda\,\mathsf B=1\): in (9) \(\sqrt{1+(F')^2}=1/\sqrt{1-p^2}\) and the other arc has the corresponding \(q\) factor. The integral is finite because \(1-p(s)\asymp s\) and \(1-q(s)\asymp T-s\) at the endpoints. Thus \(t=t_*\), \(J=1/(3\mathsf B^2)\), and the two half-widths as functions of their own inward argument coincide with \(F_*\) in (3). At \(x=t_*\) the derivative of this shape is zero. This completes the exact solution of the relaxed problem, not just a bound.

For a lower bound in the original problem, take a body symmetric about its long axis, with horizontal endpoints at \(0,D_\epsilon=1-\epsilon(1-t_*)\). Define its half-width near the left tip by \(\epsilon F_*(x/\epsilon)\), near the right tip by \(\epsilon F_*((D_\epsilon-x)/\epsilon)\), and elsewhere by the common plateau height. For small \(\epsilon\) the two tip ranges are disjoint. Concavity of the two profiles and the horizontal plateau make this a convex body. The graph-length formula and the exact budget in (6) give perimeter 2. Its horizontal endpoints need not be proved to realize the diameter for this lower bound: the displayed sections alone, integrated over bounded \(z\) and their reverse orientations exactly as in (5), give the limiting lower bound \(8J\). The cutoffs in \(z\) can include the whole limiting overlap support. The upper bound from §1 holds for all sequences and uses actual diameter endpoints. Scaling back to perimeter \(P\) proves (1).

## 4. Asymptotic rigidity of the two tips

Normalize \(P\) to 2 as above, and take any sequence whose value divided by the right side of (1) tends to one. In true diameter coordinates, every subsequential limit of the four tip functions from §1 gives a maximizer of the relaxed problem. By uniqueness, \(t=t_*\), equivalently
\[
 \frac{1-D}{\epsilon}\ \longrightarrow\ 1-t_*,
\]
and both averaged half-width functions equal \(F_*\) on \([0,t_*]\). The relaxed widths already consume the entire length budget on this interval. Comparing the four individual arc-length lower bounds in §1 with Jensen's inequality shows equality in Jensen there and zero further excess on every fixed range outside it. At zero the averaged limit is \(0\), so both nonnegative upper and lower limits start at \(0\). Strict convexity of \(v\mapsto\sqrt{1+v^2}\) forces their derivatives, and hence their functions, to coincide on each tip. Zero additional arc excess forces all four functions to be constant beyond \(t_*\). This identifies every subsequential limit locally uniformly on \(0<x<\infty\), hence the whole normalized sequence. The convergence includes \(x=0\) on bounded intervals: for \(0\le x\le b\), concavity and the known zero at the far endpoint give \(f_\epsilon(b)\ge f_\epsilon(x)(D/\epsilon-b)/(D/\epsilon-x)\); first take the sequence limit at \(b>0\) and then \(b\downarrow0\). In original units tip displacements are scaled by \(R-\ell\) and the diameter deficit is \((R-\operatorname{diam}K)/(R-\ell)\to1-t_*\).
