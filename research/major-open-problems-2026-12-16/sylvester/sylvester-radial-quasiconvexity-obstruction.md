# The shaken profile functional is not quasiconvex

This is a method obstruction, **not** a counterexample to the tetrahedral bound. Consider the family remaining after the [rectangular-shaking reduction](sylvester-rectangular-shaking.md):
\[
 K_L=\{(x,y,t): x,y\ge0,\ 0\le q=x+y\le1,\ 0\le t\le L(q)\},
\]
where \(L\ge0\) is concave nonincreasing. Within a fixed volume slice \(\int_0^1qL(q)\,dq=V\), normalized expected tetrahedron volume is not even quasiconvex. There are admissible \(L,u\) for which \(m(K_L)>m(K_{L+\epsilon u}),m(K_{L-\epsilon u})\) for all sufficiently small \(\epsilon>0\).

This rules out a tempting completion of the homothetic-section theorem: the nonnegative concave nonincreasing profiles are positive mixtures of constants and the functions \(\min(1,(1-q)/(1-a))\), \(0\le a<1\). Indeed the quadratic-free slope representation is the positive linear combination of \(1\), \(1-q\), and \((1-a)-(q-a)_+\) from the distribution of decreases of the slope (or by approximation with piecewise-linear profiles). After volume-normalization their bodies are the already controlled frusta, including a tetrahedron and a prism. But convexity or even quasiconvexity of the functional on this profile slice is false. No conclusion about a weaker maximum-at-frusta principle is drawn.

## 1. Negative vertical potential derivative near a short tip

Use \(p(q,\alpha,t)=(q\alpha,q(1-\alpha),t)\), \(0\le\alpha\le1\); the volume element is \(q\,dq\,d\alpha\,dt\). For any body \(K\) and fixed point \(p\) let
\[
 \Phi_K(p)=\int_{K^3}|\det(X_2-p,X_3-p,X_4-p)|\,dX_2\,dX_3\,dX_4 .
\]
This raw one-slot potential is differentiable in \(t=p_t\) everywhere. The determinant is affine in \(p_t\), with bounded derivative on any bounded collection of points; the set with determinant zero has measure zero for any fixed \(p\) and full-dimensional \(K\), by the nonzero polynomial criterion. Thus its derivative is obtained by integration of the sign times the determinant derivative. It is continuous in \(p\), by the same reasoning and dominated convergence. This derivative also converges when the body varies by symmetric difference of vanishing volume within one bounded set, uniformly in \(p\) over bounded sets for the body-change term: bound the difference of the integrals by the measure of the symmetric difference of their threefold products times the common bound for the determinant derivative.

Take the unit triangular prism \(P=\{x,y\ge0,\ x+y\le1,\ 0\le t\le1\}\). For fixed \(p=(\alpha,1-\alpha,0)\), condition on all sampled horizontal coordinates. As a function of its vertical coordinate \(t\), the determinant is
\[
                c(t-1/2)+W,\qquad
                W=\sum_{i=2}^4 c_i((X_i)_t-1/2).
\]
Here \(c\) is a signed twice-area of the three projected sample points, nonzero a.e.; \(\sum c_i=-c\) by vertical translation invariance. The random variable \(W\) is symmetric continuous and assigns positive probability to a neighbourhood of zero, since the independent vertical samples are centred uniforms and at least one \(c_i\ne0\). The conditional derivative of the absolute determinant mean at \(t=0\) is consequently
\[
                -|c|\,\Pr(|W|<|c|/2)<0 .
\]
Thus \(\partial_t\Phi_P\) is strictly negative everywhere on the base edge \(p(1,\alpha,0)\). Compactness and continuity make this uniform in \(\alpha\).

Now choose \(a<1\) close enough to one, and put
\[
       L(q)=1-\left(\frac{(q-a)_+}{1-a}\right)^2 .
\]
It is nonnegative, concave, and nonincreasing, with \(L(1)=0\), and \(K_L\) tends to \(P\) in volume as \(a\to1\). Hence for some \(\eta>0\) and this fixed \(a\) there is a nonempty interval arbitrarily close to \(1\), contained in \((a,1)\), on which
\[
       D(q):=\int_0^1 \partial_t\Phi_{K_L}(p(q,\alpha,L(q)))\,d\alpha
              \le -\eta .
\]
Both the first and second derivatives of \(L\) in \(q\) are strictly negative there.

## 2. A controlled volume-preserving perturbation

Write
\[
  \overline\Phi(q)=\int_0^1\Phi_{K_L}(p(q,\alpha,L(q)))\,d\alpha
\]
and let \(\Psi(p,p')\) be the raw analogous two-slot potential integrating over \(K_L^2\). It is bounded by a finite constant \(M\) on the top surface (bound the determinant on the compact containing box). Shorten the preceding interval to an open \(J\Subset(a,1)\) with \(12M\int_J q\,dq<4\eta\). Choose a nonzero \(u\in C_c^\infty(J)\) with
\[
             \int_J q u(q)\,dq=0,\qquad
             \int_J q u(q)\overline\Phi(q)\,dq=0.
\]
There are only two homogeneous linear conditions, so a nonzero solution exists using any three linearly independent bumps in \(J\). For sufficiently small \(|s|\), \(L+s u\) is nonnegative, decreasing on \(J\), and concave there by the strict margins for \(L\) and bounded \(u,u',u''\). It agrees with \(L\) off \(J\) and near its endpoints, so it remains globally concave and nonincreasing. It has exactly the same volume by the first condition.

Let \(N(s)\) be the integral of the absolute determinant over \(K_{L+s u}^4\). Then \(m(K_{L+s u})=N(s)/(6V^5)\). Differentiating the four variable upper integration limits and using symmetry gives
\[
 \begin{split}
 N'(0)&=4\int_J q u(q)\overline\Phi(q)\,dq=0,\\
 N''(0)&=4\int_J q u(q)^2 D(q)\,dq\\
 &\quad +12\int_{J^2} q q' u(q)u(q')
       \int_{[0,1]^2}\Psi(p(q,\alpha,L(q)),p(q',\alpha',L(q')))\,d\alpha\,d\alpha'\,dq\,dq'.
 \end{split}
\]
The two-slot term simply evaluates two different boundary endpoints. The one-slot term differentiates along the moving endpoint; dominated convergence for the derivative of \(\Phi\), justified above, applies. Equivalently differentiate first the separate one-slot boundary integrals: on second differentiation changes in other slots use continuous integrands at their integration endpoints, while the moving first endpoint uses the bounded sign derivative after integrating the other slots.

By Cauchy–Schwarz the absolute value of the two-slot term is at most \(12M(\int_J q|u(q)|\,dq)^2\le12M(\int_J q\,dq)\int_J q u(q)^2\,dq\). The first term is at most \(-4\eta\int_J q u(q)^2\,dq\). The short support gives \(N''(0)<0\). Both endpoints of the small admissible segment therefore have strictly smaller \(m\) than its midpoint, as asserted.
