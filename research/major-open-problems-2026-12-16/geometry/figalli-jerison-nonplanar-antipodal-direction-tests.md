# Nonplanar analytic direction paths test convexity

**Theorem.** Let \(E\subset\mathbb R^n\) be measurable with positive finite volume, and \(D\subset\mathbb {RP}^{n-1}\). Suppose the closure of \(D\) contains the projective image of a continuous piecewise-real-analytic path \(e:[0,1]\to S^{n-1}\) with \(e(1)=-e(0)\). The pieces are finitely many, each analytic on a neighborhood of its parameter interval. If the line-length marginals
\[
w_u(y)=\int_{\mathbb R}1_E(y+su)\,ds,\qquad y\in u^\perp ,
\]
have log-concave representatives for all \([u]\in D\), then \(E\) agrees with a convex set up to a null set. No finite perimeter, boundedness, common plane, or transversality of individual incidences is assumed. The condition uses projective directions: a countable dense subset of such a path suffices.

The proof also applies if for some subspace \(V\) of dimension at least two, the closure of \(D\) contains the images of finitely many piecewise-analytic arcs in \(S(V)\) and for every \(\xi\in V\setminus\{0\}\) at least one arc has endpoints on strictly opposite sides of \(\xi^\perp\). In particular, the arcs need not concatenate. The example \(e(t)\) proportional to \((\cos\pi t,\sin\pi t,\varepsilon\sin 3\pi t)\), \(\varepsilon\ne0\), spans a three-space and its projective image contains no projective line: the intersection with each plane is finite by linear independence of the three trigonometric functions and analyticity. Thus the hypothesis genuinely goes beyond a dense circle in a fixed plane.

This extends the [one-plane result](figalli-jerison-one-plane-sharp-direction-test.md) in the same Figalli–Jerison project. [Their original JFA paper](https://people.math.ethz.ch/~afigalli/papers-pdf/How-to-recognize-convexity-of-a-set-from-its-marginals.pdf#page=2) imposes ambient almost-every-direction hypotheses and finite perimeter. The two-dimensional differentiated backprojection/Hilbert-transform link is classical, e.g. [Noo–Clackdoyle–Pack, 2004](https://doi.org/10.1088/0031-9155/49/17/006). The claim here is the exact low-regularity convexity test through nonplanar paths, not priority for planar tomography or for arbitrary nonanalytic direction families.

## 1. Oriented parallel backprojection along a path

Work first in dimension \(m\ge2\), on one arc \(u(t)\) of the stated regularity. Write \(H_t=u(t)^\perp\), \(\pi_t=\pi_{H_t}\), and \(\widehat f(\xi)=\int e^{-i x\cdot \xi} f(x)\,dx\). For \(f\in L^1\), define the distribution
\[
A_u f=\frac1{2\pi i}\int \big[\partial_{u'(t)} (R_{u(t)}f)\big]\circ\pi_t\,dt ,
\]
where \(R_{u(t)}f\) denotes its line marginal. Its Fourier multiplier is the signed difference
\[
a_u(\xi)=\mathbf1_{\{\xi\cdot u(b)>0\}}-\mathbf1_{\{\xi\cdot u(a)>0\}}
\quad\text{a.e.}                                                    \tag{1}
\]
Here \(a,b\) are the two parameter endpoints. The statement and estimates remain true with piecewise differentiation and summation.

To see this without any transversality assumption on the path, first replace the marginal \(R_{u(t)}f\) by a jointly measurable family \(g_t\in L^1(H_t)\) with uniformly bounded \(L^1\) norms, defining an analogous tempered distribution \(B_u g\). The Fourier transform of the lift off \(H_t\) is \(2\pi\) times hyperplane measure with density \(\widehat g_t\). Directional differentiation gives the extra factor \(i\,\xi\cdot u'(t)\); absolute convergence against Schwartz tests follows from the uniform \(L^1\) bound and bounded speed. On each smooth parameter chart take an orthonormal frame \(Q_t:\mathbb R^{m-1}\to H_t\). The map \((t,z)\mapsto \xi=Q_t z\) has absolute Jacobian \(|\xi\cdot u'(t)|\): the normal component of its time derivative follows by differentiating \(u(t)\cdot Q_tz=0\). Its critical image is null by the area formula on bounded boxes. Thus the factor from differentiation cancels the absolute Jacobian, leaving the Lebesgue density
\[
\widehat{B_u g}(\xi)
=\sum_{\substack{t:\;\xi\cdot u(t)=0\\\xi\cdot u'(t)\ne0}}
       \operatorname{sgn}(\xi\cdot u'(t))\,\widehat g_t(\xi) .        \tag{2}
\]
Critical parameter points carry zero measure already before change of variables; multiple roots and piece endpoints affect only a null set of \(\xi\)'s. Constant pieces contribute zero. Taking \(g_t=R_{u(t)}f\) makes \(\widehat g_t(\xi)=\widehat f(\xi)\) on each \(H_t\). At simple roots the signs in (2) are the jumps of \(\mathbf1_{\{\xi\cdot u(t)>0\}}\), which telescope, proving (1).

There is a uniform bound \(M_u\) on the number of roots in (2). For one nonconstant analytic piece project \(\xi\) onto the linear span of its values, and normalize the nonzero projection to a unit vector. This gives a compact family of real-analytic functions of \(t\) none identically zero. If root counts were unbounded, pass to a converging subsequence of normalized directions, use a common complex extension to a neighborhood of the parameter interval, and surround the finitely many zeros on the interval of the limiting function by small disks with zero-free boundary. There are no real zeros for the approximants off the disks, by uniform convergence on the remaining compact set, and Rouché bounds their number in each disk. This is a contradiction; add the bounds for the finitely many pieces. The directions with identically zero dot product on any nonconstant piece form a null set.

By Cauchy–Schwarz in the sum in (2) and the same area formula,
\[
\begin{aligned}
\int_{\mathbb R^m}|\xi|\,|\widehat{B_u g}(\xi)|^2\,d\xi
&\le M_u\int\!\int_{H_t} |\xi|\,|\xi\cdot u'(t)|\,|\widehat g_t(\xi)|^2\,d\xi\,dt\\
&\le M_u\|u'\|_\infty\int\!\int_{H_t}|\xi|^2|\widehat g_t(\xi)|^2\,d\xi\,dt .
\end{aligned}                                                       \tag{3}
\]
Low frequencies are bounded by \(M_u\sup_t\|g_t\|_1\). In particular uniform \(H^1(H_t)\) and \(L^1(H_t)\) bounds on \(g_t\) give \(B_u g\in H^{1/2}(\mathbb R^m)\).

## 2. Local Sobolev regularity and the indicator endpoint

Suppose near a point \(x_0\) the line marginals of \(f\) have a common Lipschitz bound on the balls in \(H_t\) of radius \(r\) centered at \(\pi_t x_0\), uniformly along the given finitely many arcs. Multiplying by smooth radial cutoffs about those centers, supported within radius \(r\) and equal to one up to radius \(r/2\), gives \(g_t\) as in (3): Lipschitz control and the common \(L^1\) bound give a uniform local supremum. Measurability follows by working in smooth moving frames with the \(L^1\) line-integral functions; continuous representatives on these balls can equivalently be obtained by transverse convolution and a pointwise limit. On \(B(x_0,r/2)\), \(A_u f=B_u g\) distributionally, because the derivative in this argument is an ordinary local directional derivative. There is no nonlocal filtering tail at this step. Hence every \(A_u f\) is locally in \(H^{1/2}\) there, and is tempered globally by (1).

Take a smooth partition of unity \(\{\beta_u\}\) on the frequency sphere subordinate to the cones on which the respective endpoints have strictly opposite signs. There \(a_u\) is constant \(+1\) or \(-1\) on each connected sign region. Let \(\chi\) be a smooth radial high-frequency cutoff vanishing near zero and equal to one at large frequency. The symbols \(\chi\beta_u/a_u\), defined as zero off the supporting cones, are smooth bounded order-zero symbols. Therefore
\[
 f=(1-\chi)(D)f+\sum_u (\chi\beta_u/a_u)(D)\,A_u f
\]
is locally \(H^{1/2}\) on the smaller ball. For precision, such a multiplier preserves local \(H^{1/2}\) for a tempered input: cut the input off on an intermediate ball, apply the bounded Fourier multiplier to the resulting global \(H^{1/2}\) function, and note that the contribution of the separated input is smooth on the smaller ball. The last assertion follows from the multiplier kernel being smooth off zero, with all derivatives rapidly decreasing at infinity by integration by parts in Fourier space (derivatives of sufficiently high order of the symbol times any fixed monomial are integrable). The low-frequency term is smooth since \(\widehat f\) is bounded and the cutoff has compact support.

A locally \(H^{1/2}\) indicator is almost everywhere constant on each connected open region where that property holds. Otherwise one distributional directional derivative is nonzero there: a compactly supported smooth test detects it in an open set of directions. For these directions and all sufficiently small \(s>0\), Taylor expansion of the test gives a uniform lower bound \(c s\) on the local integral of \(|f(x+su)-f(x)|\). This is also the integral of the squared difference for an indicator. The local \(H^{1/2}\) Gagliardo seminorm integrates this bound against \(s^{-2}ds\) on an open angular set, a contradiction.

For the antipodal-path condition take \(V=\operatorname{span}\{e(t):0\le t\le1\}\). Choose finitely many starting values \(e(s)\) spanning \(V\). The tail \(e|_{[s,1]}\) followed by the negative head \(-e|_{[0,s]}\) is a continuous piecewise-analytic path from \(e(s)\) to \(-e(s)\), with the same available projective directions. For every nonzero \(\xi\in V\) one of these starting values has nonzero dot product with \(\xi\); the endpoints then have opposite signs. This reduces to the finite-arc hypothesis without requiring nondegenerate crossings.

## 3. Uniform local bounds, and transfer from a subspace

Let \(C\) be the closed convex hull of the support of \(1_E\,dx\), and \(x_0\in\operatorname{int}C\). All tested direction marginals have one common local Lipschitz bound near \(\pi_u x_0\). Indeed the aligned marginals depend continuously on \(u\) in \(L^1\), since rotations are continuous in \(L^1\) and projection is an \(L^1\) contraction. At any limiting \(u\), the essential closed projected hull is \(\overline{\pi_u C}\). The projected point is in its interior, hence is surrounded robustly by the convex hull of finitely many small essential support neighborhoods of positive projected mass. Nearby tested marginals have uniformly positive mass in all these neighborhoods and therefore a positive value of uniform size somewhere in each. Log-concavity bounds them below uniformly on a fixed neighborhood of the projected point. Taking midpoints with this positive neighborhood and using their fixed integral gives a uniform upper bound on a smaller ball. Concavity of their logarithms then gives the common Lipschitz bound on a still smaller ball. Compactness of the direction sphere makes the bounds common over directions. The local \(L^1\) continuity extends these bounds (by local uniform compactness) from a dense tested sequence to the closure, including all the available arcs.

If \(V=\mathbb R^n\), Section 2 makes \(1_E\) constant on \(\operatorname{int} C\), hence almost everywhere there equal to one. If \(V\) is proper, first use a countable family of tested limit directions dense in the finitely many arcs and a countable ambient cover of \(\operatorname{int} C\) by smaller local Lipschitz balls. In the decomposition \(u^\perp=(u^\perp\cap V)\oplus V^\perp\), one common Fubini exceptional set suffices to identify marginals with the corresponding planar-or-higher \(V\)-slice marginals and to inherit the common Lipschitz bounds. For a fixed nonexceptional fiber at \(y\in V^\perp\), \(L^1(V)\) rotations of its finite-volume indicator again extend the bound from the dense directions to the arcs. At every point of \(\operatorname{int}_V C_y\), the ambient interior fiber, Section 2 gives local \(H^{1/2}(V)\). Thus \(E_y\) is either null or full in \(C_y\) modulo a null set for almost every \(y\) in the interior projection, whose complement in the projection closure is null.

The occupied good fibers have finite positive volume somewhere, so one \(C_y\) is a bounded full-dimensional convex body in \(V\). All fibers of \(C\) in the \(V\) direction are bounded: otherwise an unbounded sequence in one fiber yields, by normalized subsequence and closed convexity, a common nonzero recession ray in \(V\) for every point of \(C\), contradicting boundedness of the occupied fiber. Fix one available direction \(u\in V\). On the open convex set \(\operatorname{int}(\pi_u C)\), the finite positive marginal \(w_{C,u}\) is concave by interpolating chord intervals and hence continuous. The locally Lipschitz representatives of \(w_{E,u}\) glue there by uniqueness, so their ratio with \(w_{C,u}\) is continuous. By the full-or-empty result and Fubini it takes values zero or one almost everywhere. It must be constant by connectedness, and positive total volume makes it one. Fubini now gives \(E=C\) modulo null sets, as asserted.
