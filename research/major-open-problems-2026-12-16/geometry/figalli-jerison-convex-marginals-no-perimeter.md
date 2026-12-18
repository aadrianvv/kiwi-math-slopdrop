# Convex marginals recognize measurable sets without a perimeter hypothesis

**Primary question and exact scope.** Figalli–Jerison, *How to recognize convexity of a set from its marginals*, J. Funct. Anal. 266 (2014), 1685–1701, [author's published version, p. 2](https://people.math.ethz.ch/~afigalli/papers-pdf/How-to-recognize-convexity-of-a-set-from-its-marginals.pdf#page=2) ([arXiv version](https://arxiv.org/pdf/1502.06511#page=2)), conjecture that their finite-perimeter hypothesis can be removed. Their Theorem 1.1 assumes convex positivity sets of the marginals and interior Lipschitz constants uniform in the directions; Corollary 1.2 specializes this to log-concave marginals. We prove this removal for both statements, and allow arbitrary positive finite measure rather than requiring boundedness in advance. The only inversion used below is classical filtered backprojection; the point is its local endpoint Sobolev consequence for an indicator.

Let \(n\ge2\), \(E\subset\mathbb R^n\) measurable, \(M=|E|\in(0,\infty)\), and let \(f=1_E\) using a Borel representative of \(E\), and \(C=\overline{\operatorname{conv}}\operatorname{supp}(f\,dx)\). For \(e\in S^{n-1}\) denote orthogonal projection by \(\pi_e:\mathbb R^n\to e^\perp\), and put
\[
 w_e(y)=X_ef(y)=\int_{\mathbb R}f(y+te)\,dt .
\]
If every \(x_0\in\operatorname{int} C\) has \(r>0,L<\infty\) such that for almost every \(e\) the function \(w_e\) has an \(L\)-Lipschitz representative on \(B_{e^\perp}(\pi_e x_0,r)\), then \(E=C\) up to a null set. This condition follows if almost every \(w_e\) has a log-concave representative. In particular, the original results require no perimeter hypothesis at all.

## 1. Local filtered backprojection gives \(H^{1/2}\)

Write \(X^*h(x)=\int_{S^{n-1}}h_e(\pi_e x)\,d\sigma(e)\), with \(\sigma\) uniform probability, and take the Fourier convention \(\widehat g(\xi)=\int e^{-ix\cdot\xi} g(x)\,dx\) in the relevant Euclidean space. Let \(\Lambda_e\) on \(e^\perp\) have symbol \(|\xi|\). For \(\xi\in e^\perp\), Fubini gives \(\widehat{w_e}(\xi)=\widehat f(\xi)\). Also,
\[
 \int_{S^{n-1}}\int_{e^\perp} F(e,\xi)\,d\xi\,d\sigma(e)
 =b_n\int_{\mathbb R^n} |\xi|^{-1}
       \int_{S^{n-1}\cap\xi^\perp}F(e,\xi)\,d\sigma_{\xi}(e)\,d\xi,
 \qquad b_n=\frac{|S^{n-2}|}{|S^{n-1}|}>0.                       \tag{1}
\]
Here \(\sigma_\xi\) is uniform probability on the subsphere, including the two-point sphere when \(n=2\). To see (1), use polar coordinates in \(e^\perp\), exchange the two orthogonal unit vectors by Haar invariance, and compare the polar powers \(r^{n-2}\) and \(r^{n-1}\).

For Schwartz tests \(\phi\), the pairing of \(X^*h\) with \(\phi\) is the integral of the pairings of \(h_e\) with \(X_e\phi\). Plancherel on \(e^\perp\), the slice identity for \(\phi\), and (1) show that, in the distributional sense where these integrals converge,
\[
 \widehat{X^*h}(\xi)=2\pi b_n|\xi|^{-1}
                   \int_{S^{n-1}\cap\xi^\perp}\widehat h_e(\xi)\,d\sigma_{\xi}(e).
                                                                    \tag{2}
\]
In particular, \(X^*\Lambda X f=2\pi b_n f\), since the factor \(|\xi|\) is canceled. The pairings for this identity are absolutely convergent by the boundedness of \(\widehat f\) and rapid decay of \(\widehat\phi\). By Cauchy–Schwarz on the subsphere and (1), (2) also gives
\[
 \int_{\mathbb R^n}|\xi|\,|\widehat{X^*h}(\xi)|^2\,d\xi
 \le (2\pi b_n)^2 b_n^{-1} \int_{S^{n-1}}\int_{e^\perp}|\widehat h_e(\xi)|^2\,d\xi\,d\sigma(e).
                                                                    \tag{3}
\]

Fix any \(x_0\) at which the local common Lipschitz hypothesis holds; this step does not require that \(x_0\) belong to the essential convex hull. Choose radial smooth cutoffs \(\psi_e\) centered at \(\pi_e x_0\), equal to \(1\) up to radius \(r/2\), supported in radius \(3r/4\), and taking values in \([0,1]\). Set \(g_e=\psi_e w_e\), \(F_e=(1-\psi_e)w_e\). By \(\|w_e\|_1=M\) and the common Lipschitz bound, the essential supremum on the cutoff ball is bounded uniformly: choose a point with value bounded by a ball average and use the Lipschitz estimate throughout the ball. Hence \(g_e\) has a common \(H^1(e^\perp)\) bound, by the weak product rule. In particular \(h_e=\Lambda_e g_e\) are uniformly in \(L^2\), and \(|\widehat h_e(\xi)|\le M|\xi|\) since \(\|g_e\|_1\le M\). Formula (2) thus bounds the backprojection at low frequencies, so (3) gives the inhomogeneous conclusion \(X^*\Lambda g\in H^{1/2}(\mathbb R^n)\). Joint measurability follows by starting with the measurable line integrals and cutoffs; none of the chosen Lipschitz representatives is needed to define the Fourier data.

For \(y\in B_{e^\perp}(\pi_e x_0,r/4)\), separation from the support of \(F_e\) gives
\[
 \Lambda_e F_e(y)=-a_{n-1}\int_{e^\perp}\frac{F_e(z)}{|y-z|^{n}}\,dz,\qquad a_{n-1}>0.       \tag{4}
\]
For example, use the heat-semigroup formula for \(\sqrt{-\Delta}\): off support the identity term vanishes, and integrating the heat kernel against a constant times \(t^{-3/2}\,dt\) gives \(|y-z|^{-n}\). Separation and \(\|F_e\|_1\le M\) justify this formula against local tests and give common bounds on derivatives of every order there. Therefore \(X^*\Lambda F\) is smooth on \(B(x_0,r/4)\); in the pairing with \(\phi\) supported in that ball, each \(X_e\phi\) is supported inside the region of (4). Apply the exact backprojection identity to \(g+F\). We obtain \(f\in H^{1/2}_{\rm loc}\) around \(x_0\), with no variation assumption on \(f\).

## 2. An indicator cannot make a nontrivial \(H^{1/2}\) transition

In a ball of local \(H^{1/2}\) regularity suppose some distributional derivative of \(f\) is nonzero. Choose a smooth test \(\varphi\) compactly supported in that ball with \(v=\int f\nabla\varphi\ne0\), and a slightly larger compact ball still in the region of regularity containing all sufficiently small translates of the support. Uniform Taylor expansion of the shifted test shows that on a positive-measure cone of unit vectors \(u\), and for all sufficiently small \(t>0\),
\[
 \left|\int(f(x+tu)-f(x))\,\varphi(x)\,dx\right|\ge c t .
\]
Because \(f\) is an indicator, the integral of \(|f(x+tu)-f(x)|^2\) over pairs of points in that larger ball is at least \(c t/\|\varphi\|_\infty\). Integrating in translation space with the \(H^{1/2}\) Gagliardo kernel \(|tu|^{-n-1}\) would give a divergent \(\int_0 dt/t\). Thus all first derivatives are zero distributionally. Applying this to the connected open convex set \(\operatorname{int} C\) makes \(f\) constant almost everywhere there. Full dimensionality of \(C\) follows from \(M>0\); its boundary is Lebesgue null, and \(f=0\) almost everywhere off \(C\). Hence the constant is \(1\). Finally, \(C\) is bounded: any interior ball coned to points arbitrarily far away would give unbounded volume.

## 3. Uniformity from log-concavity

The following argument works even if one only assumes log-concavity in a subset of directions, with uniformity over that subset. For every \(e\), the support of \(w_e(y)\,dy\) is the closure of the projection of \(\operatorname{supp}(f\,dx)\): this follows by testing open sets under the pushforward. So its closed convex hull is \(\overline{\pi_e C}\), even for untested directions. If \(e_j\to e\) and \(R_j\to I\) are rotations carrying \(e\) to \(e_j\), then
\[
 \left\|w_{e_j}\circ R_j-w_e\right\|_{L^1(e^\perp)}
 \le\|f\circ R_j-f\|_{L^1(\mathbb R^n)}\longrightarrow0.            \tag{5}
\]

Fix \(x_0\in\operatorname{int} C\) and \(B(x_0,4r)\subset\operatorname{int} C\). There is a common positive lower bound for the log-concave representatives on \(B_{e^\perp}(\pi_e x_0,2r)\) over all tested \(e\). Otherwise choose \(e_j\to e\) and alleged small-value points, and after alignment take the limit point \(y\in\overline B(\pi_e x_0,2r)\). This point is strictly inside the closed convex hull of the support of \(w_e(y)\,dy\). Choose finitely many support points whose convex hull contains a neighborhood of \(y\): approximate the vertices of a small full-dimensional simplex around \(y\) by convex combinations of support points and take their union. Small fixed balls about the chosen support points have positive \(w_e\)-mass, and any perturbation of the points inside these balls still gives a convex hull containing a fixed smaller neighborhood of \(y\). By (5), each ball has uniformly positive mass in the aligned tested marginals. In each ball pick a point where the tested representative is at least a common \(m_0>0\), using its average on the ball. Log-concavity then gives a bound \(m_0\) throughout the hull of these points. This contradicts the small values. The argument never assumes that the limiting direction is itself tested.

Writing \(m>0\) for the resulting lower bound, any value \(U=w_e(z)>0\) satisfies \(w_e((z+y)/2)\ge\sqrt{Um}\) for \(y\) in the common ball of radius \(2r\). Integration on its translate and half dilation gives a uniform upper bound on \(U\) from the common mass \(M\). In particular \(\log w_e\) is uniformly bounded above and below on the ball of radius \(2r\), and concavity bounds its secant slopes on the ball of radius \(r\). Thus \(w_e\) is uniformly Lipschitz on the latter ball. This completes the log-concave assertion.

To compare the more general local hypothesis with the original Theorem 1.1, if \(w_e\) has a convex positivity set then the closure of its full-dimensional positivity region is its measure support, hence equals \(\overline{\pi_e C}\). The projection of an interior ball of \(C\) lies uniformly inside that region for every such \(e\). The assumed common interior Lipschitz bounds of the original theorem therefore give the local ball hypothesis above. Figalli–Jerison already use compactness for the interior lower bound in their log-concave corollary; the novelty here is the perimeter-free local Sobolev mechanism.
