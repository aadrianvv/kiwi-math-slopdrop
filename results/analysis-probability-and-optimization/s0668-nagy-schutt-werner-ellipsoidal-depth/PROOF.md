# Ellipsoidal density levels do not ensure Dupin floating bodies

Research candidate, 19 Dec 2026. **Negative answer to [Nagy–Schütt–Werner, Data depth and floating body (2019), Problem 8](https://arxiv.org/pdf/1809.10925#page=38).** They ask whether every centrally symmetric positive sufficiently smooth density on \(\mathbb R^d\), with strictly convex upper density levels, has Dupin floating bodies for all cap masses \(\delta\in(0,1/2]\). In every \(d\ge2\) there is a positive, even, \(C^\infty\), Gaussian-tailed counterexample, with all nondegenerate upper density levels concentric ellipsoids of revolution about the same axis. Its Dupin floating body fails to exist for every \(\delta<1/2\) sufficiently close to \(1/2\). The same density also has non-geodesically-quasi-concave scatter halfspace depth, despite its strictly convex density levels. No claim concerns the separate \(s\)-concavity hypothesis of Problem 7.

## 1. A two-layer central section computation

Fix \(d\ge2\), let \(e\) be the second coordinate unit vector, and put \(\varepsilon=1/10\). Let \(E_1\) be the ellipsoid with semiaxes \(\varepsilon\) along \(e\) and 1 on \(e^\perp\); let \(E_2\) have semiaxes \(2/\varepsilon\) along \(e\) and 2 on \(e^\perp\). In particular \(E_1\subset\operatorname{int}E_2\). First use the unnormalized density
\[
 f_0=\mathbf1_{E_1}+\varepsilon\,2^{1-d}\mathbf1_{E_2}.
\]
For a density \(f\) and a unit vector \(u\), let \(m_f(u)=\int_{u^\perp}f\,d\mathcal H^{d-1}\), the density of the projection onto \(u\) at zero. Put \(v=(u\cdot e)^2\) and \(k=\varepsilon^{-2}=100\). The formula for the central slice of \(DB^d\), namely \(\kappa_{d-1}\det(D)/|Du|\) for a positive diagonal \(D\), gives
\[
 \frac{m_{f_0}(u)}{\kappa_{d-1}}
   =[k-(k-1)v]^{-1/2}+[1+(k-1)v]^{-1/2}.
 \tag{1}
\]
In particular the value at \(u=e\) or any unit \(u\perp e\) is \(1+\varepsilon\), and the value at \(u=(e+u_\perp)/\sqrt2\) is \(2\sqrt2\,\varepsilon/\sqrt{1+\varepsilon^2}\). Consequently the positive homogeneous function \(b_f(u)=|u|/m_f(u/|u|)\) violates subadditivity at \(e,u_\perp\) for \(f=f_0\): the exact strict inequality is \((1+\varepsilon)\sqrt{1+\varepsilon^2}>4\varepsilon\).

## 2. Positive smooth strictly nested ellipsoid levels

Write \(x=x_\parallel e+x_\perp\). For \(s>0\) prescribe the ellipsoid
\[
 E(s)=\{|x_\perp|^2/s+x_\parallel^2/B(s)\le1\},\qquad
 B(s)=\varepsilon^2 s+(4/\varepsilon^2-4\varepsilon^2)\chi(s),
\]
where \(\chi\) is smooth nondecreasing, zero on \(s\le1\) and one on \(s\ge4\). Then \(E(1)=E_1\), \(E(4)=E_2\), both semiaxis lengths grow strictly, and the \(E(s)\) fill space. Define \(s(x)\) by the unique boundary level for \(x\ne0\), and \(s(0)=0\). Its smoothness away from the origin follows from the strictly negative level derivative of the defining left side. Near zero, \(s(x)=|x_\perp|^2+\varepsilon^{-2}x_\parallel^2\), so it is smooth there too. The ratio \(B(s)/s\) is bounded above and below by positive constants, so \(s(x)\asymp |x|^2\).

Let \(\theta:\mathbb R\to[0,1]\) be smooth nonincreasing, one before \(-1\) and zero after \(1\), and let
\[
 f_j(x)=\theta(j(s(x)-1))+\varepsilon\,2^{1-d}\theta(j(s(x)-4))+j^{-1}e^{-s(x)}
 \qquad(j\ge2).
\]
Its profile is strictly decreasing because of the last term. Thus after normalizing it to integrate to one, each \(f_j\) is strictly positive and smooth, and every upper density level with nonempty interior is one of the \(E(s)\). The tails are dominated by a Gaussian. The mass integrals converge to those of \(f_0\) by dominated convergence. Moreover \(m_{f_j}\to m_{f_0}\) uniformly in unit direction before normalization, and also after normalizing both: the cutoff errors are bounded by the central slice masses of \(E(s_0+1/j)\setminus E(s_0-1/j)\) for \(s_0=1,4\), which tend uniformly to zero by the ellipsoid formula and continuity of the semiaxes. The Gaussian term has uniformly bounded slice integral before multiplication by \(1/j\).

## 3. Failure of Dupin support near the median

For a fixed normalized \(f_j\) and unit \(u\), define \(q_\delta(u)>0\) by \(\mathbb P(u\cdot X>q_\delta(u))=\delta\), and extend \(q_\delta\) positively homogeneously. Its one-dimensional marginals have positive continuous densities by the explicit Gaussian envelope and continuity of \(f_j\). As \(\delta\uparrow 1/2\), symmetry and the fundamental theorem of calculus imply
\[
 \frac{q_\delta(u)}{1/2-\delta}\longrightarrow b_{f_j}(u)
\]
for each nonzero \(u\). Choose \(j\) large so the strict subadditivity violation of \(b_{f_0}\) at \(e,u_\perp\) persists for \(b_{f_j}\), then \(\delta\) sufficiently close to \(1/2\) that it persists for \(q_\delta\). A Dupin floating body of cap mass \(\delta\) would have every direction's cutting plane as a supporting plane; its support function must therefore equal \(q_\delta\), which is impossible. The convex intersection of the retained halfspaces still exists; it is the strictly stronger Dupin support property that fails.

## 4. Scatter-depth consequence in the same smooth level class

Use the commuting affine-invariant geodesic \(A(t)=e^t P_{e^\perp}+e^{-t}P_e\), with \(P\) denoting orthogonal projectors. For \(f_0\) consider the minimum over unit vectors of \((u^TA(t)u)m_{f_0}(u)^2\). All angular dependence is through \(\cos^2\varphi=1-(u\cdot e)^2\) and \(\sin^2\varphi=(u\cdot e)^2\), with \(0\le\varphi\le\pi/2\). At \(t=0\) the unique minimizing angle is \(\varphi=\pi/4\) by strict convexity of \(s\mapsto s^{-1/2}\) applied to (1), whose two denominators have constant sum. Normalize the minimized expression by the squared line mass there. Its second \(\varphi\) derivative at that angle is
\[
 D=6\left(\frac{k-1}{k+1}\right)^2>4
\]
by differentiation of (1). The second \(t\) derivative is one, its first \(t\) derivative is zero, and its mixed \(t,\varphi\) derivative is \(-2\). The minimizing angle varies smoothly for small \(t\), by the implicit-function theorem and the strict gap outside a small angular neighborhood. The second derivative of the minimized value is \(1-4/D>0\). Thus at both sufficiently small opposite endpoints the minimum is strictly larger than at zero. Fix two such endpoints; the strict gap survives for \(f_j\) for all large \(j\) by uniform central slice convergence.

Finally, for the fixed normalized \(f_j\), its projected density \(m(u,z)\) is jointly continuous for \((u,z)\) on the sphere times a neighborhood of zero: integrate \(f_j(zu+y)\) over \(u^\perp\), using local continuous frames and the same uniform Gaussian domination. Uniformly in \(u\) at each of the three matrices just used,
\(\mathbb P(|u\cdot X|\le\sqrt{\lambda\,u^TAu})=
2\sqrt{\lambda}\,m(u,0)\sqrt{u^TAu}+o(\sqrt{\lambda})\)
as \(\lambda\downarrow0\). These masses are all smaller than \(1/2\) for small \(\lambda\). The scatter halfspace depth of \(\lambda A\) is their directional minimum, so the strict midpoint deficit follows on the rescaled geodesic. This sharpens the shape restrictions on known general counterexamples (the empirical Gaussian-mixture example in [Paindaveine–Van Bever 2018, Figure 2](https://pure.unamur.be/ws/portalfiles/portal/42274625/ScatterDepth.pdf#page=19)); no priority is claimed for general geodesic failure.

**Priority scope.** The exact Problem 8 remains present in the published 2019 formulation. Smooth symmetric non-Dupin examples already appear in [Nagy's 2023 habilitation, §3 and Figure 5](https://chres.is.cuni.cz/media/documents/2023/01/09/Nagy_ThesisShort.pdf#page=17); the displayed low-index levels are nonconvex. [Gijbels–Nagy (2016)](https://www.karlin.mff.cuni.cz/~nagy/publications/) study nonsmooth depth contours, a different property from failure of the Dupin support condition. A targeted search did not locate an answer with strictly convex density levels, nor does the distinct translate-depth construction of [Molchanov–Nagy 2026](https://arxiv.org/abs/2610.26108) address this question. The known positive Bobkov range for \(s\)-concavity does not apply to the smooth two-layer densities.
