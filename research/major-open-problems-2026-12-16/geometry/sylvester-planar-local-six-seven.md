# Local planar Sylvester inequalities for six and seven sampled points

Independently checked research draft, 17 December 2026. This is a local theorem in the Hausdorff topology, not a proof of either global inequality.

Let \(D\) be the unit disk, and let \(p_n(K)\) be the probability that \(n\) independent uniformly sampled points in a planar convex body \(K\) are all in convex position.

**Theorem.** For \(n=6,7\) there is a Hausdorff neighborhood of \(D\) on which \(p_n(K)\le p_n(D)\), with equality exactly for ellipses. More quantitatively, first rescale \(K\) to area \(\pi\), translate to its centroid, and apply the determinant-one positive-definite linear map making its covariance scalar. If this normalized body's radial function is \(\sqrt{1+2h(\theta)}\), there is an absolute \(c_n>0\) such that throughout a sufficiently small neighborhood,
\[
p_n(D)-p_n(K)\ge c_n\int_0^{2\pi}h(\theta)^2\,\frac{d\theta}{2\pi}.
\]
In fact the general \(n\) local stability question admits an exact Fourier test (2) below.

## 1. Uniform radial variation and the affine null modes

For an area-\(\pi\) radial body about the origin, use the polar area coordinate \(s=r^2/2\), so Lebesgue measure is \(ds\,d\theta\) and its domain runs to \(s=1/2+h(\theta)\). The area constraint is \(\int h=0\). Write \(g(s)\) for the probability of convex position of \(n-1\) disk samples and the pinned point \((\sqrt{2s},0)\). Write \(q(t)\) for the probability of convex position of \(n-2\) disk samples and the two pinned unit points at angles \(0,t\). Values at coincident pins may be set arbitrarily. All Fourier coefficients use normalized angular measure and \(e^{-im\theta}\); \(q\) is even as a periodic function.

The one-variable radial derivative exists at \(s=1/2\). To see this without any smoothness of the indicator, replace the other \(n-1\) disk distributions by uniform distributions on \(RD\), keeping the pin fixed at \((1,0)\). Scaling identifies the result with \(g(1/(2R^2))\). Expanding the other \(n-1\) Lebesgue factors in signed radial shells at \(R=1\), the first derivative at \(R=1\) is \(2(n-1)(\widehat q_0-g(1/2))\), including the derivative of the normalizing denominators. In the first shell, the moving pin together with the fixed one converges to distinct boundary points for almost every angle. For any distinct pins, continuity of the conditional probability follows by dominated convergence over the remaining samples: once the full configuration is in general position (which holds almost surely), the convex-position indicator is locally constant. Shell terms of order at least two are \(O((R-1)^2)\). The smooth invertible parameter change gives the asserted derivative.

Now expand all \(n\) Lebesgue factors in signed shells at \(s=1/2\). The first-order \(g(1/2)\) term vanishes by area. The one-variable terms give \(\frac{n}{2\pi}g'(1/2)\int h^2\), with error \(o(\|h\|_2^2)\). The two-variable terms give \(\frac{\binom n2}{\pi^2}\iint h(\theta)h(\phi)q(\theta-\phi)\,d\theta\,d\phi\), with the same error. Indeed off any angular \(\delta\)-neighborhood of coincidence the conditional probability is uniformly continuous for pin radii near one, by compactness and the continuity argument for distinct pins. The integral of \(|h(\theta)h(\phi)|\) on this angular neighborhood is \(O(\delta)\|h\|_2^2\) by Fubini and Cauchy–Schwarz. First let \(\|h\|_\infty\to0\) and then \(\delta\downarrow0\). Terms with at least three shells are \(O_n(\|h\|_1^3)=O_n(\|h\|_\infty\|h\|_2^2)\). Thus the error bounds are uniform over all such small radial perturbations, with no smoothness assumption on the new body. Parseval gives
\[
p_n(K)-p_n(D)
=2n(n-1)\sum_{m\in\mathbb Z}|\widehat h_m|^2
  \left(\widehat q_m+\frac{g'(1/2)}{2(n-1)}\right)
  +o(\|h\|_2^2).
\tag{1}
\]
Here and later the little-o is as the radial sup norm tends to zero; either convention for angular \(L^2\) differs only by a fixed constant.

Translation of \(D\) by \((\epsilon,0)\) has \(h=\epsilon\cos\theta+O(\epsilon^2)\) in sup norm. The determinant-one stretch \(\operatorname{diag}(e^\epsilon,e^{-\epsilon})D\) has \(h=\epsilon\cos(2\theta)+O(\epsilon^2)\). Both preserve \(p_n\), so (1) gives \(\widehat q_1=\widehat q_2=-g'(1/2)/(2(n-1))\). Consequently the uniform spectral condition
\[
                           \widehat q_1>\sup_{m\ge3}\widehat q_m
\tag{2}
\]
suffices for a strict quantitative local maximum modulo affine transformations. Conversely, if one coefficient on the right is strictly greater than \(\widehat q_1\), the perturbation \(h=\epsilon\cos(m\theta)\) remains strictly convex for sufficiently small \(\epsilon\) and disproves local maximality.

For sufficiency in the Hausdorff topology, the area, centroid, and covariance of a convex body approaching \(D\) converge to those of \(D\), by for example a sandwich between nearby concentric disks and dominated convergence of moments. Apply the normalizations in the theorem, which approach the identity. With covariance matrix \(\Sigma\) after centering, the determinant-one map may be taken to be \((\det\Sigma)^{1/4}\Sigma^{-1/2}\). The normalized body still approaches \(D\) and its radial sup norm tends to one (use support-function inclusions between nearby disks). Centroid zero and scalar covariance give respectively
\[
 \int e^{i\theta}(1+2h(\theta))^{3/2}\,d\theta=0,\qquad
 \int e^{2i\theta}(1+2h(\theta))^2\,d\theta=0.
\]
Taylor expansion bounds \(\widehat h_{\pm1},\widehat h_{\pm2}=O(\|h\|_2^2)\), while \(\widehat h_0=0\). Therefore the mass in modes \(|m|\ge3\) is \((1-o(1))\|h\|_2^2\) by Parseval in normalized angular measure. In (1) the four low modes in any case have zero factor; (2) gives the claimed strict quantitative gap, and zero \(h\) means the original body is an ellipse.

## 2. Exact finite Fourier check

Use [Marckert's disk-segment polynomials, Brazilian J. Probab. Statist. 31 (2017), 320–337, equations (4)–(5) and author PDF p. 4](https://www.labri.fr/perso/marckert/Conv_Points_Disk.pdf#page=4). Write \(H_j(t)=L_j(t)/\sin(t/2)\) there and
\[
                     Q_n(t)=\sum_{j=0}^{n-2} H_j(t)H_{n-2-j}(2\pi-t).
\]
Then \(q(t)=(n-2)!(2\pi)^{-(n-2)}Q_n(t)\). Indeed the chord divides the disk into areas \((t-\sin t)/2\) and \((2\pi-t+\sin t)/2\); split the other samples between the two areas and use the exact convex-chain probabilities defining \(L_j\). The convex hull of all samples and the two pins is the union of the two one-sided hulls: every segment crossing the dividing line crosses the chord, which already belongs to both hulls, so this union is convex. Therefore the two chain conditions give exactly the full convex-position event.

For explicit hand-checkable arithmetic, set \(u=t-\pi\), \(F_6=Q_6\), \(F_7=Q_7/\pi\). Substituting \(a=(1-\cos t)/2\), \(b=\sin(t)/2\) for \(\sin(t/2)^2\) and \(\sin(t/2)\cos(t/2)\) in Marckert's \(H_0,\dots,H_5\), and using \(2\pi-t=\pi-u\), gives:
\[
\begin{split}
 F_6&=A_6(t)+u\left[(\pi^2-205/24)\sin t-\tfrac16\sin 2t-\tfrac1{216}\sin 3t\right]\\
 &\quad+u^2\left[\tfrac1{48}+\tfrac{11}6\cos t-\tfrac1{12}\cos 2t\right]
    +\tfrac{u^3}3\sin t,\\
 F_7&=A_7(t)+u\left[(\pi^2/3-587/72)\sin t+\tfrac1{12}\sin 2t-\tfrac1{216}\sin 3t\right]\\
 &\quad+u^2\left[\tfrac1{48}+\tfrac{19}{12}\cos t-\tfrac1{12}\cos 2t\right]
    +\tfrac{u^3}3\sin t,
\end{split}
\]
where the nonconstant terms of the two trigonometric polynomials \(A_n\) are
\[
\begin{array}{c|rrrr}
 &\cos t&\cos 2t&\cos 3t&\cos 4t\\\hline
 A_6&5\pi^2/6-3587/360&-\pi^2/12-329/360&-229/3240&7/5760\\
 A_7&7\pi^2/36-989/120&-\pi^2/36+1111/2160&127/6480&1/17280 .
\end{array}
\]
These identities can also be verified by substituting \(e^{it}=z\) and collecting the coefficients of \(u^j z^l\) for \(0\le j\le3,\ |l|\le4\). For \(k\ne0\), integration by parts gives \(\widehat u(k)=i/k\), \(\widehat{u^2}(k)=2/k^2\), \(\widehat{u^3}(k)=i\pi^2/k-6i/k^3\). The \(k=0\) values are \(0,\pi^2/3,0\). The small modes from those identities are
\[
\begin{array}{c|ccc}
 &m=1,2&m=3&m=4\\ \hline
 \widehat F_6(m)& 7\pi^2/18-19019/8640 & \pi^2/6-17017/21600 & 4\pi^2/45-2244671/6048000\\
 \widehat F_7(m)& 7\pi^2/36-14399/8640 & \pi^2/12-29039/43200 & 2\pi^2/45-2067851/6048000 .
\end{array}
\]
For \(m\ge5\), \(A_n\) does not contribute. The three shifted terms from \(u\sin t\) and \(u^3\sin t\) add to \(((4/3)\pi^2-205/24)/(m^2-1)\) for \(n=6\) or \(((2/3)\pi^2-587/72)/(m^2-1)\) for \(n=7\), in each case subtracting the positive quantity \((m-1)^{-3}-(m+1)^{-3}\). The \(u\sin 2t\) term is negative for \(n=6\) and equals \(1/[6(m^2-4)]\) for \(n=7\). The \(u\sin 3t\) and \(u^2\cos 2t\) terms are negative in both. Therefore, using \(9.86<\pi^2<10\), the respective tail upper bounds (at \(m\ge5\)) are
\[
\begin{split}
 \widehat F_6(m)&\le
 \frac{40/3-205/24}{24}+\frac1{600}
 +\frac{11}6\left(\frac1{16}+\frac1{36}\right)<0.37,\\
 \widehat F_7(m)&\le
 \frac1{126}+\frac1{600}
 +\frac{19}{12}\left(\frac1{16}+\frac1{36}\right)<0.153.
\end{split}
\]
For the second bound we also dropped the negative coefficient \(((2/3)\pi^2-587/72)/(m^2-1)\). From the small-mode table, the leading values exceed \(1.63\) and \(0.25\), respectively, while both \(m=3,4\) are below \(0.89\) and \(0.17\), respectively. This proves (2) exactly in the two claimed cases.

## 3. Relation to published work and remaining question

Blaschke (1917) proved the global result for four points. [Marckert–Rahmani (2021), Around Sylvester's question in the plane](https://doi.org/10.1112/mtk.12110) proved it for five by a different formula and Steiner symmetrization. Marckert (2017) gives the exact probabilities in disks and chord segments; those are indispensable input here but do not compare perturbed bodies. [Bárány (1999), Sylvester's question, Theorem 1](https://doi.org/10.1214/aop/1022874826) gives an asymptotic comparison in terms of affine perimeter for each fixed body as \(n\to\infty\), which does not imply the above fixed-\(n\) stability inequality. A targeted search for the local finite-sample question did not find (1)–(2) or the above six/seven-point comparison. The leading global question for six points, as well as (2) for arbitrary \(n\), is not settled by this manuscript.
