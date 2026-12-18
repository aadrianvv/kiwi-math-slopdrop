# An alternate proof of Gehring–Hayman comparison after one puncture

**Priority note (unranked).** This universal once-punctured result also follows from prior theorems. The punctured disk is a uniform domain with an absolute constant, hence its quasihyperbolic metric is quantitatively Gromov hyperbolic by [Bonk–Heinonen–Koskela (2001)](https://www.numdam.org/item/AST_2001__270__R1_0/). [Buckley–Herron (2020), Theorem B](https://arxiv.org/pdf/1704.07193#page=2) transfers that property first to its Poincaré metric and then, via conformal invariance and back through Theorem B, to the quasihyperbolic metric of any once-punctured simply connected proper domain. The quasihyperbolic Gehring–Hayman comparison follows by [Balogh–Buckley (2003), Theorem 0.1](https://mural.maynoothuniversity.ie/id/eprint/1599/1/Buckleygeomchar.pdf). Buckley–Herron’s Theorem A makes the globally shortest Poincaré geodesic a universal quasihyperbolic quasigeodesic. The standard Morse transfer gives the same Euclidean length bound for it: on each bounded quasihyperbolic ball the boundary-distance scale is comparable, so grouping the quasigeodesic by length-one pieces of the true quasihyperbolic geodesic transfers the length estimate. This note gives a direct alternate argument, not a new ranked resolution.

Proof draft, 18 December 2026; independently checked by a second internal reader. In [D. A. Herron's Pondicherry problem 2, printed p. 273](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=1), part (b) asks which nonsimply connected plane domains satisfy the ordinary Gehring–Hayman comparison with **any** rectifiable path, not just one in the geodesic's fixed-endpoint homotopy class.

**Theorem.** There is an absolute constant \(C<\infty\) with the following property. Let \(G\subsetneq\mathbb C\) be any simply connected domain, \(p\in G\), and \(\Omega=G\setminus\{p\}\). If \(\gamma\) is any globally minimizing hyperbolic geodesic in \(\Omega\), and \(\sigma\subset\Omega\) is any rectifiable path with the same endpoints, then
\[
\ell_{\rm Euc}(\gamma)\le C\,\ell_{\rm Euc}(\sigma).
\]
There is no boundary regularity, boundedness, choice of homotopy class, or restriction on the point removed. It is a broad positive case of part (b), not an unrestricted classification, an optimal constant, or a claim about fixed-homotopy geodesics that wind arbitrarily many times. A puncture makes the boundary non-uniformly-perfect. In particular the covering-space comparison in [Pommerenke–Rohde (1998), §2](https://doi.org/10.1007/978-1-4612-0605-7_17) does not directly give this result: that result has a uniform-perfectness condition and uses paths lifting to the same pair of endpoints. See also [Hoehn–Oversteegen–Tymchatyn, Thm. 6](https://par.nsf.gov/servlets/purl/10149486#page=6) for the explicitly same-lift diameter formulation. [Beardon–Minda, §12](https://www.math.stonybrook.edu/~bishop/classes/math401.F09/Beardon-Minda.pdf#page=47) gives the prior punctured-disk density and covering model used below, not the arbitrary conformal-image conclusion. Targeted searches for “punctured disk,” “punctured simply connected,” and “punctures” with the Gehring–Hayman length comparison did not locate this universal case.

## 1. A Euclidean bound in the punctured-disk model

Write \(\mathbb D^*=\mathbb D\setminus\{0\}\). The exponential covering \(w\mapsto e^{-w}\) of \(\mathbb D^*\) comes from the right half-plane \(\Re w>0\). For endpoints \(z_1,z_2\), write their chosen lifts as \(w_j=u_j+i v_j\), \(u_j=-\log|z_j|>0\). The right-half-plane distance has
\[
 \cosh d_{\!h}(w_1,w_2)
 =1+\frac{(u_1-u_2)^2+(v_1-v_2)^2}{2u_1u_2}.
\]
Consequently a shortest geodesic in \(\mathbb D^*\) lifts to a half-plane geodesic with \(|v_1-v_2|\le\pi\), for either lift choice in a tie.

When \(v_1=v_2\), the lift is horizontal and its projection radial. Otherwise the lift is a segment of a right semicircle centered on the imaginary axis, with \(v\) monotone and \(u(v)\) concave. Its only possible interior extremum is the maximum \(M\). If that maximum occurs at \(v_*\) in the interval, then \(M^2-u_j^2=(v_j-v_*)^2\), so \(M-u_j\le |v_j-v_*|\). Put \(\rho_j=|z_j|\), \(\rho_{\max}=\max\rho_j\), \(\rho_{\min}=\min\rho_j\), and \(s=|v_1-v_2|\). In every case the projected curve has
\[
 \rho_{\min}e^{-s}\le |z|\le \rho_{\max},
 \qquad
 \ell_{\rm Euc}(\gamma_*)\le |\rho_1-\rho_2|+2\rho_{\max}s .
 \tag{1}
\]
For the length, use \(|dz|\le|d\rho|+\rho|dv|\). If the radius is monotone its total variation is \(|\rho_1-\rho_2|\). If it has one minimum, each endpoint's radial drop is at most \(\rho_j|v_j-v_*|\), and the sum is at most \(\rho_{\max}s\). Also
\[
 \rho_{\max}s\le 2\pi |z_1-z_2|.
\]
Indeed if \(\rho_{\min}\le \rho_{\max}/2\), use the radial difference and \(s\le\pi\); otherwise use \(|z_1-z_2|^2=(\rho_1-\rho_2)^2+4\rho_1\rho_2\sin^2(s/2)\) and \(\sin(s/2)\ge s/\pi\). In particular \(\ell_{\rm Euc}(\gamma_*)\le(1+4\pi)|z_1-z_2|\).

## 2. Away from the puncture, a filled hyperbolic quasi-geodesic

For any fixed \(a>0\), if \(|z_j|\ge a\), (1) keeps the whole punctured-disk geodesic in \(\{|z|\ge b\}\) with \(b=ae^{-\pi}\). The curvature-\(-1\) densities are
\[
 \lambda_*(z)=\frac1{|z|\log(1/|z|)},\qquad
 \lambda_0(z)=\frac{2}{1-|z|^2}.
\]
On \(|z|\ge b\), \(\lambda_*/\lambda_0\) is bounded in terms of \(b\) (indeed the ratio tends to one at \(|z|=1\)), and \(\lambda_0\le\lambda_*\) everywhere on the punctured disk.

For any two points \(x,y\) with \(|x|,|y|\ge b\), start with their filled-disk geodesic. The disk \(\{|z|\le b\}\) is a hyperbolic ball about zero and is geodesically convex. If the filled geodesic crosses its interior, replace that one segment by the shorter circle arc on \(|z|=b\). Its Euclidean length is at most \(\pi/2\) times the Euclidean length of the removed segment by the circle arc/chord bound. On the replacement \(\lambda_0=2/(1-b^2)\), and on the removed segment \(\lambda_0\ge2\), so this is a multiplicative, not an additive, hyperbolic-length bound even for arbitrarily short segments. The resulting path stays in \(|z|\ge b\). Density comparison gives
\[
 d_*(x,y)\le C_b\, d_0(x,y).
\]
For every subarc of the original globally shortest \(\gamma_*\), its \(\lambda_0\)-length is no greater than its \(\lambda_*\)-length, which equals \(d_*\) between its endpoints. Hence \(\gamma_*\) is a multiplicative \(C_b\)-quasi-geodesic in the filled disk.

We record the needed filled-domain comparison with Euclidean lengths. If a path \(\eta\) in a simply connected proper domain \(G\) has hyperbolic length on every subarc at most \(A\) times hyperbolic distance between its endpoints, then
\[
 \ell_{\rm Euc}(\eta)\le C_A\ell_{\rm Euc}(\eta_0)
 \tag{2}
\]
where \(\eta_0\) is its true \(G\)-hyperbolic geodesic. Parametrization by hyperbolic arclength makes \(\eta\) a metric \(A\)-quasi-geodesic. By the [Morse lemma, Bridson–Haefliger III.H.1.7](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=424), every point of \(\eta\) is within fixed hyperbolic distance \(R_A\) of \(\eta_0\). In any fixed-radius hyperbolic ball the density is within a fixed multiplicative factor of its value at the center, by a conformal disk chart and Koebe distortion. If the endpoint hyperbolic distance is at most one, both curves are in the radius-\(A\) ball about the first point and (2) follows from hyperbolic lengths. Otherwise partition \(\eta_0\) into pieces of hyperbolic length between one and two and choose one midpoint \(q\) per piece. The balls of radius \(R_A+2\) around these points cover \(\eta\). The total hyperbolic length of \(\eta\) in a given ball is at most \(2A(R_A+2)\), since the subarc between its first and last visits has endpoints within that distance bound and is itself length-controlled by the quasi-geodesic property. Consequently its Euclidean length charged to that ball is at most \(C_A/\lambda_G(q)\). The corresponding piece of \(\eta_0\) has Euclidean length at least \(c/\lambda_G(q)\). Nonnegative summation over the balls proves (2), with no connectedness of individual visits needed.

From (2) and the classical [Gehring–Hayman theorem, statement in Pommerenke–Rohde Thm. 1.1](https://page-one.springer.com/pdf/preview/10.1007/978-1-4612-0605-7_17#page=1), the \(G\)-Euclidean length of such \(\eta\) is at most \(C'_A\) times the length of **any** competitor with the same endpoints in \(G\).

## 3. Conformal transplantation and mixed endpoints

Let \(f:\mathbb D\to G\) be conformal, \(f(0)=p\). Then \(f:\mathbb D^*\to\Omega\) preserves the hyperbolic metric, so \(\gamma=f(\gamma_*)\) for some globally minimizing \(\gamma_*\) as above. Fix \(a=1/8\) and \(a'=1/4\).

If both endpoints are in \(\{|z|\le a'\}\), (1) puts all of \(\gamma_*\) there, and Koebe distortion makes \(f\) uniformly bi-Lipschitz on that fixed disk up to the factor \(|f'(0)|\). The upper follows by integrating \(f'\) on a line segment; the lower follows by applying the growth theorem to the Koebe transform centered at one endpoint and using the derivative lower bound there. Thus \(\ell(\gamma)\le C|f(z_1)-f(z_2)|\), which already compares to a competitor even if it leaves the central disk.

If both endpoints have radius at least \(a\), §2 gives (2) applied to the image of \(\gamma_*\) in the filled domain \(G\), then the usual Gehring–Hayman theorem compares it to \(\sigma\).

The only other case, after reversing orientations if needed, is \(|z_1|<a<a'<|z_2|\). Split \(\gamma_*\) at its first crossing \(u\) of \(|z|=a\). The part before \(u\) lies entirely in that disk and, by (1) applied to the shortest subarc, has image length at most \(C|f'(0)|\). Apply §2 to the rest from \(u\) to \(z_2\), comparing it in the filled domain to the concatenation of \(f([u,z_1])\) and \(\sigma\); the added first segment has length at most \(C|f'(0)|\). Finally \(f^{-1}(\sigma)\) crosses \(|z|=a'\), so the same two-point Koebe lower bound gives \(\ell(\sigma)\ge c|f'(0)|(a'-a)\). This absorbs both added central-scale terms and proves the theorem uniformly.
