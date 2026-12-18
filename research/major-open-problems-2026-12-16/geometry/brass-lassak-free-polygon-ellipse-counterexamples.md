# Ellipses are not the worst free polygon approximands in symmetric difference

Write \(D\) for the unit disk and
\[
\mathcal E_n(K)=\min\{|K\triangle P|:\ P\text{ is a convex polygon with at most }n\text{ vertices}\}.
\]
**Theorem.** For each fixed \(n\ge3\) there is an integer \(k\ge2\) for which
\[
K_{\epsilon,k}=\{r(\cos\varphi,\sin\varphi):0\le r\le
\sqrt{1+\epsilon\cos(k\varphi)}\}
\]
is real analytic and strictly positively curved for small \(|\epsilon|\), has area \(\pi\), and satisfies
\[
\mathcal E_n(K_{\epsilon,k})>\mathcal E_n(D)
\quad\text{for every sufficiently small }\epsilon\ne0.
\]
For \(n=3\) the explicit frequency \(k=10\) works, so the counterexamples to the triangle conjecture can be centrally symmetric. Scaling to area one gives the same strict relative comparison.

This disproves the proposed bound of Brass–Lassak, *Problems on approximation by triangles*, [§II, p. 2 of the author report](https://refubium.fu-berlin.de/bitstream/handle/fub188/17758/tr_b00-20.pdf%3Bjsessionid%3D1D0B4FFA4C1E4BA860EEED734B89A695?sequence=1#page=2), Geombinatorics 10 (2001), 103–115: the proposed relative error is the circle value \((6/\pi)\arctan(\sqrt3/2)-1\approx0.36311\), with ellipses as the proposed extremals. It also answers negatively for **each** \(n\ge3\) the ellipse clause of [Brass–Moser–Pach, *Research Problems in Discrete Geometry* (2005), §11.5, Problem 1](https://nzdr.ru/data/media/biblio/kolxoz/M/MD/Brass%20P.%2C%20Moser%20W.%2C%20Pach%20J.%20Research%20problems%20in%20discrete%20geometry%20%28Springer%2C%202005%29%28ISBN%200387238158%29%28O%29%28513s%29_MD_.pdf#page=479), with the optimal constant in that question still not determined. This is not the distinct Brass–Lassak Hausdorff approximation conjecture. Targeted later-literature, AI-archive and Kiwi searches found no earlier same counterexample. The proof below is independent of the new chord-billiard representation, although motivated by it; the classical necessary edge length balance is credited in Brass–Lassak §II and [Eggleston (1957)](https://doi.org/10.1112/plms/s3-7.1.351).

## 1. All disk minimizers and reduction to transverse perturbations

The minimum exists: comparison with a fixed inscribed triangle bounds the objective strictly below \(|K|\), so along a minimizing sequence \(P\cap K\) has positive area bounded below, and \(P\) has area bounded above. If \(v\in P\) is far from a fixed ball containing \(K\), two points of \(P\cap K\) have a perpendicular-to-\(v\) separation bounded below by the product-of-widths estimate. The triangle they form with \(v\) then has area tending to infinity, a contradiction. Take a convergent subsequence of bounded vertex lists; continuity gives existence. These compactness bounds apply uniformly for all \(K_{\epsilon,k}\) sufficiently near \(D\) using a common inner triangle and a common containing ball.

Translate or rotate one edge of an optimal polygon independently, keeping the other support lines fixed. For its arclength \(0\le s\le L\), arbitrary affine normal speeds \(u(s)\) have first variation \(\int_0^L u(s)(1-2{\bf1}_K(s))\,ds\). This follows by evaluating the thin edge strip; the end slivers are quadratic and the edge has at most two boundary intersections for a smooth positively curved \(K\). Stationarity for \(u=1,s\) makes the full \(K\)-chord the central half of the edge. A minimizer with fewer than \(n\) vertices can be improved by slightly pushing an edge midpoint outward and taking the convex hull: the new thin triangle has tent normal speed, with strictly negative variation because its integral on the central half exceeds its integral on the outer halves. Thus all minimizers have \(n\) vertices. In the disk case, the coincident edge and chord midpoints make its adjacent vertices equidistant from zero. All vertex radii are therefore equal, and the fixed ratio of full chord to edge forces all edge lengths equal. The polygon lies on a concentric circle and is regular: the successive positive circular gaps of its vertices have the same minor gap, and one major gap together with \(n-1\) minor gaps would sum to more than a full turn. Put
\[
\theta=\frac{\pi}{n},\qquad s=\tan\theta,\qquad \tau=\frac12,\qquad
w=\tau s,\qquad h=(1+w^2)^{-1/2},\qquad \omega=\arctan w .
\]
The regular \(n\)-gon has support \(h\), since \(\sqrt{1-h^2}=\tfrac12 h\tan\theta\). Its area is \(n h^2s\), and each exterior disk cap has area \(\omega-h^2w\). Consequently \(\mathcal E_n(D)=2n\omega-\pi\) (the caps are disjoint).

By the uniform compactness above, every sequence of minimizers for \(\epsilon\to0\) approaches the compact family of regular disk minimizers up to labeling; otherwise a limit outside the family would be a disk minimizer. Write nearby oriented line normals and support numbers as
\[
\theta_i=\phi+\frac{2\pi i}{n}+v_i,\qquad h_i=h+u_i,\qquad \sum_i v_i=0
\quad(i\bmod n).
\]
Here \(\phi\) is arbitrary orientation and \(z=(u,v)\) is transverse. For \(z,\epsilon\) small, the \(K_{\epsilon,k}\) chords still run transversely through the relative interiors of the edges, and the right-hand exterior caps are pairwise disjoint up to boundaries. For example, every such cap arc has its endpoints strictly inside all the other edge halfplanes, so arcs of distinct caps are disjoint; any intersection of two exterior cap regions would have a ray to a common boundary arc inside both open exterior halfplanes. Thus the exact objective near this family is polygon area minus \(\pi\) plus twice the sum of cap areas, smooth in all these parameters. The normal oscillation has fixed \(k\), and all estimates are uniform in the compact orientation coordinate \(\phi\).

## 2. Exact Hessian

For a cap at angle \(\theta_i\) with support \(h_i\), twice the cap area is, in the absolute angular coordinate \(\varphi\),
\[
\int_{|\varphi-\theta_i|<\pi/2}
\big[1+\epsilon\cos(k\varphi)-h_i^2\sec^2(\varphi-\theta_i)\big]_+\,d\varphi . \tag{1}
\]
The two roots near the regular polygon are transverse, at \(\varphi=\phi+2\pi i/n\pm\omega\) when \((\epsilon,z)=0\). The derivative of the expression inside the positive part has absolute value \(2w\) in \(\varphi\) at each root. This both justifies smoothness by the moving-root formula and gives the boundary-square contribution to the second variation. In the following Hessian formulas the radial perturbation has infinitesimal velocity one and \(u_i,v_i\) denote polygon velocities.

Take \(k\equiv1\bmod n\). At edge \(i\) write \(\chi_i=k(\phi+2\pi i/n)\). The two linearized boundary residuals at the crossings are
\[
\cos(\chi_i\pm k\omega)-2u_i/h\pm2w v_i . \tag{2}
\]
There is no first variation at any orientation: polygon variations are stationary at the disk minimizer and the radial part integrates \(\cos(k\varphi)\) over the union of \(n\) rotated equal caps, whose first harmonic sum at this frequency is zero. The disk area is exactly fixed along the chosen radial perturbation since its radial square has average one. There is no second-order radial term in the integrand of (1).

Apart from the boundary squares \((2w)^{-1}\sum_{i,\pm}(\text{residual})^2\), the bulk Hessian of the caps is
\[
-4w\sum_i(u_i^2+v_i^2)=-2s\sum_i(u_i^2+v_i^2). \tag{3}
\]
Indeed the integral of the \(h_i\)-second derivative of \(h_i^2\sec^2\) over \([-\omega,\omega]\) is \(4w\), the mixed derivative is odd, and integration of the second \(\theta_i\)-derivative gives \(4h^2\sec^2(\omega)\tan\omega=4w\). Moving endpoints of (1) produce exactly the boundary squares in (2), by differentiating the integral between its simple zero endpoints.

For the polygon area, write \(\delta_i=\theta_{i+1}-\theta_i\) using increasing lifts. The formula is
\[
|P|=\sum_i\frac{2h_ih_{i+1}-(h_i^2+h_{i+1}^2)\cos\delta_i}{2\sin\delta_i}.
\]
It follows, for example, by summing half the support times each edge length, with edge lengths computed at the intersections of consecutive lines. At the regular polygon, the second variation of the \(i\)-summand is
\[
\frac{2u_i u_{i+1}-(u_i^2+u_{i+1}^2)\cos(2\theta)}{\sin(2\theta)}
+h(1+s^2)(u_i+u_{i+1})(v_{i+1}-v_i)
+\frac{h^2s(1+s^2)}2(v_{i+1}-v_i)^2. \tag{4}
\]

Let \(Q\) be the quadratic form which is (3) plus the sum of (4). In a nonconstant Fourier mode of frequency angle \(\gamma=2\pi j/n\), put \(x=\sin(\gamma/2)\). For modes with separate sine and cosine, \(Q\) acts with the same real \(2\times2\) block on the two orthogonal planes
\[
(u_i,v_i)=(U\cos\chi_i,V\sin\chi_i),\qquad
(u_i,v_i)=(U\sin\chi_i,-V\cos\chi_i)
\]
with \(\chi_i=\chi_0+i\gamma\), when each block is divided by the common factor \(n/2\). Its entries are
\[
Q_{11}=-\frac{2(1+s^2)x^2}{s},\qquad
Q_{22}=2s\big(h^2(1+s^2)x^2-1\big),\qquad
Q_{12}=h(1+s^2)\sin\gamma. \tag{5}
\]
Indeed the mixed sum in (4) is \(h(1+s^2)\sum_i u_i(v_{i+1}-v_{i-1})\), giving the indicated sign. In the self-opposite real mode \(\gamma=\pi\) the same diagonal entries hold, with factor \(n\) for the array \((-1)^i\) and zero off diagonal. Constant offsets have \(Q_{11}=0\); the constant \(v\)-mode is the removed rotation.

For a general amplitude \(\epsilon\), set
\[
z^*_i=(U_*\cos\chi_i,V_*\sin\chi_i),\qquad
U_*=\frac h2\cos(k\omega),\qquad V_*=\frac{\sin(k\omega)}{2w}.
\]
This is exactly the line motion matching both boundary values in (2). Hence the full second-degree expression inside the Taylor factor \(1/2\) is
\[
z^TQz+(z-\epsilon z^*)^TD_0(z-\epsilon z^*),
\qquad
D_0=\operatorname{diag}\left(\frac{2}{\tau^2 s h^2},\,2s\right)
\tag{6}
\]
(the same diagonal block acts independently on each edge; compatible mode factors are as above). This follows by summing the two squares in (2), with coefficient \(1/(2w)\) per root. All signs in (2) matter for the explicit example.

## 3. Minimization and a positive mode for every \(n\)

The total transverse Hessian \(H=Q+D_0\) is positive definite. In each nonconstant block,
\[
H_{11}=\frac2s\big(\tau^{-2}+s^2-(1+s^2)x^2\big)>0,\qquad
\det H=4h^2(1+s^2)x^2(\tau^{-2}-1)>0 .
\]
The constant offset has positive coefficient \(D_{0,11}\); the removed constant angle is the only degeneracy. The same determinant calculation also applies to the diagonal \(\gamma=\pi\) block. In the target mode \(j=1\) we have a genuine sine–cosine pair for every \(n\ge3\), and
\[
\det Q=4(1+s^2)x^2\big(1-h^2(1+s^2)\big)<0 .
\]
The effective matrix for (6) after minimizing in this block is
\[
M=D_0-D_0H^{-1}D_0 .
\]
It has one positive and one negative eigenvalue: conjugate by \(D_0^{-1/2}\) to \(I-(I+D_0^{-1/2}QD_0^{-1/2})^{-1}\), whose inertia is that of \(Q\) because \(H>0\). Thus some open interval of finite slopes \(V/U\) gives a strictly positive value.

The number \(\omega/\pi\) is irrational for every \(n\ge3\). Indeed if \(\zeta=e^{2\pi i/n}\) then
\[
e^{2i\omega}=\frac{3\zeta+1}{\zeta+3}.
\]
If this were a root of unity in \(\mathbb Q(\zeta)\), the algebraic integer \(\zeta+3\) would divide \(8\), since \(3(\zeta+3)-(3\zeta+1)=8\). Its absolute norm \(|\Phi_n(-3)|>1\) has an odd prime divisor: it is odd if \(n\) is not a power of two, because \(\Phi_n(-3)\equiv \Phi_n(1)\pmod2\) and \(\Phi_n(1)\) equals \(p\) for a prime power \(p^j\), 1 otherwise. The identity for \(\Phi_n(1)\) follows inductively by evaluating \((X^n-1)/(X-1)\) at 1. For \(n=2^j\ge4\), \(\Phi_n(-3)=3^{2^{j-1}}+1\equiv2\bmod8\) and is greater than 2. Both cases contradict dividing 8. Therefore the slopes
\[
\frac{V_*}{U_*}=\frac{\tan(k\omega)}{h w},
\qquad k\equiv1\bmod n,
\]
are dense, and one can choose a fixed \(k\ge2\) in the positive cone of \(M\).

We stress why this proves a statement about **all** minimizing polygons, not one stationary branch or one orientation. By §1 all minimizers are in the transverse parametrization, and their support-line gradients in the five or more transverse variables vanish. Since the transverse Hessian at zero is uniformly positive definite in orientation, it remains bounded below throughout a common small neighborhood. The gradient at \(z=0\) is \(O(|\epsilon|)\) by smoothness, so the gradient-zero condition and the mean value integral give \(|z|=O(|\epsilon|)\) uniformly. Taylor's remainder is then \(O(|\epsilon|^3)\) uniformly. Completing the square in (6) bounds every minimizer below by
\[
\mathcal E_n(D)+\frac n4 (U_*,V_*)M(U_*,V_*)^T\epsilon^2+O(|\epsilon|^3).
\]
The coefficient is independent of orientation because the sine and cosine norms on the target mode are \(n/2\) for every phase, and the blocks (5)–(6) are unchanged. Choosing the transverse shift that minimizes (6) for any orientation gives the matching upper expansion, though only the lower bound is needed. Positivity of the coefficient proves the claimed strict increase.

## 4. The explicit triangle mode

For \(n=3\), \(h=2/\sqrt7\), \(w=\sqrt3/2\), and the exact effective block in the above sign convention is
\[
M=\begin{pmatrix}
-56\sqrt3/9 & 49\sqrt3/(9\sqrt7)\\
49\sqrt3/(9\sqrt7)& 4\sqrt3/9
\end{pmatrix}.
\]
Substituting \(U_*=\cos(k\omega)/\sqrt7\), \(V_*=\sin(k\omega)/\sqrt3\) gives
\[
(U_*,V_*)M(U_*,V_*)^T
=\frac{\sqrt3}{9}\cos^2(k\omega)(-8+14R+4R^2),
\qquad R=\frac{\tan(k\omega)}{\sqrt3}.
\]
The polynomial is positive for \(R>1/2\). For \(k=10\), \((2+i\sqrt3)^{10}=11041+7316i\sqrt3\), so \(R=7316/11041>1/2\), proving positivity by exact integer arithmetic. In this case the disk baseline is \(6\arctan(\sqrt3/2)-\pi\). The coefficient of \(\epsilon^2\) in the unnormalized area error is about \(0.18892\), only as a check; the proof of its sign is exact. \(\square\)
