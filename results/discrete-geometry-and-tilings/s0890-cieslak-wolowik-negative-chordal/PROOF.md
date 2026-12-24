# Two chordal points in strictly convex bodies for every power below −1

For a strictly monotone function \(g:(0,\infty)\to\mathbb R\), an interior point \(P\) of a convex body is \(g\)-chordal if \(g(|P-X|)+g(|P-Y|)\) is independent of the chord \([X,Y]\) through \(P\).

**Theorem.** Suppose \(g\) is smooth, strictly monotone, and at some \(R>0\) satisfies \(g'(R)\ne0\) and
\[
 R\,g''(R)/g'(R)<-2. \tag{1}
\]
For every \(d\ge2\) and every sufficiently small \(a>0\), there are infinitely many convex bodies of revolution about the first axis (in the plane, use reflection in both coordinate axes) with \(C^2\) boundary and everywhere strictly positive principal curvatures, with axial boundary points \(\pm Re_1\), and with the **two** \(g\)-chordal points \(\pm aRe_1\). Their boundaries can be taken arbitrarily \(C^2\)-close to the sphere of radius \(R\) by taking \(a\) small. They are smooth away from their two axial points, and one can choose infinitely many that are not ellipsoids. In particular, this applies to \(g(s)=s^\alpha\) for **every real \(\alpha<-1\)**.

This supplies a whole class in the exact [Cieślak–Wołowik 2009, §5, p. 422](https://doi.org/10.1515/dema-2009-0218) problem of determining which strictly monotone \(g\) admit an oval with two \(g\)-chordal points; see also the [authors' archived full text](https://www.researchgate.net/publication/266032702_g-Chordal_curves). It is not the positive-power Gardner conjecture reported by [Klee–Wagon, Chapter 2, p. 84](https://djvu.online/file/oV2vSMK3bRPf8), and makes no exclusion or classification claim for other powers. Falconer's [1983 paper](https://doi.org/10.1007/BF00181619) treats the boundary exponent \(\alpha=-1\), including nonelliptic convex examples at lower regularity and ellipse rigidity under twice differentiability at a focal-axis endpoint. The chord-map method is classical; for the central-reflection half-map and its reversibility see [Rychlik 1997, §2.1–2.2, Lemma 1 (crediting M. Wojtkowski)](https://alamos.math.arizona.edu/rychlik/equichordal/onefile-fullpage.pdf#page=6). The new step is constructing actual invariant convex curves, with uniform second-order control, in the strict gap (1).

## 1. Chord involution and a high-order approximate circle

Rescale to \(R=1\), replacing \(g(s)\) by \(g(Rs)\) if necessary. Work first in the plane. Put \(p=(a,0)\), \(C_a=g(1-a)+g(1+a)\), and, for \(r\) close to \(1\), let \(f_a(r)\) be the unique nearby solution \(g(f_a(r))=C_a-g(r)\). It is smooth by the inverse function theorem, \(f_a\circ f_a=\mathrm{id}\), \(f_a(1\pm a)=1\mp a\), and \(f_0'(1)=-1\). All maps below are defined on a fixed neighborhood of the unit circle after restricting \(a\) and, when composing, reducing that neighborhood. The planar chord involution \(F_+(p+ru)=p-f_a(r)u\), \(|u|=1\), is defined there. Set \(H=-F_+\), so
\[
 H(p+ru)=-p+f_a(r)u.
\]
This map preserves the upper half-plane locally and fixes each of \((\pm1,0)\). Let \(S(x,y)=(-x,y)\) and \(T(x,y)=(x,-y)\). Since \(F_+^2=\mathrm{id}\), \(F_+\) commutes with \(T\), and \(-I=ST\), we have \(T H=H T\) and \(S H S=H^{-1}\). Thus \(J=H S\) is an involution. In ordinary polar coordinates \((\theta,r_{\rm pol})\) about the origin, \(H_0(\theta,r_{\rm pol})=(\theta,f_0(r_{\rm pol}))\), and \(G=H^2\) satisfies \(G_0=\mathrm{id}\).

For each fixed \(M\) there is a unique formal radial graph through order \(M\),
\[
 \rho_a^0(\theta)=1+\sum_{j=1}^M a^j b_j(\theta), \tag{2}
\]
whose image under \(H\), as a radial graph, differs from it by \(O(a^{M+1})\) in every fixed \(C^k\) norm. Indeed write \(H(\theta,r)=(X_a(\theta,r),Y_a(\theta,r))\). The graph residual is \(Y_a(\theta,\rho(\theta))-\rho(X_a(\theta,\rho(\theta)))\). At \(a=0\), \(X_0=\theta\) independently of \(r\), and \(\partial_rY_0(\theta,1)=-1\). If degrees \(<j\) have been killed, adding \(a^j b_j(\theta)\) changes exactly the order-\(j\) residual by \(-2b_j(\theta)\). This recursively constructs smooth \(b_j\). Converting the residual to graph error preserves its \(C^k\) order because the angular map along the approximate graph is \(\mathrm{id}+O(a)\) in each fixed smooth norm. The same order holds for \(H^{-1}\) and \(G^{\pm1}\): the graph transforms and their inverses have bounded derivatives on these smooth near-circle graphs. Reflection \(T\) commutes with \(H\); \(S\) conjugates \(H\) to its inverse. Applying either reflection to (2) gives a solution to the same formal equation, and uniqueness makes (2) symmetric under both. Its values at \(0,\pi\) equal \(1\) exactly: at each recursion the residual at these angles was zero because \(H\) fixes the axial point in question, hence the new coefficient is zero there. Below fix \(M=3\), so the graph defects have order \(a^4\).

In the shifted polar coordinates \((\theta,z)=(\theta,r_{\rm pol}-\rho_a^0(\theta))\), we use \(X,Z\) for the two components of whichever map is under discussion. For \(G^{\pm1}\), uniformly on a fixed small tube,
\[
 (X,Z)-(\theta,z)=O_{C^k}(a),\qquad Z(\theta,0)=O_{C^k}(a^4). \tag{3}
\]
The first assertion follows from the identity at \(a=0\), the second from (2). For \(H\), the same second assertion holds but the linearization in \(z\) at \(a=0\) is \(-1\), not \(+1\).

## 2. A reversible fundamental arc and propagation in the central region

If a point \(x=p+ru\) of the tube is in the upper half-plane, then \(x\) and \(Hx\) have arguments in \((0,\pi)\) and
\[
 \det(x,Hx)=a(r+f_a(r))u_y>0.
\]
Consequently \(H\) strictly increases the angle there. The increase is at most \(C a\) everywhere in the tube and at least \(c_\delta a\) on any fixed angular subinterval \([\delta,\pi-\delta]\), with the inward band reduced if needed when taking one inverse step. For the upper bound use the smooth angular lift \(X_a-\theta=O(a)\); for the lower bound use the displayed determinant, \(u_y\asymp\sin\theta\), and bounded positive radii.

Put \(\theta_0=\pi/2\), \(A=(\theta_0,0)\) in the shifted coordinates, and let \(\theta_1\) be the angle of \(H A=J A\), so \(\theta_1-\theta_0\asymp a\). Since (2) is \(S\)-symmetric, \(Z_J(\theta,0)=O_{C^k}(a^4)\). The equation
\[
 z-Z_J(\theta,z)=0
\]
defines a unique small smooth graph \(z=e_*(\theta)\) with \(C^k\) norm \(O(a^4)\): its \(z\)-derivative is \(2\) at \(a=z=0\). The defining function changes sign under \(J\), so this graph is \(J\)-invariant; all points involved lie in a tube of width \(O(a^4)\) and the uniqueness applies also to their images. On the graph the angle map of \(J\) has derivative \(-1+O(a)\). Its value at \(\theta_0\) is \(\theta_1+O(a^4)\), and it has exactly one fixed angle \(\theta_*\) near \((\theta_0+\theta_1)/2\), with both distances to \(\theta_0,\theta_1\) comparable to \(a\). These statements follow from the mean value theorem and the decreasing derivative; for example \(j(\theta)-\theta\) has derivative \(-2+O(a)\). Its fixed angle gives a fixed point of \(J\) on the graph.

On \([\theta_0,\theta_*]\), blend \(0\) and \(e_*\) using a fixed smooth cutoff in \((\theta-\theta_0)/(\theta_*-\theta_0)\) which is zero near \(0\) and one near \(1\). Optionally add any smooth perturbation supported in a fixed middle subinterval of this rescaled interval and of \(C^2\)-norm at most \(a^2\) in the **original angular coordinate**. The resulting half-arc has \(C^2\) size \(O(a^2)\) as a shifted graph. Reflect it by \(J\) to get one full seed arc \(\Gamma_0\) from \(A\) to \(HA\). It is a smooth radial graph: on the reflected part the angle derivative is \(-1+O(a)+O(\|z\|_{C^1})\), it has the same \(C^2\) error order by bounded derivatives of \(J\) and \(Z_J(\cdot,0)=O_{C^2}(a^4)\), and near \(\theta_*\) both pieces are portions of the very same \(J\)-invariant graph. Near \(A\) the arc is the model; near \(HA\) it is the \(H\)-image of the model since \(J=HS\) and the model is \(S\)-symmetric. Thus \(H^m\Gamma_0\) and \(H^{m+1}\Gamma_0\) join smoothly wherever they are defined. Their angular intervals have common endpoints and disjoint interiors whenever successive images are radial graphs. The union of all images is \(S\)-invariant since \(S H S=H^{-1}\) and \(S\Gamma_0=H^{-1}J\Gamma_0=H^{-1}\Gamma_0\).

Here is uniform control of those images until they approach either axis. For a graph \(z=e(\theta)\) with \(\|e\|_{C^2}\le1\) and in the tube, the angle along \(G^{\pm1}\) has derivative \(1+O(a)\), and the output graph \(\tilde e\) satisfies
\[
 \|\tilde e\|_{C^2}\le (1+C a)\|e\|_{C^2}+C a^4. \tag{4}
\]
Indeed \(X(\theta,e)=\theta+O_{C^2}(a)\), while \(Z(\theta,e)-Z(\theta,0)\) equals \(e\) plus an error of \(C^2\)-norm at most \(C a\|e\|_{C^2}\), by (3) and the chain rule. Inverting the angular change costs a factor \(1+C a\) in the maximum norm over order \(0,1,2\) derivatives. Apply (4) separately to the two starting arcs \(\Gamma_0,H\Gamma_0\), iterating \(G\) toward angle \(\pi\) and \(G^{-1}\) toward angle zero. They enter any fixed sufficiently small endpoint strips after \(O_\delta(1/a)\) steps, with angle distance in \([\delta/2,\delta]\) at first full entry into the strip of width \(\delta\). This follows from the lower angular increment on \([\delta/2,\pi-\delta/2]\) and the \(O(a)\) upper increment, including the seed width and every interval width (endpoints differ by one \(H\)-step). Up to that time (4) gives \(O_\delta(a^2)\) throughout. This estimate also closes the induction that the graphs stay in the fixed tube and satisfy the small norm assumed.

## 3. The endpoint gap and actual \(C^2\) gluing

In either endpoint neighborhood let \(s\ge0\) be the angular distance to the endpoint, and use the attracting map \(G^{-1}\) at angle \(0\), \(G\) at angle \(\pi\). Write this map in shifted coordinates as \((X(s,z),Z(s,z))\). Reflection \(T\) makes \(X\) odd and \(Z\) even in \(s\) in the continued chart across the axis. The maps fix \((0,0)\). Their derivative there is diagonal in the \((s,z)\) coordinates with factors
\[
 \beta=\left(\frac{1-a}{1+a}\right)^2,\qquad
 \gamma=\left(\frac{g'(1+a)}{g'(1-a)}\right)^2. \tag{5}
\]
To see this, for \(H\) the transverse Cartesian derivative at \((1,0)\) is \(f_a(1-a)/(1-a)=(1+a)/(1-a)\); its axial derivative is \(f_a'(1-a)=-g'(1-a)/g'(1+a)\). At the other endpoint the corresponding ratios are reciprocal, retaining the minus sign for the axial derivative. Ordinary polar coordinates at the unit axial points preserve these scalar factors, and the shifted graph has first derivative zero there. Squaring and choosing the attracting direction gives (5). Condition (1) yields constants \(c>0\) with
\[
 \beta\le1-ca,\qquad \gamma/\beta^2\le1-ca
\]
for all sufficiently small \(a>0\) (for the second inequality apply strict negativity of the derivative at \(1\) of \(r^2|g'(r)|\)).

For a graph in \(0<s\le\delta\) put
\[
 W(e)=\sup_s\max\{|e(s)|/s^2,\ |e'(s)|/s,\ |e''(s)|\}.
\]
For \(W(e)\le1\), its image is a graph in closer angles and
\[
 W(\tilde e)\le [\gamma/\beta^2+C a\delta^2] W(e)+C a^4. \tag{6}
\]
For detail, parity and (3) imply
\[
 \frac{X(s,z)}s=\beta+O(a(s^2+|z|)),\qquad
 X_s=\beta+O(a(s^2+|z|)),\quad X_z=O(as),\quad
 X_{ss}=O(as),\ X_{sz}=O(a),\ X_{zz}=O(as).
\]
With \(E(s)=Z(s,0)\), we have \(E(0)=E'(0)=0\), \(\|E\|_{C^2}=O(a^4)\), and
\[
\begin{split}
 Z(s,z)-E(s)&=[\gamma+O(a(s^2+|z|))]z,\qquad
 Z_z=\gamma+O(a(s^2+|z|)),\\
 Z_s-E'&=O(as|z|),\quad
 Z_{ss}-E''=O(a|z|),\quad Z_{sz}=O(as),\quad Z_{zz}=O(a).
\end{split}
\]
These are Taylor estimates with uniform derivatives of \(G^{\pm1}-\mathrm{id}\); the odd/even statements apply at each fixed \(z\). On the graph let \(D=(X(s,e(s)))'\), \(N=(Z(s,e(s)))'\). Then \(D=\beta+O(a s^2)>0\), \(\tilde e'=N/D\), and \(\tilde e''=N'/D^2-ND'/D^3\). In the ratios \(\tilde e/X^2,\tilde e'/X\) and in \(\tilde e''\), the leading coefficients on \(e/s^2,e'/s,e''\) are \(\gamma/\beta^2\); each mixed term is bounded by \(C a s^2 W(e)\) using \(|e|\le s^2W(e), |e'|\le sW(e)\), \(|e''|\le W(e)\). The forcing terms have magnitude \(O(a^4)\) using \(E(0)=E'(0)=0\). This proves (6).

Choose \(\delta\) fixed small enough that both \(X/s\le1-c'a\) and the coefficient in (6) is at most \(1-c'a\). The central bounds give \(W(e)=O_\delta(a^2)\) on the entering strips. Iterating (6) keeps \(W=O_\delta(a^2)\) and the angles contract all the way to the endpoint. This proves that the entire union of arcs is defined, stays close in \(C^2\) on open angular intervals, and covers every angle between \(0\) and \(\pi\): successive intervals are adjacent, and their endpoints tend to \(0,\pi\).

To see actual continuity of the second derivative at each endpoint, not just boundedness, improve the local reference graph by subtracting \(b s^2\) from the shifted coordinate \(z\), with
\[
 b=Z_{ss}(0,0)/(2(\beta^2-\gamma))=O(a^3).
\]
The conjugated map still satisfies (3)'s \(O_{C^4}(a)\) difference from identity and has the same derivative at the endpoint. Its new forcing \(\tilde Z(s,0)\) has zero constant, first, and second derivatives at \(0\): the second-order coefficient is \(Z_{ss}(0,0)/2+\gamma b-\beta^2 b=0\). It is even and its fourth derivative is \(O(a)\). Thus the last term in (6) is now at most \(C a\,s_{\max}^2\) on an input arc of largest angle distance \(s_{\max}\), by Taylor's theorem up to order four. For fixed \(a\), \(s_{\max}\) tends to zero geometrically, and the recurrence \(W_{j+1}\le(1-c'a)W_j+C a\,s_{\max,j}^2\) makes \(W_j\to0\) on each of the even and odd arc chains. The previously proved bound and \(b=O(a^3)\) keep the transformed norm \(\le1\). Hence \(e=b s^2+o(s^2)\), \(e'=2bs+o(s)\), and \(e''=2b+o(1)\) in the local \(s\) coordinate. The upper arc extends \(C^2\) with zero polar derivative at each axis point. Reflect it through the horizontal axis. The reflection is \(C^2\) at those points; the \(S\)-symmetry of the upper arc also gives central symmetry of the whole curve.

## 4. Strict convexity, the two chordal points, and revolution

The full radial graph is \(C^2\)-close to \(1\) by (2), (4), (6), and the endpoint limits. Consequently its curvature has positive numerator \(r^2+2(r')^2-rr''\) everywhere. A closed polar graph this close to the circle with positive curvature is a strictly convex oval (its tangent turns once monotonically). Its body contains both focal candidates for small \(a\). The upper arc is \(H\)-invariant, and its opposite under \(-I\) is the lower arc. Hence \(F_+\) maps the upper arc bijectively to the lower, and involutivity maps back; the axial endpoints are swapped as well. Every ray through \(p\) therefore has the stipulated opposite chord endpoint and \(g\)-sum \(C_a\). Central reflection gives the same property at \(-p\).

For \(d>2\) revolve the meridian about the horizontal axis. Its radial function on \(S^{d-1}\) is the same meridian profile in the polar angle to the axis. Off the poles this gives Hessian eigenvalues \(\rho''(\theta)\) and \(\rho'(\theta)\cot\theta\); the latter is uniformly small for a profile \(C^2\)-close to constant with zero derivatives at the two poles. At each pole a function of geodesic radius with zero first derivative and continuous second derivative extends \(C^2\) in normal coordinates (the tangential radial Hessian ratio tends to the same second derivative). Thus the boundary is still \(C^2\)-close to the unit sphere and all principal curvatures are positive. Convexity also follows directly by revolution of the convex meridian symmetric in the axis: the transverse radius as a function of axial coordinate is nonnegative concave. Every chord through either axial candidate belongs to a meridian plane and has the already proved \(g\)-sum. Distinct small seed perturbations yield distinct meridians, since they differ in the original half-arc at a fixed angle, and hence distinct bodies. At most one is an ellipsoid: by the symmetries such an ellipsoid has axial radius \(1\) and a common transverse radius \(B\), and its perpendicular chord through \(p\) gives \(2g(B\sqrt{1-a^2})=C_a\), determining \(B\) by injectivity.

**Additional priority check.** [Abbas, 2017 thesis, Theorem 2.2.3, p. 24](https://spectrum.library.concordia.ca/id/eprint/982811/1/Abbas_MASc_F2017.pdf#page=31) asserts negative-power examples for star bodies by taking a power of one focal radial function. Its equality computation is only at the first focus; the proposed second point need not even be interior. In its notation take focus separation \(2c=2\), eccentricity \(1/2\), and the square-root operation \(p=2\). The starting ellipse has signed axial intercepts \(1,-3\) in the displayed focal chart. The square-root radial curve has intercepts \(1,-\sqrt3\), so the asserted second focus at \(-2\) lies outside. The proof above instead preserves each full chord involution and gives strictly convex nonellipsoids even at every \(\alpha<-1\); it does not rely on that thesis assertion. Targeted searches found no earlier proof with this scope.
