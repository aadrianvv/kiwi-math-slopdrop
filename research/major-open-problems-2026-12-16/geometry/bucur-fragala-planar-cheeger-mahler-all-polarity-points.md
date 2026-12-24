# The nonsymmetric planar Cheeger–Mahler inequality, uniformly in the point of polarity

**Research draft, 19 December 2026.** This is a same-package companion to the [centrally symmetric planar theorem](bucur-fragala-planar-cheeger-mahler-central-symmetry.md). The [Bucur–Fragalà publication (2018)](https://doi.org/10.1017/S0308210518000124) proves a polar-product result for planar axisymmetric bodies; its separate reverse Faber–Krahn result does not cover the polar product. We prove the nonsymmetric planar Cheeger bound, with a single John normalization controlling every possible interior point of polarity. No statement about Dirichlet eigenvalues or higher-dimensional upper bounds is made.

Write \(h\) for the Euclidean Cheeger constant, \(B_2\) for the unit disk, \(M=3\sqrt3\), and \(s=\sqrt\pi\).

**Theorem.** Let \(K\subset\mathbb R^2\) have John ellipse \(B_2\). For every \(z\in\operatorname{int}K\),
\[
 h(K)\,h((K-z)^\circ)\le 2(1+s/\sqrt M)^2. \tag{1}
\]
Equality holds exactly for an equilateral triangle circumscribed about \(B_2\), with \(z=0\). As a consequence, the supremum of
\[
 (K,z)\ \longmapsto\
    \inf_{T\in\mathrm{GL}_2(\mathbb R)}h(TK)\,h((T(K-z))^\circ),\qquad z\in\operatorname{int}K,
 \tag{2}
\]
is the same constant. Its maximizers are precisely triangles marked at their centroids. This includes the affine-invariant optimization for any prescribed affine-equivariant interior center, such as the centroid, the John center, or the Santaló point (these centers agree on triangles). It also gives the same sharp maximum if the product is first maximized over the point of polarity for each transformed body. An unrestricted *minimization* over translations is a different, degenerate problem, discussed below.

## 1. Scalar reduction

Put the John ellipse equal to the unit disk. Denote \(A=|K|\), \(C=|(K-z)^\circ|\), and let \(L=1/r((K-z)^\circ)\) for the inradius of the polar, allowing an arbitrary inball center. John inclusions give \(B_2\subset K\subset2B_2\), and \(\pi\le A\le M\). Here is an elementary verification of the upper area bound that will also be used later. Take a finite set of unit John normals \(u_i\) with positive weights \(c_i\), so that
\(\sum_i c_i u_i=0,\ \sum_i c_i u_i u_i^\mathsf{T}=I\), and \(\sum_i c_i=2\). These are tangent contact normals; the circumscribed polygon \(Q=\{y:u_i\cdot y\le1\ \forall i\}\) shares that John certificate, so \(Q\subset2B_2\). The cyclic successive angular gaps \(\alpha_i\) are less than \(\pi\) by positive balance and spanning. Each pair of consecutive tangents intersects at a vertex of \(Q\) of radius \(\sec(\alpha_i/2)\), since all other contact directions are outside the intervening arc. Hence every \(\alpha_i\le2\pi/3\), and
\[
 |K|\le |Q|=\sum_i\tan(\alpha_i/2)\le(3\sqrt3/(2\pi))\sum_i\alpha_i=M .
\]
The tangent bound is by convexity on \([0,\pi/3]\), with equality only if all positive gaps are \(2\pi/3\). Therefore \(A=M\) forces \(K=Q\) to be the circumscribed equilateral triangle.

The nonsymmetric planar [Mahler–Meyer lower bound with an arbitrary interior point of polarity](https://arxiv.org/abs/1507.01481) gives \(AC\ge27/4=M^2/4\). By the Cheeger erosion estimate (1) of the symmetric companion, valid for every planar convex body,
\[
 h(K)h((K-z)^\circ)\le (1+s/\sqrt A)(L+s/\sqrt C).
\]
Write \(\delta=2-L\), \(b=s/\sqrt M\), and \(x=\sqrt{A/M}\in[b,1]\). The area-product bound gives
\[
 h(K)h((K-z)^\circ)\le (1+b/x)(2-\delta+2bx)
 = 2(1+b)^2+\frac{2b(1-x)^2-\delta(x+b)}{x}. \tag{3}
\]
Since \(x\ge b\), \(\delta\ge(1-x)^2\) suffices for (1), strictly if the scalar inequality is strict. We prove that inequality next.

## 2. A nearly maximal inverse polar inradius forces large, separated spikes

For a disk centered at \(c\), the inclusion \(c+rB_2\subset(K-z)^\circ\) is equivalent to \(c\cdot(y-z)+r|y-z|\le1\) for all \(y\in K\). Setting \(a=c/r\) gives
\[
 L=\min_{a\in\mathbb R^2}\max_{y\in K}(|y-z|+a\cdot(y-z)). \tag{4}
\]
The minimum exists by continuity and coercivity (use a disk around \(z\) in \(K\)). At a minimizing \(a\), the convex hull of the vectors \(y-z\) of the active sites contains zero. Otherwise strict separation gives one direction along which all those affine functions decrease, and moving sufficiently little in it strictly lowers their maximum: the compact set outside an active neighborhood has uniform slack. By planar Carathéodory there are at most three active sites \(y_i\) with positive weights \(w_i\) summing to one, \(\sum_iw_i y_i=z\). Then \(L=\sum_i w_i|y_i-z|\). In particular \(L^2\le\sum_iw_i|y_i-z|^2=\sum_iw_i|y_i|^2-|z|^2\le4\), so \(\delta\ge0\), and
\[
 \sum_i w_i(4-|y_i|^2)+|z|^2\le4-L^2\le4\delta. \tag{5}
\]

We use one elementary area observation. A point of length \(r>1\) extends \(B_2\) by a tangent cap when taking the convex hull of the disk and that point. The cap lies between the rays through the two contact tangencies, at angular offsets \(\pm\beta(r)\), where \(\beta(r)=\arccos(1/r)\). Its area is \(G(r)=\tan\beta(r)-\beta(r)=\sqrt{r^2-1}-\arccos(1/r)\), by subtracting the circular sector from the quadrilateral formed with the origin and the tangent points. No John contact normal lies inside that angular interval, since \(u_i\cdot y\le1\). Consequently the caps of sites in distinct actual consecutive-contact gaps have disjoint interiors, and all lie in \(K\) by convexity. Also \(G'(r)=\sqrt{r^2-1}/r<1\).

If \(\delta\ge1/16\), then \(x\ge\sqrt{\pi/M}>3/4\), and (3) is strict. If \(1/40\le\delta<1/16\), (5) gives one site of length at least \(2\sqrt{1-\delta}>\sqrt{15}/2\). Since its length is at most \(2\) and its cap lies in \(K\), we have
\(A\ge 2\pi/3+\sqrt{11}/2>15/4\)
(use \(\pi>157/50\) and \(\sqrt{11}/2>829/500\)). Thus \(x^2>5/(4\sqrt3)>5/7>(27/32)^2\). This gives \((1-x)^2<25/1024<1/40\), so (3) is again strict.

Suppose now \(0\le\delta<1/40\). Put \(r_i=|y_i|\); call a site good if \(r_i\ge7/4\), and write \(W\) for the total weight of the other sites. Equation (5) gives
\[
 |z|\le2\sqrt\delta<1/3,\qquad
 W\le (16/15)(4\delta-|z|^2).
 \tag{6}
\]
Rotate so that the direction of a longest active site \(y_1\) is zero, with \(r_1\ge2\sqrt{1-\delta}\). On \([19/10,2]\) the derivative of \(\beta\) is \(1/(r\sqrt{r^2-1})<1/3\). Because \(2-r_1\le 2\delta\), the gap containing \(y_1\) has endpoints within \(2\delta/3\) of \(-\pi/3\) and \(+\pi/3\), by the contact distance \(\beta(r_1)\) and the upper gap \(2\pi/3\). There is also a contact within distance \(1/6\) of angle \(\pi\). Indeed, write \(t_i=u_i\cdot(y_1/r_1)\) and \(t_{\min}=\min_i t_i\). From \(t_i\le 1/r_1\) we have
\(t_i^2\le(t_{\min}+1/r_1)t_i-t_{\min}/r_1\). Summing with the John weights gives \(1\le-2t_{\min}/r_1\), or \(t_{\min}\le-r_1/2\le-\sqrt{1-\delta}\). The angular deviation is at most \(\arcsin\sqrt{\delta}<1/6\).

A good site stays angular distance at least \(\pi/3-1/10\) from each of these three contacts, because \(\beta'(r)<2/5\) for \(r\in[7/4,2]\). These three contacts are within \(1/6\) of the ideal angles \(-\pi/3,\pi/3,\pi\). The good directions therefore lie within \(4/15\) of one of the three intermediate ideal directions \(0,2\pi/3,4\pi/3\); each cluster lies in a different arc between the chosen contacts. For a unit direction at the midpoint of any two cluster centers along their shorter arc, every good site in either cluster has projection at least
\[
 \frac74\cos(\pi/3+4/15)\ >\
 \frac74(1/2-4/225-(7/8)(4/15))\ >\ g:=\frac37 .
\]
Indeed use \(\cos t\ge1-t^2/2\), \(\sin t\le t\), and \(\sqrt3/2<7/8\). If at most two clusters were represented, this projection of \(z=\sum_iw_i y_i\) would be at least \(g-(g+2)W\). With \(D=(g+2)16/15\in(5/2,8/3)\), (6) makes this lower bound larger than \(|z|\), since
\[
 g-D(4\delta-|z|^2)-|z|\ \ge\ g-4D\delta-1/(4D)\
 >\ 3/7-4/15-1/10>0.
\]
Thus all three clusters occur among the at most three active sites, exactly one apiece and no bad site. Applying the same two-cluster projection to the two sites other than \(y_i\) gives \(g(1-w_i)-2w_i\le |z|<1/3\), and hence \(w_i\ge(g-1/3)/(g+2)=2/51\). In (5) each \(4-r_i^2\ge(15/4)(2-r_i)\). Therefore
\[
 \sum_i (2-r_i)\ \le\ (51/2)(16/15)\delta\ <\ 28\delta\quad(\delta>0).
\]
Their tangent caps lie in distinct actual contact gaps, so
\[
 A\ge\pi+\sum_iG(r_i)\ge\pi+3G(2)-\sum_i(2-r_i)\ \ge\ M-28\delta .
\]
For \(0<\delta<1/40\), \((28+M)\sqrt\delta<34/6<2M\), so \(A>M(1-\sqrt\delta)^2\), giving the strict scalar inequality in (3). For \(\delta=0\), (5) forces \(z=0\) and the area bound gives \(A=M\); the equality analysis in §1 makes \(K\) equilateral.

## 3. Sharpness and the centering convention

A triangle erodes homothetically about its incenter until it disappears. Hence \(h(D)=r(D)^{-1}+\sqrt{\pi/|D|}\) for each triangle \(D\). The area of any triangle of inradius \(r\) is at least \(Mr^2\), with equality only if equilateral (Jensen on its three tangent half-gap angles, or the perimeter inequality for triangles). Thus \(h(D)\sqrt{|D|}\ge\sqrt M+s\). Any triangle at its centroid has triangular polar and area product \(27/4\), by linear equivalence to the equilateral triangle. Applying the Cheeger lower bound to both triangles gives product at least \((\sqrt M+s)^2/\sqrt{27/4}=2(1+s/\sqrt M)^2\), with equality exactly for an equilateral image.

To transfer (1) to (2), a linear map taking the centered John ellipse to \(B_2\) sends \(K\), up to a common translation, to a John-normalized shape. The marked point is transported by the same translation, the first Cheeger constant is translation-invariant, and subtraction of the marked point removes the common translation in the polar. Therefore the strict upper bound applies unless the orbit is a centroid-marked triangle. The same chosen map works simultaneously for the supremum over all polarity points, while evaluating at the centroid gives the lower bound for triangles. The centroid is fixed by all affine permutations of a triangle's vertices, and it is their unique common fixed point; hence every affine-equivariant center selects it.

If instead one is allowed to translate \(K\) arbitrarily before polarity about zero and take the infimum over these translations, the infimum of the Cheeger product is zero. In fact take an exposed point \(z\) and its exposing unit vector \(v\). For any fixed \(R>0\) choose a large \(t\) so that \(tv+RB_2\subset(K-z)^\circ\) with strict slack: near \(z\), \(R|y-z|\) is small and \(v\cdot(y-z)\le0\); away from \(z\), the latter has a uniform strictly negative bound. The same ball stays in \((K-z')^\circ\) for \(z'\) interior and sufficiently near \(z\). Its Cheeger constant is at most \(2/R\) by inclusion, whereas \(h(K-z')=h(K)\). The positive theorem controls all marked points from above; it does not identify this translation-minimized, identically zero functional with (2).