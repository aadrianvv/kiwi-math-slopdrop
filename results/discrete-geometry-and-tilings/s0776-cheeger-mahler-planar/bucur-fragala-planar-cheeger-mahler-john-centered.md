# The nonsymmetric planar Cheeger–Mahler inequality with the John center fixed

**Research draft, 19 December 2026.** This is a same-package companion to the [centrally symmetric planar theorem](bucur-fragala-planar-cheeger-mahler-central-symmetry.md). The [Bucur–Fragalà publication (2018)](https://doi.org/10.1017/S0308210518000124) states a polar-product result for planar axisymmetric bodies, and its separate reverse Faber–Krahn result does not cover the polar product. For general bodies an affine invariant spectral polar product needs a convention fixing the base point of polarity. We use the affine-equivariant **John center**. This theorem does not impose a separate prescribed center such as the centroid or Santaló point, and it does not concern Dirichlet eigenvalues.

Let \(j(K)\) be the center of the maximal inscribed ellipse of a full-dimensional planar convex body \(K\), and define
\[
 \mathscr C_J(K)=\inf_{T\in\mathrm{GL}_2(\mathbb R)}
     h\bigl(T(K-j(K))\bigr)\,h\bigl((T(K-j(K)))^\circ\bigr),
\]
with Euclidean Cheeger constant \(h\) and polarity about zero. This is equivalent to taking all affine images with John center zero. Write \(M=3\sqrt3\) and \(s=\sqrt\pi\).

**Theorem.** For every \(K\), the John normalization, in which the maximal inscribed ellipse is \(B_2\), satisfies
\[
 h(K)h(K^\circ)\ \le\ 2(1+s/\sqrt M)^2.
 \tag{1}
\]
Equality in John position holds only for circumscribed equilateral triangles, and all such triangles attain it. The supremum of \(\mathscr C_J\) is the same constant, attained exactly by the affine class of triangles. On that affine class the infimum is attained exactly at the equilateral images.

## 1. Scalar reduction

Put the John ellipse equal to the unit disk \(B_2\). Denote \(A=|K|\), \(C=|K^\circ|\), and let \(L=1/r(K^\circ)\) for the inradius of \(K^\circ\) with arbitrary inball center. John inclusions give \(B_2\subset K\subset2B_2\), and \(\pi\le A\le M\). Here is an elementary verification of the upper area bound that will also be used later. Take a finite set of unit John normals \(u_i\) with positive weights \(c_i\), so that
\(\sum_i c_i u_i=0,\ \sum_i c_i u_i u_i^\mathsf{T}=I\), and \(\sum_i c_i=2\). These are tangent contact normals; the circumscribed polygon \(Q=\{x:u_i\cdot x\le1\ \forall i\}\) shares that John certificate, so \(Q\subset2B_2\). The cyclic successive angular gaps \(\alpha_i\) are less than \(\pi\) by positive balance and spanning. Each pair of consecutive tangents intersects at a vertex of \(Q\) of radius \(\sec(\alpha_i/2)\), since all other contact directions are outside the intervening arc. Hence every \(\alpha_i\le2\pi/3\) and
\[
 |K|\le |Q|=\sum_i\tan(\alpha_i/2)\le(3\sqrt3/(2\pi))\sum_i\alpha_i=M .
\]
The tangent bound is by convexity on \([0,\pi/3]\), with equality only if all positive gaps are \(2\pi/3\). Therefore \(A=M\) forces \(K=Q\) to be the circumscribed equilateral triangle.

As \(K^\circ\subset B_2\), [Florian's area-sum theorem](https://mathematica-pannonica.ttk.pte.hu/articles/mp07-2/mp07-2-171-176.pdf#page=1) gives \(C\ge6-A\). The nonsymmetric planar [Mahler–Meyer lower bound with an arbitrary interior point of polarity](https://arxiv.org/abs/1507.01481) gives \(AC\ge27/4=M^2/4\). By the Cheeger erosion estimate (1) of the symmetric companion, valid for every planar convex body,
\[
 h(K)h(K^\circ)\le (1+s/\sqrt A)(L+s/\sqrt C).
 \tag{2}
\]
Write \(\delta=2-L\ge0\), \(b=s/\sqrt M\), and \(x=\sqrt{A/M}\in[b,1]\). The area-product bound in (2) gives
\[
 h(K)h(K^\circ)\le (1+b/x)(2-\delta+2bx)
 = 2(1+b)^2+\frac{2b(1-x)^2-\delta(x+b)}{x}.
 \tag{3}
\]
In particular \(\delta\ge(1-x)^2\) is sufficient, strictly so if this scalar inequality is strict.

If \(\delta\ge 1/128\) and \(A\ge9/2\), then \(x^2\ge\sqrt3/2>(11/12)^2\), so (3) is strict. If \(A\le9/2\), the area-sum bound in (2) gives the upper envelope \((1+s/\sqrt A)(2-1/128+s/\sqrt{6-A})\), log-convex on \([3,9/2]\). At \(A=9/2\) the two area lower bounds agree, so the preceding strict bound holds. At \(A=3\) the envelope is less than \(2+\sqrt3\,s+s^2/3<2(1+b)^2\), since \(\sqrt3<4/\sqrt M\) (equivalently \(243<256\)) and \(1/3<2/M\). Thus (1) is strict throughout this regime. We prove the sufficient scalar inequality for the remaining \(\delta<1/128\) next.

## 2. A nearly maximal inverse polar inradius forces a large triangle

For \(c\in\mathbb R^2\) and \(r>0\), \(c+rB_2\subset K^\circ\) is equivalent to \(c\cdot y+r|y|\le1\) for all \(y\in K\). Setting \(a=c/r\) gives
\[
 L=\min_{a\in\mathbb R^2}\max_{y\in K}(|y|+a\cdot y).
 \tag{4}
\]
The minimum exists since the objective is continuous and at least \(1+|a|\). The convex hull of the active sites at a minimizer contains zero: otherwise strict separation and compactness give one direction in which all these active affine functions decrease, and moving sufficiently little in it strictly lowers their maximum (the compact set away from an active neighborhood has a uniform slack). By planar Carathéodory there are at most three active sites \(y_i\) with positive weights \(w_i\) summing to one, \(\sum_i w_i y_i=0\). We then have \(L=\sum_i w_i|y_i|\). Put \(r_i=|y_i|\le2\) and call a site good if \(r_i\ge19/10\). The total weight of the other sites is at most \(10\delta\). Rotate the picture so that the direction of a longest active site is zero, and denote its length by \(r_1\ge2-\delta\).

Any site of length \(r>1\) makes angle at least \(\beta(r)=\arccos(1/r)\) with every John normal, since \(u_i\cdot y\le1\). On \([19/10,2]\) the derivative of \(\beta\) is \(1/(r\sqrt{r^2-1})<1/3\). The gap containing \(y_1\) has length at most \(2\pi/3\) by §1, so its two endpoints are within angular distance \(\delta/3\) of \(-\pi/3,+\pi/3\), respectively. There is also a contact within distance \(1/10\) of angle \(\pi\). Indeed, write \(t_i=u_i\cdot(y_1/r_1)\) and \(t_{\min}=\min_i t_i\). From \(t_i\le 1/r_1\) we have
\(t_i^2\le(t_{\min}+1/r_1)t_i-t_{\min}/r_1\).
Summing with the John weights gives \(1\le-2t_{\min}/r_1\), or \(t_{\min}\le-r_1/2\le-255/256\). The asserted angular bound follows from \(\cos(1/10)<255/256\).

The three chosen contacts are within \(1/10\) of the ideal angles \(-\pi/3,\pi/3,\pi\). A good site stays angular distance at least \(\pi/3-1/30\) from each, so it lies within \(\epsilon=2/15\) of one of the three intermediate ideal directions \(0,2\pi/3,4\pi/3\); these clusters lie in different arcs between the chosen contacts. For a unit direction at the midpoint of any two cluster centers along their shorter arc, every good site in either cluster has projection at least
\[
 \frac{19}{10}\cos(\pi/3+\epsilon)
 \ \ge\ \frac{19}{10}\bigl(1/2-1/225-2/15\bigr)
 \ =\ \frac{3097}{4500}\ >\ \frac23 .
\]
If at most two clusters were represented, their projection contribution would exceed \((2/3)(1-10\delta)\), while the bad sites contribute at least \(-20\delta\). This contradicts zero balance, since \(10\delta<5/64\). Thus there is exactly one active site in each cluster and no bad site. Applying the same two-cluster projection to the two sites other than \(y_i\) gives
\((2/3)(1-w_i)-2w_i\le0\), hence \(w_i\ge1/4\). From \(\sum_i w_i(2-r_i)=\delta\) all three lengths are at least \(2-4\delta\).

Set \(\eta=4\delta/3\). The three sites occupy distinct actual consecutive-contact gaps, each of length in \([2\pi/3-2\eta,2\pi/3]\), and each direction is within \(\eta\) of the midpoint of its gap. The total unused angular length outside those three gaps is at most \(6\eta\). Therefore the cyclic angular separations \(\gamma_i\) of the three sites belong to \([2\pi/3-4\eta,2\pi/3+8\eta]\). In particular \(\gamma_i<\pi\) and \(\sin\gamma_i\ge\sqrt3/2-8\eta>0\). Their inscribed triangle has area at most \(A\), so
\[
 A\ \ge\ \frac12\sum_i r_i r_{i+1}\sin\gamma_i
 \ \ge\ \frac32(2-4\delta)^2(\sqrt3/2-8\eta)
 \ \ge\ M-(12\sqrt3+64)\delta\ \ge\ M-85\delta.
\]
If \(\delta>0\), then \((85+M)\sqrt\delta<91/11<2M\), so \(A>M(1-\sqrt\delta)^2\). This gives \(\delta>(1-x)^2\), establishing strict (1) from (3). If \(\delta=0\), the above area bound gives \(A=M\) and the equality analysis in §1 makes \(K\) equilateral.

## 3. Sharpness and the centering convention

A triangle erodes homothetically about its incenter until it disappears. Hence \(h(D)=r(D)^{-1}+\sqrt{\pi/|D|}\) for each triangle \(D\). The area of any triangle of inradius \(r\) is at least \(Mr^2\), with equality only if equilateral (apply Jensen to the three tangent half-gap angles, or the perimeter inequality for triangles). Thus \(h(D)\sqrt{|D|}\ge\sqrt M+s\). The John center of a triangle is its centroid by affine symmetry and uniqueness of the John ellipse. Any triangle with that center at zero has triangular polar and area product \(27/4\), by linear equivalence to the equilateral triangle. Applying the last Cheeger lower bound to both triangles therefore gives product at least \((\sqrt M+s)^2/\sqrt{27/4}=2(1+s/\sqrt M)^2\), with equality exactly at an equilateral image. This proves sharpness and the affine-orbit assertion.

Unconstrained translation is not the asserted optimization. If polarity is still at zero but one is allowed to translate \(K\) arbitrarily with zero in its interior, the infimum of the Cheeger product is zero. In fact take any exposed point \(z\) and its exposing unit vector \(v\). For any fixed \(R>0\) choose a large \(t\) so that \(tv+RB_2\subset(K-z)^\circ\) with strict slack: near \(z\), \(R|y-z|\) is small and \(v\cdot(y-z)\le0\); away from \(z\), the latter has a uniform strictly negative bound. The same ball stays in \((K-z')^\circ\) for \(z'\) interior and sufficiently near \(z\). Its Cheeger constant is at most \(2/R\) by inclusion, whereas \(h(K-z')=h(K)\). This explains why fixing an affine-equivariant center is essential for the nonsymmetric positive result.