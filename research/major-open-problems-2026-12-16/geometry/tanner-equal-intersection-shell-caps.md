# Tanner's equal-intersection shell conjecture in the plane and in every dimension before cap overlap

**Theorem.** Let \(B\) be the Euclidean unit ball, \(S=\partial B\), and let \(P\) be an intersection of at most \(m\) closed halfspaces. The **inside volume** is \(|P\cap B|\) and the **inside shell** is \(\mathcal H^{d-1}(P\cap S)\).
 
1. If \(d=2,\ m\ge3\), the centered regular \(m\)-gon minimizes the inside shell among all such \(P\) of the same inside area, for every scale of the reference polygon. In particular this proves the entire planar case of Tanner's Conjecture 1, including triangles not containing the disk center. The same comparison holds for hyperbolic geodesic disks and for spherical geodesic disks of radius \(<\pi/2\), with geodesic polygons and areas/lengths.
2. If \(d\ge3,\ m=d+1\), the same holds when the centered regular reference simplex has inradius \(b\ge\sqrt{(d-1)/(2d)}\), in unit-radius normalization. In the nontrivial range \(b<1\), this is precisely the range before the reference complement caps start to overlap. There is no centering, tangency or lower inradius assumption on the competitor. In addition, if the reference circumradius is at most one its shell is zero and the comparison is immediate. No claim is made for \(1/d<b<\sqrt{(d-1)/(2d)}\) in dimensions \(d\ge3\).

We prove a general weighted cap-partition inequality, then these assertions. This directly treats the *equal ball-intersection volume* axis, not fixed total simplex volume or fixed inball.

## 1. A radially monotone cap partition

Write \(P=\bigcap_{i=1}^m\{x:u_i\cdot x\le b_i\}\), with \(u_i\) unit. Empty spherical caps \(b_i\ge1\) can be ignored (keep a zero slot); if some \(b_i\le-1\), the competitor volume and shell are both zero, and the shell inequality in the applications is immediate. For the remaining caps let \(\theta_i=\arccos b_i\in(0,\pi)\), \(C_i=\{x\in S:d_S(x,u_i)<\theta_i\}\) and \(U=\bigcup C_i\). Its measure \(A=|U|_S\) is the *omitted shell*. Partition \(U\) into \(D_i\) by minimizing \(d_S(x,u_i)-\theta_i\), breaking ties by the smallest index. Then \(D_i\subseteq C_i\). Every nonempty \(D_i\) is radially star-shaped about \(u_i\), using the unique shorter spherical geodesics inside \(C_i\). In fact for a unit-speed shorter geodesic \(\gamma\) from \(u_i\), for \(0\le s\le t<\theta_i\),
\[
d_S(\gamma(s),u_j)-\theta_j-(s-\theta_i)
\ \ge\ d_S(\gamma(t),u_j)-\theta_j-(t-\theta_i)
\]
by the triangle inequality. This preserves both weak inequalities and the strict ones for \(j<i\), and also preserves the condition \(s<\theta_i\). Thus on a ray of the spherical polar coordinates its radial extent is an initial interval, possibly empty. No assumption that a cap contains its own center cell before making this assignment is needed.

Write \(a_i=|D_i|_S\), and let \(A_d(\theta)=\mathcal H^{d-2}(S^{d-2})\int_0^\theta\sin^{d-2}v\,dv\) be the area of an angular cap. Fix a radial positive density \(w(|x|)\) on \(B\) of finite total mass, and let \(F(a)\) denote the mass of a ball cap with angular area \(a\). For a cap with \(0<\theta_i\le\pi/2\), consider just the volume cap over angular directions in \(D_i\). The angular ray contribution at spherical polar angle \(v\) is \(f_i(v)=\int_{b_i/\cos v}^{1}w(r)r^{d-1}\,dr\), where at \(b_i=0\) it equals the full radial mass \(c_w=\int_0^1w(r)r^{d-1}\,dr\) for \(v<\pi/2\). For \(b_i>0\) it decreases strictly with \(v\). Along each polar ray, the average of this function on its initial interval, with measure \(\sin^{d-2}v\,dv\), is at least its average over \((0,\theta_i)\). Integrating the equivalent unnormalized inequality over the polar directions gives the lower bound
\[
 a_i\, F\bigl(A_d(\theta_i)\bigr)/A_d(\theta_i)
\tag{1}
\]
on the omitted mass in this disjoint angular sector. If \(F\) is convex up to hemispheres, \(F(0)=0\) gives (1) \(\ge F(a_i)\). If \(b_i<0\), then every ray through \(D_i\) is omitted for all \(0<r\le1\): \(r\langle u_i,x\rangle>b_i\) follows from \(\langle u_i,x\rangle>b_i\) and \(b_i<0\). Its mass in the sector is \(c_w a_i\). The sectors for different \(i\) are disjoint; any uncounted omitted mass is nonnegative.

For the measures needed here take
\[
 w_\lambda(r)=(1-\lambda r^2)^{-(d+1)/2},\qquad -\infty<\lambda<1,
\]
including Euclidean volume at \(\lambda=0\). With \(a=A_d(\theta)\) and \(b=\cos\theta\), differentiating the ball cap by its cutting-plane height gives
\[
 F_\lambda'(a)=
 \frac{\sin^2\theta}
 {(d-1)(1-\lambda\cos^2\theta)(1-\lambda)^{(d-1)/2}} .
\tag{2}
\]
Indeed \(dA_d/d\theta=\mathcal H^{d-2}(S^{d-2})\sin^{d-2}\theta\) and the cutting disk at height \(b\) has weighted mass
\[
 \mathcal H^{d-2}(S^{d-2})\int_0^{\sin\theta}
 \frac{t^{d-2}\,dt}{(1-\lambda b^2-\lambda t^2)^{(d+1)/2}}
 =
 \frac{\mathcal H^{d-2}(S^{d-2})\sin^{d-1}\theta}
 {(d-1)(1-\lambda b^2)(1-\lambda)^{(d-1)/2}} .
\]
The integral uses the derivative of \(t^{d-1}(1-\lambda b^2-\lambda t^2)^{-(d-1)/2}\). Thus \(F_\lambda\) is strictly increasing, strictly convex from zero up to a hemisphere, and its derivative is symmetric about hemispherical area. In particular, for all \(P\) containing the origin the omitted mass satisfies
\[
 \mu_\lambda(B\setminus P)\ge m F_\lambda(A/m).
\tag{3}
\]
Here all \(a_i\) are at most a hemisphere, and (1) and Jensen give (3). We will use a different argument for all signed planar offsets and a supporting-line argument for higher-dimensional Euclidean signed offsets.

## 2. The entire planar range (including signed offsets)

Each \(D_i\) is an arc up to endpoints: in both tangent directions from \(u_i\) its restriction is an initial interval of length at most \(\theta_i<\pi\), by the partition above. For \(a_i=\mathcal H^1(D_i)\), the convex hull of its closure is the ball cap subtending angular length \(a_i\), even for a major arc. It lies in the closed halfspace for cap \(C_i\), so is omitted up to area zero. These convex hulls have disjoint interiors. Indeed the chord between the endpoints of one arc separates that arc from the complementary arc, which contains the interior of every other arc; hence all other convex hulls lie in the other closed halfplane. Length-zero cells give no mass. Consequently
\[
 \mu_\lambda(B\setminus P)\ge\sum_i F_\lambda(a_i)\ge mF_\lambda(A/m).
\tag{4}
\]
For the second step, if \(x\ge y\ge0\) and \(x+y\le2\pi\), then \(x/2\) lies between \(y/2\) and \(\pi-y/2\), and (2) gives \(F_\lambda'(x)\ge F_\lambda'(y)\). Hence moving mass from a larger to a smaller coordinate toward equality never increases the sum; a finite sequence of such transfers to or from the mean gives (4). Indeed, at each step choose entries on opposite sides of \(A/m\) and move the smaller of their two discrepancies. Zero slots are allowed.

The regular centered \(m\)-gon has radial normal spacing \(2\pi/m\). Whenever its shell has positive length and it does not contain the whole disk, its omitted arcs of common angular radius \(\theta\) are mutually disjoint, since \(0<\theta<\pi/m\); its omitted mass is then exactly \(mF_\lambda(A_{\rm reg}/m)\). Equation (4) and the strict monotonicity of \(F_\lambda\) give \(A\le A_{\rm reg}\) at equal omitted mass. If regular shell is zero the result is immediate, and if regular contains \(B\), equal omitted mass zero forces competitor containing the disk (the complement of a closed halfspace is open). This proves the planar theorem.

For a unit-curvature geodesic disk of radius \(R\), the gnomonic chart on the hemisphere about its center sends great-circle cuts to affine lines, takes the disk to radius \(\tan R\), and has Jacobian \((1+|x|^2)^{-3/2}\); in curvature \(-1\) the Klein chart analog takes the disk to radius \(\tanh R\) and has Jacobian \((1-|x|^2)^{-3/2}\). Upon rescaling the chart disk to \(B\), these are \(w_\lambda\) up to a constant, with \(\lambda=-\tan^2 R\) and \(\lambda=\tanh^2 R\), respectively. The boundary circle measure is a constant multiple of angular length in both charts, and regular centered polygons become regular centered Euclidean polygons. If a defining spherical hemisphere becomes an empty or full affine cut in the chart, the zero-volume or redundant-cut convention applies. These comparisons match **inside volume and shell**, not the distinct arbitrary-dimension fixed-total-volume question.

## 3. Higher-dimensional Euclidean comparison up to first overlap

Let a reference consist of \(m\) equal omitted caps, of positive angular area \(a_0=A_d(\theta_0)\), whose interiors are pairwise disjoint, with \(\theta_0<\pi/2\). Assume \(F_0'(a_0)\le1/d\). In the Euclidean case \(c_w=1/d\) and \(F_0(|S|/2)=|S|/(2d)\). The tangent line \(\ell(a)=F_0(a_0)+F_0'(a_0)(a-a_0)\) lies below \(F_0\) up to a hemisphere and hence below \(a/d\) there, since a cap of at most hemispherical size with positive offset uses at most the full angular sector. For \(a\ge |S|/2\), the latter inequality persists since the slope of \(\ell\) is \(\le1/d\). It follows from (1) and the negative-offset sector comparison that every competitor satisfies
\[
 |B\setminus P|\ge\sum_{i=1}^m\ell(a_i)=mF_0(a_0)+F_0'(a_0)(A-ma_0).
\tag{5}
\]
The reference volume omitted is \(mF_0(a_0)\), because the spherical disjointness also separates the volume cap interiors (positive offsets). At equal omitted volume, (5) gives \(A\le ma_0\), proving the desired shell inequality. This is sharp already at the level of general halfspace intersections: equality at any positive \(a_0<|S|/2\) as above requires exactly \(m\) equal disjoint angular caps, and conversely those give equality. For necessity, strict convexity forces every \(a_i=a_0\) (the tangent line is strictly below \(a/d\) at and above a hemisphere, and negative cuts are strictly above the tangent at every \(a_i\)); then strict increase of \(F_0(a)/a\) for positive \(a\) up to a hemisphere forces \(A_d(\theta_i)=a_i\) in (1). Hence caps are disjoint up to null sets, which excludes intersecting interiors. No uniqueness of their directions is assumed. The zero omitted mass case is immediate as in the plane.

For the regular centered simplex, the \(m=d+1\) facet normals have pairwise inner product \(-1/d\), so this reference condition is \(b\ge\sqrt{(d-1)/(2d)}\), with \(\sin^2\theta_0\le(d+1)/(2d)\). For \(d\ge3\) we have \(F_0'(a_0)=\sin^2\theta_0/(d-1)\le1/d\), as needed. At the overlap threshold itself, equality also forces the competitor normals to be those of a regular simplex: all off-diagonal inner products are at most \(-1/d\), and nonnegativity of the squared sum forces them all equal to \(-1/d\). Before that threshold, many nonregular center arrangements can have disjoint equal caps, so equality need not mean regularity.

## 4. Original question and adjacent prior

R. M. Tanner, [*Some content maximizing properties of the regular simplex*, Pacific J. Math. 52 (1974), 611–616, p. 615, Section 2](https://msp.org/pjm/1974/52-2/pjm-v52-n2-p31-p.pdf#page=6), Conjecture 1 compares an arbitrary simplex and a regular simplex centered at the origin: equality of integrals of their shell contents from 0 to \(r_0\) should force the regular shell content at \(r_0\) to be no greater. The cap comparison here solves the full \(d=2\) case and exactly the indicated portion in higher dimensions; it does not claim all \(d\). Conjecture 2 on the same page fixes the common distance of all facet hyperplanes from the origin. Jin–Li–Tan–Wang, [arXiv:2612.06442v2, Cor. 4.5 and the sentence immediately after its proof](https://arxiv.org/pdf/2612.06442#page=11), prove Conjecture 2 in all dimensions via the congruent spherical cap theorem and explicitly distinguish Conjecture 1 as allowing the regular inradius to change. Their p. 2 identifies the packing/disjointness threshold, but does not give the equal-volume comparison with unequal competitor offsets. G. Fejes Tóth's [2013 Question 6](https://www.cas.mcmaster.ca/~deza/fic2013b.pdf#page=4) instead fixes *total* simplex volume, asks to maximize ball intersection in curved space, and explicitly records the planar fixed-total case as known. None of these are treated as overlap with the exact equal-intersection shell claim absent a further result. Targeted searches of the literal Tanner wording, unequal cap shell volume and planar polygon comparison did not locate the exact statements above; this is not a certification of priority.
