# An economic covering theorem for ball caps with strict radius slack

Research draft, 19 December 2026. A full fixed-radius covering theorem in Fodor's strict regime, without smoothness, and a sharp failure at the critical radius.

[Ferenc Fodor, *Random ball-polytopes in smooth convex bodies*, arXiv:1906.11480 (2019), pp. 4–5](https://arxiv.org/pdf/1906.11480#page=5) asks for the ball-convex analogue of the Economic Cap Covering Theorem, in the discussion of his Theorem 1.2 for bodies sliding freely in radius \(R<r\). His ball caps are \(K\setminus\operatorname{int}B(z,r)\), see §3, p. 8. We use exactly these caps. The strong covering form means every small cap is contained in a single master cap, and not merely that the wet region is covered by their union. This is the form of the classical [Bárány–Larman economic cap covering, as in Bárány–Reitzner (2010), Theorem 3.2](https://www.renyi.hu/~barany/cikkek/121.pdf#page=5). The strict- and critical-radius conclusions below concern that same form. No interior rolling ball or regularity of \(\partial K\) is assumed in the strict theorem.

**Theorem.** Let \(d\ge2\), let \(K\subset\mathbb R^d\) be a convex body that slides freely in a ball of radius \(0<R<r\), and let \(W_r(t)\) be the union of its \(r\)-caps of volume at most \(t\), with \(w_r(t)=|W_r(t)|\). For \(0<t\le c_{d,R/r}|K|\), there are \(r\)-caps \(D_1,\ldots,D_N\) and pairwise disjoint convex cores \(Q_1,\ldots,Q_N\) such that
\[
 Q_i\subset D_i\cap W_r(t),\qquad |Q_i|\ge a_{d,R/r}\,t,\qquad
 |D_i|\le b_{d,R/r}\,t .
\]
Every \(r\)-cap of volume at most \(t\) is contained in a \(D_i\). In particular \(N\asymp_{d,R/r} w_r(t)/t\). If the classical cores are chosen disjoint only up to null boundaries, taking their interiors gives genuinely disjoint convex cores of the same volume.

At \(K=B^d\), \(r=R=1\), the wet volume instead satisfies \(w_1(t)\asymp_d t\), while for **every** fixed \(b>1\), the minimum number of 1-caps of volume at most \(bt\) that contain individually all positive-volume 1-caps of volume at most \(t\) is \(\asymp_{d,b}t^{-(d-1)}\) as \(t\downarrow0\). Thus a strong economic theorem is false without radius slack even for the unit ball. The obstruction uses positive-volume caps and does not rely on any zero-volume convention.

## 1. Two-way comparison of ball and ordinary caps

For unit \(u\) write \(x=x_K(u)\) for the support point and \(E(u,h)=\{y\in K:u\cdot(x-y)\le h\}\). The sliding hypothesis says that for each boundary point \(Ru\) of \(B(0,R)\), a translate of \(K\) lies in \(B(0,R)\) and contains \(Ru\). Since the supporting plane of this ball at \(Ru\) touches it at exactly one point, the support face of \(K\) at \(u\) is a singleton \(x\), and
\[
 K\subset B(x-Ru,R),\qquad |y-x|^2\le2R\, u\cdot(x-y)\quad(y\in K).
 \tag{1}
\]
Conversely this tangent-ball property for every \(u\) implies sliding freely.

For a nonempty \(r\)-cap with center \(z\), choose a farthest \(x\in K\) from \(z\), write \(|x-z|=r+a\), \(a\ge0\), and set \(u=(x-z)/(r+a)\). The enclosing ball \(B(z,r+a)\) shows \(x=x_K(u)\), so (1) holds. Let
\[
 h(a)=\frac{(r+a)^2-r^2}{2(r+a)},\qquad A=\frac{r}{r-R}.
\]
Putting \(q=u\cdot(x-y)\), we have the exact cut expression
\[
 |y-z|^2-r^2=(r+a)^2-r^2-2(r+a)q+|y-x|^2 .
\]
The lower bound \(|y-x|^2\ge0\) and upper bound (1) give
\[
 E(u,h(a))\subset K\setminus\operatorname{int}B(z,r)
                \subset E(u,A h(a)).
 \tag{2}
\]
This includes \(a=0\) (both ordinary caps then reduce to the support point). Moreover \(h(a)\) increases continuously from zero to infinity. Thus for **every** ordinary cap \(E(u,H_0)\), choose the unique \(a\ge0\) solving \(h(a)=H_0\) and use the center \(z=x-(r+a)u\); (2) follows directly from (1) at this center. The new ball cap contains \(E(u,H_0)\) and is contained in \(E(u,A H_0)\).

The classical volume scaling \( |E(u,\lambda h)|\le \lambda^d |E(u,h)|\) for \(\lambda\ge1\) follows by contracting about \(x\) by \(1/\lambda\). Consequently an \(r\)-cap of volume \(\le t\) is contained in an ordinary cap of volume \(\le A^d t\), and each ordinary cap of volume \(\le t/A^d\) is contained in an \(r\)-cap of volume \(\le t\). In particular
\[
  W_{\rm lin}(t/A^d)\subset W_r(t)\subset W_{\rm lin}(A^d t).
 \tag{3}
\]

## 2. Retaining disjoint cores at the smaller scale

Apply ordinary economic cap covering at \(s=t/A^d\). It provides ordinary masters \(E_i\) with volumes \(\le C_ds\) and disjoint convex cores \(Q_i\subset E_i\cap W_{\rm lin}(s)\) with volumes \(\ge c_ds\), and every ordinary cap of volume \(\le s\) is contained in one \(E_i\). We keep exactly these cores; by (3) they are already inside the true \(W_r(t)\).

Let \(E=E(u,h_2)\) be any ordinary cap of volume \(\le A^d t=A^{2d}s\). If its volume is at most \(s\), use its assigned master directly. Otherwise choose the concentric-depth subcap \(E_0=E(u,h_1)\) of volume \(s\), contained in some \(E_i\). We claim \(h_2/h_1\le 1+2^{d-1}A^{2d}\) for small enough \(t/|K|\). To see this, write \(H\) for the full width of \(K\) in direction \(u\). A homothetic copy of \((h_2/H)K\) based at \(x_K(u)\) lies in \(E\) if \(h_2\le H\), so \(|E|<2^{-d}|K|\) ensures \(h_2<H/2\). The \((d-1)\)-section area \(f(v)\) at depth \(v\) has \(f^{1/(d-1)}\) concave by Brunn–Minkowski. For \(0\le w\le h_1\le v\le h_2\), interpolation with the last slice at \(H\) gives
\[
 f(v)\ge \left(\frac{H-v}{H-w}\right)^{d-1} f(w)\ge 2^{1-d}f(w).
\]
Average on \(w\in[0,h_1]\), then integrate on \(v\in[h_1,h_2]\): \(|E|/s\ge 1+2^{1-d}(h_2/h_1-1)\). This proves the claimed width bound.

Writing \(\lambda=h_2/h_1\), convexity gives \(E\subset x+\lambda(E_0-x)\). If \(E_i=E(v_i,k_i)\), the points of \(E_0\) and \(x\) have deficits in \([0,k_i]\) in direction \(v_i\). By affinity, enlarging \(E_i\)'s width by \(\lambda\) captures every point of \(E\), since the coefficient \(1-\lambda\) on the nonnegative deficit of \(x\) can be dropped. Set \(L=1+2^{d-1}A^{2d}\). All ordinary caps of volume \(\le A^d t\) are therefore contained in one of \(E(v_i,Lk_i)\). Replace each enlarged ordinary master by a ball cap \(D_i\) containing it, via (2). The ball cap lies in \(E(v_i,ALk_i)\), so its volume is at most \((AL)^d C_d s\). Now all \(r\)-caps of volume \(\le t\) are individually covered by (2), and the cores satisfy the announced bounds. Summing the disjoint core volumes and using that the masters cover \(W_r(t)\) gives the two estimates on \(N\).

## 3. Sharp obstruction for the critical Euclidean ball

For \(s>0\), write \(C(s,u)=B^d\setminus\operatorname{int}B(su,1)\). Its volume \(V(s)\) is independent of \(u\). The individual-cap equivalent is already in [Fodor, (5.1)](https://arxiv.org/pdf/1906.11480#page=11); by slicing parallel to \(u\),
\[
 V(s)=\int_{|y'|\le1}\min\{s,2\sqrt{1-|y'|^2}\}\,dy'
          \sim \kappa_{d-1}s .
\]
For small \(t\), let \(V(s)=t\). The union of the caps of shift at most \(s\) is exactly the outer layer \(1-s\le |y|\le1\), since the farthest center of norm at most \(s\) is opposite \(y\). Thus \(w_1(t)\asymp s\).

On \(S^{d-1}\), \(C(s,u)\) is the cap of angular radius \(\alpha(s)=\pi/2+\arcsin(s/2)\) centered at \(-u\), by the inequality \(y\cdot u\le s/2\). If a positive-volume master \(C(s',v)\) contains it and \(V(s')\le b t\), then \(s'\lesssim_b s\), and their angular center distance is at most \(\alpha(s')-\alpha(s)\lesssim_b s\). Indeed the greatest spherical distance from \(-v\) of a point in the first cap is \(\min\{\pi,\angle(u,v)+\alpha(s)\}\), by the great circle through the centers (with the coincident or opposite cases immediate). Therefore one master can cover only a set of directions \(u\) of spherical measure \(O_{d,b}(s^{d-1})\). Covering the entire sphere requires \(\gtrsim_{d,b}s^{-(d-1)}\) masters.

For a matching construction choose \(\lambda=(1+b)/2>1\), \(s'=\lambda s\), so \(V(s')\le bt\) for small \(t\). Take a Euclidean-net of axes \(v\) on the sphere of mesh \((s'-s)/2\), with \(O_{d,b}(s^{-(d-1)})\) points. For \(0<a\le s\) and \(y\in C(a,u)\), one has
\[
 y\cdot u\le F(a,|y|),\qquad
 F(a,\rho)=\frac a2-\frac{1-\rho^2}{2a}\quad(0\le\rho\le1).
\]
The function \(F\) increases in \(a\), with \(F(s',\rho)-F(s,\rho)\ge(s'-s)/2\). Thus \(y\cdot v\le y\cdot u+\|u-v\|\le F(s',|y|)\) for the net point near \(u\). This gives \(C(a,u)\subset C(s',v)\) and completes the upper bound. The shift-zero cap in the closed-cap convention is the whole boundary of \(B^d\), of zero volume; it is irrelevant to the claimed sharp count for positive caps and only makes the fully literal strong inclusion harder at the critical radius.