# The exact longest Delaunay edge in a smooth convex sampling body

**Scope and priority.** [Arkin–Fernández Anta–Mitchell–Mosteiro, *Probabilistic bounds on the length of a longest edge in Delaunay graphs of random points in d-dimensions*, Comput. Geom. 48 (2015), Table 2 and §4](https://dspace.networks.imdea.org/bitstream/handle/20.500.12761/1497/AFMM_CGTA.pdf?isAllowed=y&sequence=1#page=6) prove order bounds for the Euclidean \(d\)-ball with parametric probabilities, extending the earlier plane-boundary estimates of Kozma–Lotker–Sharir–Stupp. The old all-dimensional order treatment and its use of empty boundary caps are not new here. This result gives the sharp coefficient in probability and mean and its curvature dependence for every \(C^2_+\) convex body. The stationary whole-space window of [*Limit laws for longest edges in empty region graphs*, arXiv:2604.09248](https://arxiv.org/abs/2604.09248), with fixed regions determined by a pair, is a different regime. No claim concerns other norms, polytopal sampling regions, or second-order fluctuations.

Let \(K\subset\mathbb R^d\), \(d\ge2\), be a fixed convex body with \(C^2\) boundary and positive principal curvatures everywhere, and write \(V=|K|\). For \(n\) uniform independent sample points let \(L_n^D\) and \(L_n^H\) be the longest Euclidean edge lengths in their Delaunay graph and in their convex hull, respectively. If \(S_p\) is the positive curvature matrix of \(\partial K\) on the tangent plane at \(p\), define
\[
 b_K=2\left(\frac{(d-1)V}{\kappa_{d-1}}\right)^{1/(d+1)}
       \max_{p\in\partial K}
          \frac{(\det S_p)^{1/(2(d+1))}}{\sqrt{\lambda_{\min}(S_p)}},
 \qquad \delta_n=\left(\frac{\log n}{n}\right)^{1/(d+1)} ,
\]
where \(\kappa_j\) is the unit \(j\)-ball volume.

**Theorem.** Both \(L_n^D/\delta_n\) and \(L_n^H/\delta_n\) tend to \(b_K\) in probability and in mean. In particular for the unit-radius \(d\)-ball the coefficient is \(2((d-1)\kappa_d/\kappa_{d-1})^{1/(d+1)}\). More precisely, for every fixed \(R<\infty\), with probability tending to one the longest edges that admit an empty witnessing ball of radius at most \(R\) stay below \((b_K-\eta_R)\delta_n\) for some \(\eta_R>0\).

## 1. Localization of witnessing balls

Use signed inward coordinate \(z\) and tangent coordinate \(y\) at \(p\), so an ambient point is \(p+y-z\nu_p\), where \(\nu_p\) is the outer normal. Uniformly in \(p\), locally \(K\) is the region
\[
 z\ge g_p(y),\qquad g_p(y)=\tfrac12 y^TS_py+o(|y|^2).
 \tag{1}
\]
The graph neighborhoods and the remainder can be taken uniformly by compactness. There is also a global uniform bound \(z\ge c_K|x-p|^2\) for \(x\in K\): near \(p\) it follows from (1), positivity, and \(z\ge c|y|^2\), and away from \(p\) the supporting plane's slack is strictly positive by strict convexity and compactness. A fixed sufficiently small interior ball of radius \(\rho>0\) can be placed tangent at every \(p\). Indeed its nearer graph in these coordinates has \(z=\rho-\sqrt{\rho^2-|y|^2}\ge |y|^2/(2\rho)\), dominates \(g_p(y)\) for small uniform \(\rho\), and the whole ball remains inside the uniform local graph chart.

We will use the elementary rough event that every convex subset of \(K\) with empty interior of sample points has volume at most \(A_K\log n/n\), with failure \(O(n^{-B})\) for any prescribed fixed \(B\) if \(A_K\) is large enough. To prove this, a convex body of volume \(a\) contains a simplex of volume at least \(c_d a\) by using its John ellipsoid. In the fixed bounded region \(K\), each altitude of that simplex is at least \(c_{K,d}a\) by the facet area upper bound. Contract the simplex towards its barycenter by factor \(1/2\), and round its vertices to a grid of mesh \(n^{-2}\). For \(a\ge A_K\log n/n\) its rounded simplex remains inside the original one (the contracted vertices have distance at least \(c_{K,d}a\) from each original face), and its volume remains at least \(c'_d a\) by the bounded-coordinate determinant estimate. There are at most \(O_{K,d}(n^{2d(d+1)})\) grid simplices, and each eligible one inside \(K\) is empty with probability at most \(\exp(-nc'_d a/V)\). This proves the rough event.

An edge in the Delaunay graph has an open empty ball \(B(c,r)\) through its endpoints. Its intersection with \(K\) is convex and has empty interior of sample points. If \(c\in K\), this intersection has volume at least \(c_K\min(r,1)^d\), by contracting a fixed interior ball towards \(c\) by a suitable multiple of \(\min(r,1)\). Hence on the rough event such edge lengths are \(O((\log n/n)^{1/d})=o(\delta_n)\).

If \(c\notin K\), its nearest point \(p\in\partial K\) satisfies \(c=p+t\nu_p\), \(t>0\). Write \(h=r-t>0\) for penetration; \(h\le r\). Any witness endpoints on the sphere and in \(K\) lie in its spherical cap on the side \(z\ge0\), of angular radius \(\arccos(t/r)\le\pi/2\) as seen from \(c\). Their distance is therefore at most \(2\sqrt{r^2-t^2}\le2\sqrt{2rh}\). For \(r\le r_0\le \rho\), the portion with \(|y|\le\gamma\sqrt{rh}\) and \(h/2\le z\le3h/4\) lies in both balls, namely the witness ball and the tangent interior ball of \(K\), for sufficiently small absolute \(\gamma>0\). For the former its inward end is \(h-[r-\sqrt{r^2-|y|^2}]\ge3h/4\) and the other end is outside the supporting plane. For the latter its nearer graph is at most \(C|y|^2/\rho\le h/2\), and its farther end is at least \(\rho\). Thus the volume of the intersection is at least \(c_d r^{(d-1)/2}h^{(d+1)/2}\ge c'_d l^{d+1}/r\) for an edge of length \(l\). On the rough event all such edges have length at most \(C_K r_0^{1/(d+1)}\delta_n\).

Now fix \(r_0>0\) and consider \(c\notin K,\ r\ge r_0\). First \(h\to0\) uniformly on the rough event: for any fixed sufficiently small \(h_0>0\), if \(h\ge h_0\) one can put a fixed positive-volume core \(|y|\le c\sqrt{r_0h_0}\), \(h_0/2\le z\le3h_0/4\) in the two balls as above (shrink the tangent width further if \(r_0>\rho\)). This contradicts the rough bound for large \(n\). Likewise a core of this form at height \(h\) gives \(|K\cap B(c,r)|\ge c_{K,r_0}h^{(d+1)/2}\) and hence \(h=O_{K,r_0}(\delta_n^2)\). The global supporting slack shows that the lens is all within \(|y|\le C\sqrt h,\ 0\le z\le h\). There the witness ball imposes just the near-side upper constraint (its other side is outside \(K\)), and with \(\tau=1/r\) the lens is
\[
 g_p(y)\le z\le h-\bigl(r-\sqrt{r^2-|y|^2}\bigr).
\]
Uniformly for \(0\le\tau\le1/r_0\), the square-root correction is \(\tfrac12\tau |y|^2+O_{r_0}(|y|^4)\). Scaling \(y/\sqrt h,z/h\) and sandwiching the vertical constraints using (1) gives
\[
 |K\cap B(c,r)|=(1+o(1))\frac{\gamma_d h^{(d+1)/2}}{\sqrt{\det(S_p+\tau I)}} ,
 \qquad
 l\le(1+o(1))\,2\sqrt{\frac{2h}{\lambda_{\min}(S_p+\tau I)}} ,
 \tag{2}
\]
with \(\gamma_d=2^{(d+1)/2}\kappa_{d-1}/(d+1)\), uniformly as \(h\to0\). The volume constant is the integral of the positive height \(1-\tfrac12 y^T(S_p+\tau I)y\); for the diameter, both projected sites lie in its limiting ellipsoidal base and their vertical difference is \(O(h)\). In particular all these lengths are \(O_{K,r_0}(\delta_n)\) on the rough event.

## 2. Sharp empty-lens volume and the upper bound

Set \(\beta=(d-1)/(d+1)\). For fixed \(r_0\) and each fixed \(\xi>0\), with probability tending to one every empty lens from the \(r\ge r_0\) outside-center case has volume at most
\[
 (\beta+\xi)V\log n/n.                                                           \tag{3}
\]
Here the orientation entropy costs only a mesh of the boundary, not a mesh of all ball centers. On the rough event it suffices to treat the class \(b\delta_n^2\le h\le C\delta_n^2\) for fixed \(b,C>0\): the lower constraint follows by (2) if the asserted volume bound fails, and the upper was proved above. Mesh \(p\) on \(\partial K\) at spacing \(\eta\delta_n\), \(h/\delta_n^2\) at fixed spacing \(\eta\), and \(\tau\in[0,1/r_0]\) at spacing \(\eta\), where small fixed \(\eta>0\) is chosen below. There are \(O_{K,r_0,\eta}(\delta_n^{-(d-1)})=n^{\beta+o(1)}\) such parameter triples.

For clarity, fix a grid triple \(p',H',\tau'\), with \(H'\) parameterizing scaled height. In its tangent-inward frame take the physical copy, scaled by \(\delta_n\) tangentially and \(\delta_n^2\) normally, of
\[
 \tfrac12 Y^TS_{p'}Y+C_1\eta\le Z
 \le H'-\tfrac12\tau'|Y|^2-C_1\eta.
 \tag{4}
\]
These bounded regions are inner approximants to every represented lens, for sufficiently large fixed \(C_1\). Indeed in the normalized coordinates of \(p\), tangential coordinates change by \(O(\eta)\) and normal coordinates by \(O(\eta)\) on the bounded scaled region. The latter uses \(|\nu_p-\nu_{p'}|=O(\eta\delta_n)\) and \(|(p'-p)\cdot\nu_p|=O(\eta^2\delta_n^2)\); compare the normal projection of the tangential displacement and of the frame origin separately. One can regard \(S_p\) as a symmetric matrix in ambient space, zero on \(\nu_p\), and use uniform continuity to compare quadratic terms with \(S_{p'}\). The exact graphs in (1) and the sphere graph have uniformly \(o(1)\) errors in these scaled coordinates. Thus the fixed slack in (4) makes it lie inside the represented lens. Its volume ratio to that lens is at least \(1-O_{K,r_0,b}(\eta)-o(1)\), either by integrating the quadratic height in (4) or by (2). Keep only candidate regions contained in \(K\) with volume at least \((\beta+\xi/2)V\log n/n\), choosing \(\eta\) so any lens violating (3) contains one. For each such candidate the void probability is at most \(e^{-(\beta+\xi/2)\log n}\). The union bound over the mesh proves (3).

Combining (2) and (3) bounds the scaled length, in this radius range, by
\[
 (1+o(1))\,2\sqrt2\left(\frac{(\beta+\xi)V}{\gamma_d}\right)^{1/(d+1)}
    \frac{(\det(S_p+\tau I))^{1/(2(d+1))}}{\sqrt{\lambda_{\min}(S_p+\tau I)}}.
\]
At fixed \(p\) the last ratio strictly decreases with \(\tau\): its logarithmic derivative is at most
\((d-1)/(2(d+1)(\lambda_{\min}(S_p)+\tau))-1/(2(\lambda_{\min}(S_p)+\tau))<0\).
Thus the maximum is attained in the flat limit \(\tau=0\). Let \(\xi\downarrow0\) and take \(r_0\) small enough so that the discarded small-radius contribution does not affect the upper coefficient. With the stated \(\beta,\gamma_d\) the coefficient simplifies to \(b_K\). If a fixed finite upper radius \(R\) is imposed then \(\tau\ge1/R\) in the remaining range, giving a strictly smaller coefficient by compactness; for \(r\le r_0\) use the already uniform small-radius bound. This proves the announced fixed-radius gap. The rough event can be imposed with \(O(n^{-B})\) failure for \(B>1\), and \(L_n^D\le\operatorname{diam}K\) there. On the rough event all the scaled lengths are uniformly bounded as shown above, giving uniform integrability for the mean.

## 3. Long hull facets attain the coefficient

Let \(p_0\) maximize the displayed curvature ratio in \(b_K\). In a small patch about \(p_0\) take a continuously differentiable unit tangent direction \(e(p)\) agreeing at \(p_0\) with a smallest-curvature direction (one can project and renormalize a fixed vector). Fix \(\beta'<\beta\) positive and put
\[
 h=\left(\frac{\beta' V\sqrt{\det S_{p_0}}}{\gamma_d}\right)^{2/(d+1)}\delta_n^2.
\]
First take a patch so small that all its cap volumes of height \(h\) are \((\beta'+o_{\rm patch}(1)+o_n(1))V\log n/n\), by (2) with \(\tau=0\). Fix a small rim margin \(\eta>0\). At each test \(p\) specify \(d\) points of the tangent plane \(z=h\), whose tangential locations are \(\sqrt h\,Y_i\). Take
\(Y_1,Y_2=\pm(1-\eta)\sqrt{2/(e(p)^TS_pe(p))}\,e(p)\).
Take the other \(d-2\) tangential locations at small fixed positive multiples of the remaining frame directions, so all \(d\) sites form a uniformly nondegenerate affine frame and lie strictly inside the model rim \(Y^TS_pY<2\). Around each take a box of tangent width \(\epsilon\sqrt h\) and normal width \(\epsilon h\), with a fixed sufficiently small \(\epsilon\ll\eta\). The boxes are in \(K\) by (1).

For any choices of one point per box, their hyperplane has form \(z=h+a+v\cdot y\), with \(|a|\le C\epsilon h,\ |v|\le C\epsilon\sqrt h\), by invertibility of the scaled affine frame. Its exterior in \(K\) is contained in the horizontal cap of height \((1+C'\epsilon)h\): the supporting slack inequality first gives \(|y|=O(\sqrt h)\) whenever \(z\le h+a+v\cdot y\) in \(K\), then the stated height bound. Require one point in every box and none else in that larger cap. It follows that the selected hyperplane is a hull facet with those \(d\) vertices. The pair from the first two boxes is an edge of that simplex facet, of length at least
\[
 2(1-\eta)\sqrt{2h/(e(p)^TS_pe(p))}-O(\epsilon\sqrt h).
 \tag{5}
\]
Every such hull edge is Delaunay: a sphere through the \(d\) facet sites with center far along the outward normal from their circumcenter in the facet plane excludes each of the finitely many remaining sites, since they strictly lie on the inward side.

Take the patch and \(\epsilon\) small enough that the larger void cap has volume at most \(\beta'' V\log n/n\) for a fixed \(\beta''<\beta\). The whole larger cap lies within \(O(\sqrt h)\) of \(p\) by the global supporting slack inequality, so one can select \(T\asymp h^{-(d-1)/2}=n^{\beta+o(1)}\) test points with pairwise disjoint caps, by ordinary surface packing. Run a uniform space-time Poisson process with cutoffs \(n_\pm=n(1\pm n^{-1/4})\): each required box has one arrival by \(n_-\), exactly one by \(n_+\), and no other site in the larger cap arrives by \(n_+\). The success probabilities are at least \(n^{-\beta''+o(1)}\), since each box has mean comparable to \(\log n\); trials are independent by spatial disjointness. A success exists with probability tending to one, and so does \(N_{n_-}\le n\le N_{n_+}\). The first \(n\) arrivals have the fixed \(n\)-point independent law and retain the successful facet. Equation (5), followed by \(\beta'\uparrow\beta\) and reducing the patch and rim margin, gives the lower coefficient \(b_K\) for the hull, hence also for the Delaunay graph. This finishes the probability and mean limits.
