# The exact two-gate switch and sharp deterioration of unrestricted Gehring–Hayman comparison

Proof draft, 18 December 2026; independently checked by a second internal reader. For small \(\varepsilon>0\), remove the horizontal diameter from the unit disk except for the two open intervals
\[
 I_\varepsilon=(-\varepsilon,\varepsilon),\qquad J=(1/3,1/2),
\]
and call the remaining domain \(G_\varepsilon\). This is bounded and doubly connected. Let \(\mathrm{GH}(G_\varepsilon)\) be the least comparison constant between the Euclidean length of **each globally shortest Poincaré geodesic** and the Euclidean length of any rectifiable competitor with the same endpoints. The competitor may be in a different fixed-endpoint homotopy class.

**Theorem.** For all sufficiently small \(\varepsilon>0\), there is an explicit \(r_\varepsilon\in(0,1)\) such that, for the endpoints \(-ir,ir\), every shortest hyperbolic geodesic crosses \(I_\varepsilon\) for \(0<r<r_\varepsilon\) and \(J\) for \(r_\varepsilon<r<1\). At \(r=r_\varepsilon\) there are exactly two shortest geodesics, one through each gate. The critical point satisfies
\[
  r_\varepsilon\sim \sqrt{12/5}\,\sqrt\varepsilon .
\]
Moreover
\[
  \boxed{\mathrm{GH}(G_\varepsilon)\asymp \varepsilon^{-1/2}}
\]
with absolute comparison constants for this family. The boundaries are uniformly perfect with a common constant.

This is a sharp deterioration result in an explicit elementary family for [Herron's Pondicherry (2006) problem 2(b), printed p. 273](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=1). It is not a claim that any individual \(G_\varepsilon\) has infinite comparison constant. The known uniformly-perfect-covering result [Pommerenke–Rohde, §2](https://doi.org/10.1007/978-1-4612-0605-7_17) compares same-lift paths, and thus does not give these cross-homotopy transition or deterioration laws. The theorem below does not use that covering-space estimate. The globally minimizing convention matters: arbitrary winding geodesics within separately fixed classes would be a different problem.

## 1. Rectangle and global choice of gate

The map
\[
 g(z)=\left(\frac{1+z}{1-z}\right)^2
\]
takes the upper half-disk conformally onto the upper half-plane: before squaring, the range is the first quadrant. The four endpoints of the gates on the real line go in increasing order to
\[
 A=g(-\varepsilon),\quad B=g(\varepsilon),\quad C=g(1/3)=4,\quad D=g(1/2)=9.
\]
Use the Schwarz–Christoffel rectangle \(0<u<L,\ 0<v<H\) with derivative \(((w-A)(w-B)(w-C)(w-D))^{-1/2}\), choosing the phase positive on \(B<w<C\) and the additive constant zero at \(B\). Its vertices are \(A\mapsto iH,\ B\mapsto0,\ C\mapsto L,\ D\mapsto L+iH\). Write \(u_\varepsilon(z)\) for the real coordinate of the rectangular image of an upper half-disk point \(z\). Thus the gates are the vertical sides \(u=0\) and \(u=L\).

Doubling across those two open sides is the cylinder \(\{0<v<H\}/(w\sim w+2L)\), conformally identified with the actual \(G_\varepsilon\) by Schwarz reflection on the gates. In particular its universal cover is the horizontal strip, whose curvature-minus-one metric is pulled back from the upper half-plane by \(w\mapsto \exp(\pi w/H)\). For upper and lower endpoints with upper-reflected rectangular coordinates \(u_1+iv_1,u_2+iv_2\), respectively, we compare lifts with horizontal separations \(|u_1+u_2-2kL|\), \(k\in\mathbb Z\), and the same heights \(v_1,v_2\). In the half-plane distance formula the only varying term is \(\cosh(\pi(u_1+u_2-2kL)/H)\), so minimizing means choosing the least absolute separation. It follows that the small gate is chosen for \(u_1+u_2<L\), the distant gate for \(u_1+u_2>L\), and both classes tie for equality. The corresponding strip geodesic is strictly monotone in its horizontal coordinate (horizontal translation invariance gives a constant signed horizontal momentum; a nonzero total horizontal displacement makes its sign strict). It therefore crosses exactly the indicated gate, once. At a tie the two distinct lifts give two and only two shortest geodesics.

## 2. Exact symmetric switch

For symmetric endpoints \(ir,-ir\), the two reflected coordinates are equal. The geometric transition is the rectangular reflection line \(u=L/2\). Conjugating this rectangle reflection by the map from the upper half-plane gives its anti-holomorphic automorphism fixing a circle perpendicular to the real line, and swapping \(A\) with \(D\) and \(B\) with \(C\). In the small-\(\varepsilon\) range its expression is \((q\overline w+\beta)/(\overline w-q)\). Indeed an involution swapping \(A,D\) and \(B,C\) has trace-zero real coefficient matrix up to scale; the denominator coefficient is nonzero since \(A+D\ne B+C\). The two interchange conditions give
\[
 q=\frac{DA-CB}{D+A-C-B},\qquad
 \beta=DA-q(D+A).
\]
Its fixed circle has center \(q\) and squared radius \(R^2=q^2+\beta=(q-D)(q-A)\). The small-gate side is the interior of that circle intersected with the upper half-plane; the interval \((A,B)\) lies inside it for small \(\varepsilon\), as is also evident from the expansions below.

Now \(g(ir)=e^{4i\arctan r}\). Since \(q>0\) for sufficiently small \(\varepsilon\), the distance from this point to \(q\) is strictly increasing in \(0<r<1\). Consequently the exact switch is
\[
 r_\varepsilon=\tan\!\left[\frac14\arccos\!\left(\frac{1+q^2-R^2}{2q}\right)\right].
 \tag{1}
\]
For \(m=(A+B)/2,\ h=(B-A)/2\), one has \(h=4\varepsilon+O(\varepsilon^3)\), \(m=1+O(h^2)\), and
\[
 q=\frac{5m-13h}{5-2h}
   =1-\frac{11}{5}h+O(h^2),\qquad
 R^2=\frac{48}{5}h+O(h^2).
\]
In particular the reflection circle contains \(1\) and not \(-1\), so (1) lies in \((0,1)\). Inserting \(\cos(4\arctan r)=1-8r^2+O(r^4)\) gives \(r_\varepsilon^2\sim (12/5)\varepsilon\). For any fixed \(c>\sqrt{12/5}\), the pair at \(r=c\sqrt\varepsilon\) has the vertical comparator of length \(2r\), but the hyperbolic geodesic crosses \(J\) and has Euclidean length at least \(2/3\). This proves the lower bound on \(\mathrm{GH}\).

## 3. Uniform length control on either side

We use [Buckley–Herron, JEMS 2020, Thm. A](https://arxiv.org/pdf/1704.07193#page=2): every Poincaré geodesic of a plane domain is a quasihyperbolic quasi-geodesic with a universal multiplicative constant, as are its subarcs. For any simply connected proper planar domain \(V\), a quasihyperbolic \(K\)-quasi-geodesic has Euclidean length at most a constant depending only on \(K\) times the length of **any** rectifiable competitor in \(V\). For clarity, Koebe compares the two metric densities, so the quasi-geodesic is also a hyperbolic quasi-geodesic. Use [the Morse lemma, Bridson–Haefliger III.H.1.7](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=424) in the disk. Along a unit-length covering of the true hyperbolic geodesic, a fixed radius tracking ball can be assigned at most a bounded hyperbolic length of the quasi-geodesic: its earliest and latest visits have bounded hyperbolic distance, and the subarc length is at most \(K'\) times that distance. The density is comparable within each tracking ball by Koebe, so the Euclidean length summed over these balls is bounded by a constant times the true geodesic's Euclidean length. For a true geodesic of hyperbolic length less than one, compare both in a single fixed-radius ball, using the multiplicative subarc length bound. Finally apply the classical simply connected Gehring–Hayman theorem, e.g. [Pommerenke–Rohde, Thm. 1.1](https://page-one.springer.com/pdf/preview/10.1007/978-1-4612-0605-7_17#page=1).

Let \(E=[-1,1]\setminus(I_\varepsilon\cup J)\). The upper-side auxiliary domain
\[
 V^+=\{x+iy\in\mathbb D:y>-\operatorname{dist}(x,E)\}
\]
is contained in \(G_\varepsilon\), is simply connected by its vertical-interval description, and contains every point of \(G_\varepsilon\) on or above the real line. For such a point, its distance to the epigraph boundary graph is at least \((y+\operatorname{dist}(x,E))/\sqrt2\), since the graph is 1-Lipschitz. This implies \(\delta_{V^+}\ge\delta_{G_\varepsilon}/\sqrt2\) on that side, using also the common outer circle. Thus a one-sided hyperbolic geodesic segment of \(G_\varepsilon\) is quasihyperbolically quasi-geodesic in \(V^+\): its length density there changes by at most \(\sqrt2\) and \(k_{G_\varepsilon}\le k_{V^+}\). Two endpoints of this segment can be joined in \(V^+\) by paths tending in length to their Euclidean chord, by translating the straight segment upward slightly and connecting its ends. The same estimate holds below by symmetry.

For same-side endpoints every shortest hyperbolic geodesic lies in their closed half-plane. Folding any excursion to the other side would preserve hyperbolic length and create an interior corner at a transverse crossing. A shortest geodesic cannot have such a corner; a nonreal geodesic cannot hit the real axis tangentially in the domain because reflection makes the real axis itself geodesic locally. When both endpoints are real, the same argument puts the shortest path in one of the closed half-planes (which may depend on its choice). For opposite open half-plane endpoints §1 gives exactly one crossing. We have therefore proved that same-side paths are controlled by an absolute constant times the endpoint chord, and that the length of *every* shortest path here is bounded by one absolute constant, uniformly in \(\varepsilon\). In particular competitors of Euclidean length at least a fixed positive multiple of \(\sqrt\varepsilon\) give the desired upper comparison.

## 4. Short competitors choose the same gate and are comparable

It remains to consider opposite-side endpoints joined by \(\sigma\) with \(\ell(\sigma)<\delta\sqrt\varepsilon\), for a fixed sufficiently small \(\delta>0\). Choose a real crossing \(s\) of \(\sigma\); both endpoints are within \(\delta\sqrt\varepsilon\) of it. When \(s\in I_\varepsilon\), the upper-reflected images under \(g\) are therefore inside the reflection circle from §2 if \(\delta\) is small enough: its center is \(1+O(\varepsilon)\), its radius is asymptotic to \(\sqrt{(192/5)\varepsilon}\), and \(g\) is Lipschitz near zero. Thus \(u_1,u_2<L/2\), so the chosen gate is also \(I_\varepsilon\). Along each lifted half of the minimizing curve the real coordinate stays between its endpoint value and zero. Its upper-reflected physical points are contained in the small reflection disk in the \(g\)-plane; in particular all are a fixed positive distance from \(J\), uniformly for small \(\varepsilon\).

When \(s\in J\), both upper-reflected \(g\)-images are in a fixed small neighborhood of \([C,D]\), where \(u_\varepsilon\ge L-M\) for one fixed \(M\). This follows by bounded integration of the Schwarz–Christoffel derivative there: the factors at \(A,B\) stay bounded away from zero, and the fixed corner singularities at \(C,D\) have order \(1/2\). The width tends to infinity. Thus \(u_1+u_2>L\), the chosen gate is \(J\), and the upper-reflected curve stays \(u_\varepsilon\ge L-M\).

Here are explicit bounds ensuring in this second case that the path stays uniformly distant from \(I_\varepsilon\). Set \(b_\varepsilon=((C-m)(D-m))^{-1/2}\), and in a small fixed disk about \(1\) use the analytic factor \(a(w)=((C-w)(D-w))^{-1/2}\). The real rectangle width obeys
\[
 L=\int_B^C \frac{a(t)}{\sqrt{(t-m)^2-h^2}}\,dt
    = b_\varepsilon\log(1/h)+O(1).
\]
Indeed the constant part integrates to \(b_\varepsilon\operatorname{arcosh}((C-m)/h)\). Near \(m\) the difference \(a(t)-a(m)\) is \(O(t-m)\), which gives a uniformly bounded integral; near \(C\) the square-root singularity is integrable. In the upper half of that small fixed disk, put \(S(w)=\sqrt{(w-m)^2-h^2}\), with its branch positive right of \(B\). Write \(a(w)-a(m)=(w-m)\tilde a(w)\). Integration by parts using \(S'=(w-m)/S\), \(S(B)=0\), shows that the real primitive from \(B\) is
\[
 b_\varepsilon\,\Re\operatorname{arcosh}((w-m)/h)+O(|w-m|+h).
\]
The error is uniform, since along the straight integration segment \(|S|\le |w-m|+O(h)\), and \(\tilde a,\tilde a'\) are bounded. The real arcosh part is at most \(\log(1+2|w-m|/h)\). As a result, on upper points \(z\) of sufficiently small fixed magnitude \(d>0\), one has \(L-u_\varepsilon(z)\ge b_\varepsilon\log(1/(C_1d+C_1h))-C_2>M+1\). This excludes a fixed neighborhood of \(I_\varepsilon\) from the path when \(J\) is chosen.

In either case, delete the **other** gate from \(G_\varepsilon\) to make a simply connected domain \(V\) containing the shortest geodesic. This deletion changes distance to the boundary by at most a fixed multiplicative factor on the geodesic, since it stays a uniform positive distance from the deleted interval and \(\delta_{G_\varepsilon}\le1\). Also \(k_{G_\varepsilon}\le k_V\). The geodesic is then a quasihyperbolic quasi-geodesic in \(V\) with a uniform parameter. The two straight legs via the originally chosen \(s\) belong to \(V\) and have total length at most \(\ell(\sigma)\). Applying the simply connected comparison in §3 proves a uniform bound for these short competitors. This completes the order estimate.

Finally \(\partial G_\varepsilon\) has two connected components, the outer circle with the two adjoining slit segments and the central slit \([\varepsilon,1/3]\); each has diameter bounded below uniformly. For small scales about a point on either continuum its distance function takes the entire interval from zero through that lower bound's half, and for larger scales the same positive radius suffices because the configurations are uniformly bounded. This proves the asserted common uniform-perfectness constant.

**Priority scope.** The elliptic Schwarz–Christoffel rectangle and half-plane/annulus metrics are standard ingredients, not new. Finite-connectivity existence of a domain-dependent GH constant also follows from the known quasi-geodesic and hyperbolicity transfers, and is not claimed. The result is the explicit transition and optimal asymptotic order of deterioration for this two-gate family. Targeted searches for doubly connected Gehring–Hayman constants, Denjoy gap-routing, and annular slit degeneration did not locate those precise statements.
