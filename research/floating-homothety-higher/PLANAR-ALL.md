# Every centrally symmetric planar body homothetic to one of its floating bodies is an ellipse

Research draft. Proposed proof, pending independent review.

## 1. Theorem

For a convex body \(K\subset\mathbb R^2\) and \(0<\delta<|K|/2\), let \(K_\delta\) be the intersection of all closed halfplanes omitting area at most \(\delta\) of \(K\). Thus \(\delta\) is an absolute area; the relative density is \(\delta/|K|\).

**Theorem.** Let \(K\) be centrally symmetric. If \(K_\delta\) is homothetic to \(K\) for a single such \(\delta\), then \(K\) is an ellipse. Conversely, ellipses have this property for every such \(\delta\).

This is the symmetric planar case of the problem of [Schütt and Werner (1994)](https://doi.org/10.1007/BF01264033). No proximity to an ellipse, smoothness or extra condition on the relative density is imposed. [Werner and Ye, Theorem 2](https://arxiv.org/pdf/0911.0642) obtain rigidity for a sufficiently small cut depending on the body. [Alfonseca, Nazarov, Ryabogin, Stancu and Yaskin, Theorem 1.1](https://inmabb.criba.edu.ar/revuma/pdf/v69n1/v69n1a07.pdf#page=2) give symmetric planar rigidity in a neighborhood of the disk for any fixed compact interval of densities in \((0,1/2)\); their Theorem 1.2 gives nonsymmetric planar counterexamples. The present argument is independent of perturbative and limiting-density results. [Ayala-Figueroa, Guerrero-Zarazua, Jerónimo-Castro and Jimenez-Lopez (2026)](https://link.springer.com/article/10.1007/s40879-026-00923-3) prove rigidity for smooth planar bodies when the floating body is a translate of the reflected half-scale copy; this includes the scale \(c=1/2\) in the centrally symmetric smooth case. [Fish, Ryabogin, Sun and Yaskin, Theorem 5.2](https://arxiv.org/html/2610.10229v1#S5) do not require symmetry but require centered homothety for an open interval of cut volumes. [Stancu's 2025 conference abstract](https://www.math.u-szeged.hu/convexity2025/abstracts/Stancu_convexity25.pdf) announces a partial planar result on the curve of flotation; the detailed published hypotheses are given in the theorem cited above.

Translate the center of symmetry to zero. Then \(K=-K\), and \(K_\delta\) is also symmetric about zero and contains a neighborhood of zero. Hence the homothety condition is
\[
                             K_\delta=cK,\qquad 0<c<1.             \tag{1}
\]
We use arbitrary invertible linear changes of coordinates; these preserve (1) on multiplying \(\delta\) by the absolute determinant. The converse follows from this equivariance and rotation invariance for the disk.

The proof chooses an extremal shear in a moving family of slicing directions. Wherever the vertically reflected bodies coincide on an open pair of arcs, a common shear derivative forces those arcs onto centered circles in one fixed affine frame. Comparing equal cap areas propagates such an arc to a strictly longer one unless it fills a quadrant.

## 2. Sharp cuts and regularity

We use that \(K\) is strictly convex and \(\partial K\) is \(C^1\) under (1); see [Werner and Ye, Lemmas 1–2](https://arxiv.org/pdf/0911.0642#page=4). We include a planar argument which also proves the precise chord statement used below:

*For each supporting line of \(K\) at \(z\), the parallel line through \(cz\) cuts a cap of area \(\delta\) on that side. The midpoint of its chord is \(cz\).*

For a nonzero linear functional the threshold cutting area \(\delta\) on the high side is positive, unique, continuous in the functional, even and positively homogeneous. In a chart of functionals \(Y+aX\), let \(g(a)\) be this threshold and \(X_-(a),X_+(a)\) the endpoints in \(X\)-coordinates of the chord \(Y+aX=g(a)\), ordered increasingly. Then
\[
                         g'(a)=(X_-(a)+X_+(a))/2 .                \tag{2}
\]
In fact, by vertical slices the derivatives of the cap area at line \(Y+aX=t\) with respect to \(a,t\) are the integral of \(X\) over the projected chord and minus its length. Slice endpoint ties are null because the line crosses the interior. The derivatives are continuous by dominated convergence, so (2) follows by implicit differentiation.

At any fixed slope, shear coordinates to make that slope zero. Denote the horizontal chord at height \(y\) by \([L(y),R(y)]\); these are finite convex and concave functions respectively through the interior height range. The length \(w=R-L\) is even and concave. Write \(t=g(0)>0\). For small positive slope increment \(a\), the new left and right endpoints have heights \(g(a)-aX_\pm(a)\), respectively increasing and decreasing from \(t\) to first order by \(a w(t)/2\). The endpoints converge to the old ones by transversality (the old line crosses the interior), and locally use the left and right graph branches. Thus the right derivative of \(g'\) at the chosen slope is
\[
               \frac{w(t)}4\big(L'_+(t)-R'_-(t)\big)
                     \ \ge\ -\frac{w(t)}4 w'_-(t)\ \ge\ 0 .
\]
Here \(L'_+\ge L'_-\); even concavity gives \(w'_-(t)\le0\). Hence \(g'\) is nondecreasing. We use only the elementary one-sided derivative test: adding a small positive linear term makes the right derivative positive, so the maximum on every closed interval is attained at the right endpoint, and then one lets the added slope decrease to zero.

It follows that the homogeneous threshold function, extended by zero at zero, is convex: restrict to affine lines in the space of functionals, using the charts above off the origin, and evenness on lines through zero. It is therefore exactly the support function of the intersection defining \(K_\delta\). Its differentiability away from zero implies that \(K_\delta\), hence \(K\), is strictly convex. In particular all sharp cuts are active. Moreover now \(w\) is strictly concave, since equality over any interval would force line segments on both sides. Thus \(w'_-(t)<0\) for \(t>0\) in the interior range. The same calculation precludes any affine interval of \(g\). A corner would give such an interval by the cone of supporting normals at that corner. Hence the normal is unique at every boundary point, giving \(C^1\) regularity, by continuity of the normal and the local convex graph description.

Finally \(g(a)=c\,h_K((a,1))\) by (1); the derivative of the support function here is the \(X\)-coordinate of the unique supporting point. Equation (2) therefore gives the claimed midpoint identity, in any coordinates.

## 3. An extremal shear and a common derivative on all its interior contacts

Start in any coordinates and vary the slicing direction by applying
\[
                        (X,Y)\longmapsto(X+tY,Y).
\]
Write \([-R_t,R_t]\) for the horizontal projection of the transformed body, and its vertical fibers at \(x\) as
\[
                       [\,m_t(x)-F_t(x),\ m_t(x)+F_t(x)\,].
\]
Here \(m_t\) is odd, \(F_t\) is even and strictly concave, \(F_t(\pm R_t)=0\), and \(F_t>0\) inside. Both functions are continuous up to the ends by strict convexity, and \(C^1\) in the interior. The ratio
\[
                              q_t(x)=m_t(x)/x
\]
extends continuously to \(x=0\) by \(m_t'(0)\). Let \(\lambda(t)\) be its maximum on \([0,R_t]\).

To avoid any differentiability assumption near endpoint chords, take for each integer \(k\ge3\)
\[
     \lambda_k(t)=\max_{1/k\le\xi\le1-1/k} q_t(\xi R_t).
\]
These functions are locally Lipschitz. Indeed \(R_t=h_K((1,t))\) in the starting frame, continuously differentiable by strict convexity. On interior fibers the top and bottom graphs depend \(C^1\) on \((x,t)\) by the implicit function theorem, since a vertical tangent would be at an extreme \(x\). Thus the derivatives in \(t\) are locally bounded on every indicated compact parameter strip. Choose a single \(t\) at which **all** the \(\lambda_k\) are differentiable, possible by almost-everywhere differentiability. In this frame abbreviate \(R=R_t,\ m_0=m_t,\ F=F_t,\ \lambda=\lambda(t)\), where the subscript 0 on \(m_0\) now means before the following final shear.

At any two interior maximizers \(x\) of \(q_t\), the partial derivatives \(\partial_t q_t(x)\) at fixed \(x\) are identical. Indeed choose \(k\) so large that both \(x/R\) are strictly inside the truncated interval. Then \(\lambda_k(t)=\lambda\), and the two fixed-\(x\) functions touch the differentiable maximum from below, since the same \(x\)'s are still admissible at nearby parameters. This conclusion uses neither differentiability of \(\lambda(t)\) nor persistence of its maximizers.

Perform the shear \(y\mapsto y-\lambda x\), so the new midline function is
\[
                 m(x)=m_0(x)-\lambda x\le0\qquad(0\le x\le R),
\]
and the half-length \(F\) is unchanged. Call an \(x\in(0,R)\) a **contact** if \(m(x)=0\). At each contact \(m_0(x)=\lambda x,\ m_0'(x)=\lambda\). Before the final shear, an increment of \(t\) moves the graph of a function \(U(x)\) by the infinitesimal horizontal shear, whose derivative at fixed \(x\) is \(-U U'\). Applying this to both \(U=m_0+F\) and \(U=m_0-F\) gives at a contact
\[
      \partial_t q_t(x)=-\frac{m_0m_0'+F F'}x
                         =-\lambda^2-\frac{F F'}x .
\]
Consequently \(-F F'/x\) is the same at all contacts.

There is always an interior contact. If the maximum was attained at zero then \(m'(0)=0\) and \(F'(0)=0\); the top supporting point is \((0,F(0))\). The horizontal chord at \(c F(0)>0\) has midpoint \((0,c F(0))\) by §2. Its endpoints at abscissas \(\pm x\) are interior in horizontal projection (the extreme fibers are opposite singletons). Since the same positive height is an endpoint of both opposite vertical fibers, necessarily \(m(x)=0\): the endpoint choices with opposite signs of \(F\) would have summed to zero. If instead the maximum was at \(R\), then \(m(R)=0\) and the vertical chord at \(cR\) has midpoint \((cR,0)\), again giving a contact. An interior maximizer already gives one.

By strict concavity and evenness \(F'(x)<0\) on \((0,R)\). Thus the common value of \(-FF'/x\) on contacts is some \(k_0>0\). Apply the single horizontal rescaling \(x\mapsto\sqrt{k_0}\,x\), retaining the notation \(R,F,m\). We have obtained
\[
 \begin{gathered}
 m(x)\le0\quad(0\le x\le R),\qquad
 Z:=\{x\in(0,R):m(x)=0\}\ne\varnothing,\\
                           F(x)F'(x)=-x\qquad(x\in Z).             \tag{3}
 \end{gathered}
\]
In particular on every open contact interval the upper graph follows a circle centered at zero. At each contact, even if isolated, \(m'=0\), so the normal at \((x,F(x))\) is radial.

## 4. Reflection propagates contacts through a whole interval

Fix any \(x_0\in Z\) and put
\[
   a=-F'(x_0)>0,\qquad H=F(x_0)+a x_0,\qquad T=cH>0 .
\]
Both \(K\) and its reflection in the horizontal axis have support height \(H\) in direction \((a,1)\): they share the point \((x_0,F(x_0))\) and the supporting tangent because \(m'(x_0)=0\). By §2 both caps \(a x+y\ge T\) have area \(\delta\).

At \(x>0\) put \(s=-m(x)\ge0\) and \(F=F(x)\) temporarily. Reflecting the vertical interval from center \(-s\) to center \(s\) increases its length above height \(p\) by
\[
          D_x(p)=\big|[-s,s]\cap[p-F,p+F]\big|.
\]
Indeed the derivative of the length above \(p\) with respect to a translating center is 1 when \(p\) is interior to the translated interval, and zero otherwise almost everywhere. The function \(D_x\) is even and nonincreasing in \(|p|\). At the negative abscissa the change of center is reversed. Thus the difference of the two cap areas is
\[
            0=\int_0^R\big(D_x(T-a x)-D_x(T+a x)\big)\,dx .
\]
The integrand is nonnegative and continuous, so vanishes identically. When \(s>0\) and \(0<x<R\), the plateau for small \(|p|\) ends at \(|F-s|\), the zero plateau starts at \(F+s\), and there is strict decrease between. Since \(|T-a x|<T+a x\), we conclude
\[
       s>0\ \Longrightarrow\
            |T-a x|\ge F+s\quad\text{or}\quad T+a x\le |F-s| .    \tag{4}
\]

We claim
\[
           \Omega=\{0<x<R: |T-a x|<F(x)<T+a x\}\subset Z .        \tag{5}
\]
At \(x\in\Omega\) with \(s>0\), (4) would force \(s\ge F+T+a x\), so \(F(x)+m(x)<0\). This is impossible for \(x\le x_0\), since the upper graph \(F+m\) is concave and positive at 0 and \(x_0\). If \(x>x_0\), then
\[
    T-a x_0<F(x_0),\qquad
    a x_0-T<a x-T<F(x)\le F(x_0).
\]
Consequently \(F(\xi)>|T-a\xi|\) throughout \([x_0,x]\) by concavity. Somewhere in the open interval we would have \(F(\xi)+m(\xi)=0\), hence \(s(\xi)=F(\xi)>0\). Both alternatives of (4) fail there. This proves (5), including exclusion of the large-displacement plateau.

To interpret the interval exactly, let
\[
              D=\{(x,y):|x|\le R,\ |y|\le F(x)\}.
\]
The chord cut by \(a x+y=T\) in \(D\) has endpoint abscissas \(x_-<x_+\). It crosses the interior since \(0<T<H\). Also \(x_+>0\), for instance by the segment from zero toward the supporting point. If \(x_-<0\) then at \(z=-x_-\) one has \(F(z)=T+a z>|T-a z|\); hence \(x_+>|x_-|\). This last strict inequality also holds when \(x_-\ge0\). For \(x>0\), membership in \(\Omega\) means exactly that \(x\) lies inside the projected chord and \(-x\) strictly outside it. Therefore
\[
                          \Omega=(|x_-|,x_+).                   \tag{6}
\]
This is a nonempty open interval. By continuity \(m\) vanishes on its closure, also at a projection endpoint if one occurs. By oddness both chord endpoints of \(D\) thus belong to \(\partial K\). They are precisely the endpoints of the corresponding chord of \(K\) because its line passes through the interior of \(K\), which is strictly convex.

## 5. Expansion in angle

Parametrize the first-quadrant boundary of \(D\) by polar angle \(\theta\in[0,P]\), \(P=\pi/2\). The first coordinate decreases strictly and continuously from \(R\) to 0 as \(\theta\) increases, by the strict decrease of \(F\). Let \(E\subset(0,P)\) be the angles corresponding to \(Z\). It is relatively closed, and by (5)–(6) its interior is nonempty.

For a contact angle \(\theta\), let \(r\) be the radius of the corresponding point \(z\) of \(\partial D\), which lies on \(\partial K\). By (3) its tangent is perpendicular to \(z\). By §2 and the endpoint identification above, the endpoints of the corresponding cut chord in \(D\) have midpoint \(cz\). Thus they have a common radius \(r'>0\) and polar angles
\[
          \theta-\alpha,\quad\theta+\alpha,\qquad
          0<\alpha< P,\qquad \cos\alpha=c r/r' .                 \tag{7}
\]
Here strictness follows from \(c>0\) and the nonzero chord length. Reflect both endpoints into the closed first quadrant. Their first coordinates are \(x_+\) and \(|x_-|\) in decreasing order, so (5)–(6) say that the **entire open angle interval** between them consists of contacts:
\[
           \big(|\theta-\alpha|,\ P-|\theta-(P-\alpha)|\big)
                       \ \subset\ E .                           \tag{8}
\]
Indeed these are exactly the folded polar angles in (7).

Choose a longest component \(J=(a,b)\) of the interior of \(E\). Such a component exists because the disjoint components have total length at most \(P\), and some have positive length. By (3), \(r\) is constant on \(J\). **The angle \(\alpha\) is constant on \(J\) as well.** The cut endpoints in \(D\) depend continuously on \(\theta\), since the lines vary continuously and cross the interior. For a fixed \(\theta\in J\), the nonempty interval in (8) overlaps those for all sufficiently nearby \(\theta\). On each such interval the radius of \(D\) is constant by (3), and by continuity its endpoint values equal this constant. Those endpoint radii are precisely \(r'\) in (7), since \(D\) is invariant under the two coordinate reflections. Overlap makes \(r'\) locally constant, hence constant on \(J\). Now use (7).

The union of (8) over \(\theta\in(a,b)\), with this fixed \(\alpha\), is one open interval, since the endpoints vary continuously and all intervals are nonempty. It is
\[
       \big(\operatorname{dist}(\alpha,[a,b]),\
                  P-\operatorname{dist}(P-\alpha,[a,b])\big).    \tag{9}
\]
Unless \(a=0,b=P\), its length is strictly greater than \(b-a\). To check this, put \(d=\min(\alpha,P-\alpha)>0\), so the two distances are from \(d\) and \(P-d\). Their sum is
\[
       (a-d)_+ +(a-P+d)_+
          +(P-b-d)_+ +(P-b-P+d)_+ .
\]
For \(0\le t<P\), the expression \((t-d)_++(t-P+d)_+\) is at most \(t\), strictly less if \(t>0\): when both terms are positive it equals \(2t-P\), and otherwise the claim is immediate. Apply this to \(t=a\) and \(t=P-b\). Thus the distance sum is strictly below \(P-(b-a)\) unless \(J\) is the full open quadrant.

By (8), (9) is contained in the interior of \(E\). Maximality of the length of \(J\) forces \(J=(0,P)\). Now \(m=0\) throughout the projection and \(x^2+F(x)^2\) is constant by (3). Therefore \(K\) in the chosen frame is a disk. Reversing the affine changes proves the theorem.
