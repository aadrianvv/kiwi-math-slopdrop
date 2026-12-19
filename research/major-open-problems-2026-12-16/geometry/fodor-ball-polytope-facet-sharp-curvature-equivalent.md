# The exact curvature coefficient for the facets of random ball-polytopes

Research draft, 19 December 2026. A companion to the strict-radius economic cap covering, not a second resolution of that question.

[Fodor, *Random ball-polytopes in smooth convex bodies* (2019), Theorem 1.2 and discussion, PDF pp. 4–5](https://arxiv.org/pdf/1906.11480#page=4), proves the order \(n^{(d-1)/(d+1)}\) for the mean number of proper facets of the radius-\(r\) ball hull of uniform points in a \(C^2\) convex body \(K\) that slides freely in a ball of radius \(R<r\). He explicitly distinguishes the order bounds from an exact asymptotic formula. The planar exact constant was already obtained by [Fodor–Kevei–Vígh (2014), Theorem 1, equation (4)](https://www.math.u-szeged.hu/~kevei/cikkek/FKV-discpoly.pdf#page=3); the critical equal-radius ball case is different and was treated in Fodor's Theorem 1.1 and subsequently by Marynych–Molchanov. We prove the exact general-dimensional equivalent in the strict regime.

**Theorem.** Let \(V=|K|\), \(d\ge2\), and assume the hypotheses of Fodor's Theorem 1.2. Let \(S_x=D\nu(x)\) be the positive shape operator with outward unit normal \(\nu\), and put \(Q_x=S_x-r^{-1}I\) on the tangent space. Then \(Q_x>0\). For \(n\) uniform points, or a Poisson sample of mean \(n\) with the same uniform density,
\[
 \mathbb E f_{d-1}(K_n^r)\ \sim\
 c_d\, (n/V)^{(d-1)/(d+1)}
       \int_{\partial K}\det(Q_x)^{1/(d+1)}\,dS(x).
 \tag{1}
\]
Here a proper facet means a positive \((d-1)\)-area part of the hull on a supporting sphere of radius \(r\), as counted in Fodor's (4.1). Write \(m=d-1\), \(\alpha=(d+1)/2\), \(a_d=2^{(d+1)/2}\kappa_m/(d+1)\), and let
\[
 J_d=\int_{(\sqrt2 B^m)^d}
       |\det(y_2-y_1,\ldots,y_d-y_1)|\,dy_1\cdots dy_d .
\]
Then, with \(b=m+2/(d+1)\),
\[
 c_d=\frac{J_d\,\Gamma(b)}{d!\,\alpha\,a_d^b}.
 \tag{2}
\]
This is the ordinary-polytope facet constant in the same normalization, with \(S_x\) replaced in (1) by \(S_x-r^{-1}I\). In \(d=2\), \(J_2=16\sqrt2/3\) and (2) equals \((2/3)^{1/3}\Gamma(5/3)\), as in the earlier planar formula. The theorem is not a claim about lower-dimensional ball faces or about \(R=r\).

## 1. Exact facet count and integration over centers

For distinct sample points \(p_i\), the ball hull is the intersection of the balls \(B(z,r)\) over the center body \(Z=\bigcap_i B(p_i,r)\). A translate of \(B(0,R)\) covers \(K\), so \(Z\) has strict feasibility. If \(y\in K_n^r\cap\partial B(z,r)\), then \(Z\subset B(y,r)\) and \(z-y\) is in the normal cone of \(Z\) at \(z\). This normal cone is the positive span of the active \(z-p_i\), by the normal cone sum rule (the balls have a common interior point). Fewer than \(d\) active samples can therefore give only a spherical-area-null contact set.

Almost surely no sphere of radius \(r\) contains more than \(d\) sample points: condition on \(d\) affinely independent points, which determine at most two such spheres, and use absolute continuity for the next point. The case where the radius-\(r\) center lies in the affine span of the \(d\) active samples is also null (their squared circumradius equals \(r^2\), a nontrivial algebraic relation after clearing the Gram determinant). For \(d\) active points \(p_i=z+r u_i\) in the remaining general position, the convex hull of the \(u_i\) is in an open hemisphere and its radial projection has positive spherical area. Every point \(z+r u\) for \(u\) in that radial projection belongs to \(K_n^r\): for any other center \(z+a\in Z\) we have \(a\cdot u_i\ge |a|^2/(2r)\); the same holds for any convex combination, and normalizing it to a unit vector preserves the lower bound. Thus precisely the supporting spheres through \(d\) samples count, each once; distinct spheres cannot give the same positive-area patch.

Let \(v(z)=|K\setminus\operatorname{int}B(z,r)|\). The spherical change of variables \((z,u_1,\ldots,u_d)\mapsto(z+r u_1,\ldots,z+r u_d)\) from [Fodor Lemma 2.1, PDF pp. 5–6](https://arxiv.org/pdf/1906.11480#page=5), using the area formula with multiplicity, has Jacobian \(r^{dm}|\det(u_1,\ldots,u_d)|\) against ordinary surface measures on the spheres and Lebesgue measure in \(z\). Thus
\[
 \mathbb E f_{d-1}(K_n^r)=\frac{\binom nd}{V^d}
       \int_{\mathbb R^d}(1-v(z)/V)^{n-d}G(z)\,dz ,
\quad
 G(z)=r^{dm}\int_{(S^{d-1})^d}
    |\det(u_1,\ldots,u_d)|
    \prod_i{\bf1}_{\{z+r u_i\in K\}}\,d\sigma^d .
 \tag{3}
\]
Both possible centers are counted if both qualify; this is exactly the two terms in Fodor's (4.1), not an extra factor of two. For Poisson samples replace the prefactor by \(n^d/(d!V^d)\) and the void term by \(e^{-nv(z)/V}\) via the factorial moment formula. The formulas use the operational positive spherical area count just proved (the “bd \(K\)” in a descriptive sentence on Fodor's p. 2 should not be read as measuring on the mother body's boundary).

## 2. Small caps and their spherical simplex integral

At every support pair \((x,u=\nu(x))\), the ball \(B(x-Ru,R)\) contains \(K\), so \(|y-x|^2\le2R\,u\cdot(x-y)\) for \(y\in K\). Differentiating this inequality in local tangent charts gives \(S_x\ge R^{-1}I\), hence uniform positivity of \(Q_x\). Any nonempty ball cap centered at \(z\) arises from its farthest point \(x\) by \(z=x-(r+h)\nu(x)\) for \(h\ge0\), since the farthest enclosing ball furnishes the normal. Conversely this \(x\) is the unique farthest point for the given pair \((x,h)\): the squared distance to another point is at most \((r+h)^2-2(r+h-R)\nu(x)\cdot(x-y)<(r+h)^2\); the latter deficit is strictly positive by the tangent \(R\)-ball unless \(x=y\). The Jacobian of \((x,h)\mapsto z\) is
\[
 \det((r+h)S_x-I)\,dS(x)\,dh
       =r^m\det(Q_x)(1+o(1))\,dS(x)\,dh .
 \tag{4}
\]

In tangent coordinates \(w\in\mathbb R^m\) and inward depth, the two relevant boundary graphs are
\[
 f_x(w)=\tfrac12\langle S_xw,w\rangle+o(|w|^2),\qquad
 g_h(w)=h+\frac{|w|^2}{2r}+O(|w|^4).
\]
The tangent \(R\)-ball inequality restricts each small cap to inward depth \(O(h)\) and \(|w|=O(\sqrt h)\): use \(0\le (r+h)^2-r^2-2(r+h)\nu(x)\cdot(x-y)+|y-x|^2\). These same restrictions apply to its cutting sphere patch in \(K\). Thus the cap volume is \(\int (g_h-f_x)_+\,dw\) over the local chart and
\[
 v(z)\sim a_d h^\alpha(\det Q_x)^{-1/2}
 \tag{5}
\]
by \(w=\sqrt h\,Q_x^{-1/2}y\). The positive limiting graph gap is \((1-|y|^2/2)_+\), of integral \(a_d\). All error bounds and two-sided order bounds here are uniform in \(x\) by the compact \(C^2\) boundary and the strict gap.

In the spherical integral \(G(z)\), the normal at the point of tangent projection \(w_i\) is \(u_i=w_i/r+\sqrt{1-|w_i|^2/r^2}\,u\). Surface measure in that variable is \(r^{-m}(1+O(h))\,dw_i\). Subtracting the first column from each other one shows that \(h^{-m/2}|\det(u_1,\ldots,u_d)|\), in the \(w_i=\sqrt h\,Q_x^{-1/2}y_i\) coordinates, converges uniformly on bounded \(y_i\) to \(r^{-m}(\det Q_x)^{-1/2}|\det(y_2-y_1,\ldots,y_d-y_1)|\). At the same time the scaled sphere patch tends in indicator a.e. to \(\sqrt2 B^m\), since \(g_h\ge f_x\) is the patch condition. Boundedness of the rescaled domain and determinant justifies dominated convergence. The \(r^{dm}\) in (3) cancels \(r^{-dm}\) from the \(d\) surface measures, giving
\[
  G(z)\ \sim\ r^{-m}J_d\,
        h^{m(d+1)/2}(\det Q_x)^{-(d+1)/2}.
 \tag{6}
\]
A uniform upper bound of a constant times \(h^{m(d+1)/2}\) follows by the same domain and determinant bounds. This is the anisotropic tangent ellipsoid evaluation replacing the spherical inner/outer estimates in Fodor's §6.

## 3. Integration and the constant

For any small fixed \(h_0>0\), the caps with \(h\ge h_0\) have uniformly positive volume: they contain the ordinary same-normal cap of depth \(((r+h)^2-r^2)/(2(r+h))\), whose depth is bounded below. Using (3) or the at-most-two centers per \(d\)-tuple, their contribution is \(O(n^d e^{-c n})\). For \(0<h<h_0\), (4) and (6) multiply to
\[
 J_d\,h^{m(d+1)/2}(\det Q_x)^{-m/2}(1+o(1))\,dS(x)\,dh .
\]
On substituting \(h=(V/n)^{1/\alpha}t\) the binomial void term tends to \(\exp(-a_d t^\alpha/\sqrt{\det Q_x})\), as does the Poisson one. Equations (5)–(6) give domination by a polynomial times \(e^{-c t^\alpha}\), so integration yields the factor \(\Gamma(b)a_d^{-b}(\det Q_x)^{b/2}/\alpha\), with \(b=(m(d+1)/2+1)/\alpha=m+2/(d+1)\). The curvature power is \(b/2-m/2=1/(d+1)\), and the factor from the sample size is \((n/V)^{d-b}=(n/V)^{(d-1)/(d+1)}\). This is (1)–(2).

For ordinary polytope facets the oriented hyperplane change of variables has the same tangent simplex determinant (now with no sphere radius), the ordinary cap has \(Q_x=S_x\), and \(d\sigma(u)\,dh=\det(S_x)dS(x)\,dh\) in the normal/height coordinates. The identical integral therefore gives the ordinary dimensional constant, with the cap orientation counted once per side just as in (3).