# The exact mean number of empty tetrahedra in a tetrahedron

[Balko–Scheucher–Valtr, *Tight bounds on the expected number of holes in random point sets*, Problem 1](https://arxiv.org/pdf/2111.12533#page=6) ask for the leading constant in the expected number of empty tetrahedra among \(n\) uniform independent points in a tetrahedron. Existence of the simplex limit was already proved by [Reitzner–Temesvari, Theorem 1.4](https://arxiv.org/abs/1808.08734). BSV's [numerical interval](https://arxiv.org/pdf/2111.12533#page=4) is \([3.095,3.097]\). The exact answer is
\[
 \boxed{\displaystyle \lim_{n\to\infty} n^{-3}\mathbb E H_{3,4}(n)
          =\frac94+\frac{3\pi^2}{35}=3.0959660915\ldots .}
\]
The count is of unordered four-point sets. A nonsingular affine map preserves it in law, so the tetrahedron need not be regular, and normalizing its volume to one is immaterial.

## 1. Reduction to a normalized projection density

For a \(d\)-body \(K\) of volume \(V\), write \(L_{u,t}=K\cap\{x:u\cdot x=t\}\) for \(u\in\mathbb S^{d-1}\), using ordinary surface measure \(du\). The known simplex limit can be expressed as
\[
 C_{d,d+1}(K)=\frac{1}{(d+1)V^d}
        \int_{\mathbb S^{d-1}}\int_{\mathbb R}|L_{u,t}|_{d-1}^{\,d+1}\,dt\,du.              \tag{1}
\]
For normalization, this follows directly from [the anchored integral in the companion theorem](balko-scheucher-valtr-fixed-random-convex-holes-limit-and-volume-law.md). With \(d\) anchors of \((d-1)\)-simplex volume \(A\) in the hyperplane \(H\), integrate the one nonanchor height \(z\) against \(e^{-A|z|/(dV)}\) to get \(2dV/A\). The affine Blaschke–Petkantschin change of variables for the \(d\) anchors multiplies by \((d-1)!A/2\) in the oriented \((u,t)\) parametrization: in local tangent coordinates the determinant of their \(d\) normal-coordinate derivatives with respect to the offset and \(d-1\) tilts is \((d-1)!A\), and the two orientations give the factor \(1/2\). The \(d+1\) projected sites in the section are interchangeable, so the fraction of section tuples for which the designated frame is largest is \(1/(d+1)\), ties having zero measure. Combining with \(1/(d!V^{d+1})\) from the anchor integral gives (1).

Take \(d=3\) and \(K=\operatorname{conv}(0,e_1,e_2,e_3)\), so \(V=1/6\). If \(f_u(t)\) is the density of \(u\cdot X\) for uniform \(X\) in \(K\), then \(|L_{u,t}|_2=Vf_u(t)\); (1) is \(V/4\) times \(\int du\,dt\, f_u(t)^4\). The 24 strict orderings of the vertex heights give equal integrals in this last expression. Indeed each permutation of the vertices is realized by an affine map \(X\mapsto MX+b_0\) preserving \(K\), with \(|\det M|=1\). Under \(u'=M^Tu/\ell,\ t'=(t-u\cdot b_0)/\ell,\ \ell=|M^Tu|\), the sphere Jacobian is \(\ell^{-3}\) and the offset Jacobian \(\ell^{-1}\), while \(f_u(t)=\ell^{-1}f_{u'}(t')\). Thus the density-times-measure product is invariant and the chambers are permuted transitively. The sphere Jacobian is the standard radial-map determinant, also obtained by applying \(M^T\) to a cone over a small sphere patch and integrating its radial volume.

In the chamber with vertex heights ordered \(0,e_1,e_2,e_3\), write \(u=(a,b,1)/\sqrt{1+a^2+b^2}\), \(0<a<b<1\). The sphere density in \((a,b)\) is \((1+a^2+b^2)^{-3/2}\). The fourth power of the projected density integrated in the offset contributes the inverse factor under rescaling to \(aX_1+bX_2+X_3\). Since \(24V/4=1\), writing \(f_{a,b}\) for this last scalar density gives
\[
 C_{3,4}(K)=\int_{0<a<b<1}\int_0^1 f_{a,b}(s)^4\,ds\,da\,db.                            \tag{2}
\]

## 2. Integrating the three intervals

At fixed \(s=aX_1+bX_2+X_3\), solve for \(X_3\), with unit derivative in \(s\). The density is six times the area of the first-quadrant intersection of the triangles
\[
 ax+by\le s,\qquad (1-a)x+(1-b)y\le1-s.
\]
For \(s\in[0,a]\) the first is contained in the second, giving \(f/3=s^2/(ab)\); for \(s\in[b,1]\) the reverse inclusion gives \(f/3=(1-s)^2/((1-a)(1-b))\). Each of these intervals contributes \(1/2\) to (2), since the first yields \(9\int_{0<a<b<1}a^5/b^4\,da\,db=1/2\), and the last is its reflection. On \(s\in[a,b]\) subtract from the first triangle the corner of base \((s-a)/(a(1-a))\) and height \((s-a)/(b-a)\), giving
\[
 f_{a,b}(s)/3=s^2/(ab)-(s-a)^2/(a(1-a)(b-a)).
\]
With \(u=(s-a)/(b-a)\), \(x=a/b\), \(y=(1-b)/(1-a)\), this is \(x(1-u)^2+2u(1-u)+yu^2\). The inverse coordinate map is \(b=(1-y)/(1-xy),\ a=x(1-y)/(1-xy)\). The Jacobian of \((a,b)\) with respect to \((x,y)\), multiplied by \(b-a\), is \((1-x)^2(1-y)^2/(1-xy)^4\). Consequently the middle contribution is
\[
 \sum_{i+j+\ell=4}
 \frac{81\cdot4!\,2^j(j+2\ell)!(2i+j)!}{9!\,i!j!\ell!}\ I_{i\ell},\qquad
 I_{i\ell}=\int_0^1\int_0^1 \frac{x^iy^\ell(1-x)^2(1-y)^2}{(1-xy)^4}\,dx\,dy.           \tag{3}
\]
The weight is just the multinomial expansion and the integral of a monomial in \(u,1-u\).

For a short exact arithmetic certificate, expand \((1-xy)^{-4}\) under the integral, with nonnegative terms:
\[
 I_{i\ell}=\sum_{q=0}^{\infty}
 \frac{2(q+1)(q+2)(q+3)}
 {3\prod_{r=1}^3(q+i+r)(q+\ell+r)} .
\]
This yields the symmetric table, where \(\zeta_2=\pi^2/6\), and \(w_{i\ell}\) denotes the coefficient in (3) at \(j=4-i-\ell\):
\[
\begin{array}{c|c|c}
 (i,\ell)\ \text{with }i\le\ell & I_{i\ell} & w_{i\ell}\\ \hline
 (0,0)&1/6&72/35\\
 (0,1)&1/18&36/7\\
 (0,2)&1/36&54/7\\
 (0,3)&1/60&9\\
 (0,4)&1/90&9\\
 (1,1)&5/3-\zeta_2&216/35\\
 (1,2)&-59/18+2\zeta_2&27/7\\
 (1,3)&119/72-\zeta_2&9/7\\
 (2,2)&79/6-8\zeta_2&27/35
\end{array}
\]
To reproduce each row, let \(R(q)\) be its summand. At any remaining double pole \(-r\), the \((q+r)^{-2}\) and \((q+r)^{-1}\) coefficients are the value and derivative of \((q+r)^2R(q)\) at \(-r\). At a simple pole the coefficient is \(((q+r)R(q))|_{q=-r}\). Sum the resulting simple-pole terms as \(-\sum_r A_r H_{r-1}\), using \(\sum A_r=0\); sum double-pole terms as \(\sum_r B_r(\zeta_2-H^{(2)}_{r-1})\). Here \(H_j=\sum_{r=1}^j r^{-1}\) and \(H_j^{(2)}=\sum_{r=1}^j r^{-2}\). The weighted table, doubling off-diagonal entries, gives \(5/4+(18/35)\zeta_2\). Adding the two end intervals gives the asserted constant.
