# Negatively self-polar polytopes are not reduced in Euclidean dimensions at least three

**Theorem.** Let \(P\subset\mathbb R^d\), \(d\ge2\), be a full-dimensional polytope containing \(0\) in its interior, and suppose \(P=-aP^\circ\) for some \(a>0\), where \(P^\circ=\{y:\langle y,x\rangle\le1\text{ for all }x\in P\}\) is the Euclidean polar about \(0\). Then \(P\) is reduced if and only if \(d=2\) and \(P\) is a regular odd polygon centered at \(0\). Reduced means that every proper convex subbody has strictly smaller minimum Euclidean width.

**Scope and priority.** The existence of reduced polytopes in Euclidean dimensions \(d\ge3\) was asked by [Lassak (1990)](https://doi.org/10.1007/BF02801470), as cited in [González Merino–Jahn–Polyanskii–Wachsmuth, pp. 1–2 and §4](https://arxiv.org/pdf/1701.08629#page=2), which settles existence in dimension three. The present result excludes a specific geometric class, not arbitrary candidates in higher dimensions and not combinatorially self-dual polytopes. [Jensen, *Self-polar polytopes*](https://arxiv.org/abs/1902.00784) studies orthogonal self-polarity and in particular the negative identity. The cospherical negative class is [Lovász’s strongly self-dual class, §1, p. 318](https://acta.bibl.u-szeged.hu/14897/1/math_045_317-323.pdf#page=2); Lovász already identifies that cospherical class in the plane as the regular odd polygons. The new steps are the necessary passage from reduced negative self-polarity to cosphericity and the strict higher-dimensional width obstruction. Targeted searches under reducedness, negative self-polarity and strongly self-dual polytopes did not locate either step.

## 1. Reducedness forces a common vertex radius

Write \(\omega(P)=\min_{\|u\|=1}[h_P(u)+h_P(-u)]\). The [Lassak and Averkov–Martini vertex–facet criterion, restated as Theorem 2.4](https://arxiv.org/pdf/1701.08629#page=4), says that a polytope is reduced if and only if every vertex uniquely supports it in a minimum-width direction whose opposite supporting face is a facet.

Let \(v_1,\ldots,v_M\) be the vertices. Polarity gives exactly \(M\) facets
\[
 F_i=P\cap\{x:\langle v_i,x\rangle=-a\}.
\]
Each facet can witness at most one vertex in the criterion, since its outward unit normal determines the opposite supporting face uniquely. If \(P\) is reduced, the \(M\) vertices therefore use all \(M\) facets: for every \(i\), the maximum of \(\langle v_i,x\rangle\) on \(P\) is attained at a unique vertex \(v_{f(i)}\), where \(f\) is a permutation, and that direction has width \(\omega(P)\). If \(f(i)\ne i\), strict optimality over the point \(v_i\) gives
\[
 \|v_i\|\,\|v_{f(i)}\|\ \ge\ \langle v_i,v_{f(i)}\rangle
       \ >\ \|v_i\|^2.
\]
A permutation cannot strictly increase radii on any nontrivial cycle. Thus \(f(i)=i\) for every \(i\), and at all these directions the common width is
\[
                 \omega(P)=r_i+\frac{a}{r_i},\qquad r_i=\|v_i\|>0.
\]
The possible radii are at most the two roots of \(r^2-\omega(P)r+a=0\). If two distinct values \(r_-<r_+\) occur, their product is \(a\). The halfspace description \(P=\bigcap_i\{x:\langle v_i,x\rangle\ge-a\}\) then shows \(B(0,r_-)\subset P\). A vertex of radius \(r_-\) cannot exist: any supporting hyperplane of \(P\) there must also support this ball at the same point, which allows only one normal direction, whereas a polytope vertex has a full-dimensional normal cone. So all vertices lie on a common sphere centered at \(0\).

## 2. A ridge direction beats every facet direction when \(d\ge3\)

Rescale the common vertex radius to \(1\), writing the polar relation as \(P=-\alpha P^\circ\). We have \(0<\alpha<1\), since \(\alpha B_2^d\subset P\subset B_2^d\) and \(P\) is a polytope. The exterior unit facet normals are \(n_i=-v_i\), and their distances from \(0\) are \(\alpha\). Choose \(n_1,n_2\) maximizing the inner product \(b=\langle n_1,n_2\rangle\) among distinct normals; \(-1<b<1\). Put
\[
 x=\frac{\alpha(n_1+n_2)}{1+b},\qquad
 c=\sqrt{\frac{1+b}{2}},\qquad r=\|x\|=\frac{\alpha}{c}.
\]
The first two facet inequalities are equalities at \(x\), and every other one is strict because \(\langle n_j,n_1+n_2\rangle\le2b<1+b\) for \(j\notin\{1,2\}\). Thus \(x\) lies in the relative interior of their common \((d-2)\)-dimensional ridge. In \(d\ge3\) this is a positive-dimensional face of a polytope inscribed in the unit sphere, so \(r<1\) by strict convexity of the unit ball. Also \(c<1\). Along \(u=x/r\), the radial and support functions coincide at \(r\): \(x\in P\) and \(u\) is a positive combination of its active normals. The antipodal support is \(h_P(-u)=\alpha/\rho_P(u)=c\) by the polar relation. The width is therefore
\[
 r+c=1+\alpha-(1-r)(1-c)<1+\alpha.
\]
But every facet-normal width equals \(1+\alpha\), since the opposite vertex lies on the unit sphere in the opposite direction. No facet direction can witness reducedness.

In the plane, common vertex radius and common edge distance \(\alpha\) force equal angular gaps between successive vertices, hence a regular polygon. Its facet normals are midway between consecutive vertices; being the negatives of the vertex directions is precisely the odd-parity condition. Conversely, for a regular odd polygon every side has a unique opposite vertex, and all side-normal widths are equal. A minimum width occurs at a side normal: between consecutive side normals and their negatives the width is a positive linear function of the unit direction, so its angular second derivative is its negative and there is no interior minimum. The vertex–facet criterion completes the converse.
