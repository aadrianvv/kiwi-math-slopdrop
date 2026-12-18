# The union of lines tangent to three disjoint convex sets is two-dimensional

[Xavier Goaoc, Oberwolfach Report 44/2008, p. 2552, §13, Conjectures 3–4](https://ems.press/content/serial-article-files/46191#page=76), asks about the union \(S(A,B,C)\) of all lines tangent to three pairwise disjoint convex sets in \(\mathbb R^3\). Tangency here means intersection with the set and containment in a plane supporting the set, not just a nearest direction. Demouth–Goaoc's cited prior gives an empty-interior result. [Kriebel (3 October 2026), *The spatial locus of common tangents to three disjoint convex sets is null*](https://doi.org/10.5281/zenodo.23127955) subsequently proves Conjecture 4 in its full arbitrary-convex-set scope; [the author page](https://aleckriebel.com/research/common-tangents-three-convex-sets-null/) explicitly distinguishes that result from any Hausdorff-dimension bound. Here we prove the stronger pointwise bound
\[
 S(A,B,C)\subset \bigcup_{j=1}^\infty F_j([0,1]^2)
 \qquad\text{for Lipschitz maps }F_j:[0,1]^2\to\mathbb R^3 .
\tag{1}
\]
In particular \(S\) has Hausdorff dimension at most two and is contained in a set of \(\sigma\)-finite \(\mathcal H^2\) measure. This is sharp in dimension, for instance for three disjoint boxes with coplanar bottom faces whose interiors are crossed by parallel lines sweeping an open strip in that plane. We do not replace the Lipschitz images by embedded two-manifolds, so do not claim the literal version of Conjecture 3. The sets need not be bounded, closed, full-dimensional or smooth. The new step is the separation of nonparallel witness triples, which give one-parameter Lipschitz line families, from parallel witnesses, which are controlled by the bounded variation of the characteristic lines of common support planes. The result on ordinary three-dimensional volume is not a novelty claim. Focused searches found no earlier version of (1) in this generality.

## 1. Compact separation and line coordinates

It suffices to use bounded, compact, strictly separated convex sets. In fact for a particular tangent line choose an actual point of intersection with each original set. These are three distinct points because the original sets are disjoint. Choose one coordinate in which the line is not horizontal, and three disjoint closed intervals with rational endpoints containing the coordinates of the three points. Intersect the closures of the sets with the corresponding closed coordinate strips and a sufficiently large integer-radius ball. The resulting three sets are compact and convex, remain separated by positive gaps of the coordinate, and the line still intersects and supports each of them. There are only countably many choices. This reduction does not assume the closures of the original sets are disjoint.

For compact sets, work in three coordinate charts for unoriented affine lines; after relabeling coordinates a line is \(z\mapsto(p+zv,z)\) with \(p,v\in\mathbb R^2\). A supporting plane containing such a line is described by a unit vector \(n\in\mathbb R^2\) and the inequality
\[
 n\cdot(X-p-zv)\le0\qquad\big((X,z)\ \text{in the corresponding convex set}\big).
\]
Every tangent line has such a normal and at least one contact height \(t\) per set. When we choose one height per set, the heights are distinct. Our arguments below take choices of normals and heights as witnesses; they need not be uniquely determined or vary continuously.

## 2. Nonparallel supporting normals: a one-parameter line family

Consider lines which admit three chosen supporting normals \(n_1,n_2,n_3\) not all parallel. Fix a reference triple of such normals and contact heights and put
\[
 R_i^0=(n_i^0,t_i^0 n_i^0)\in\mathbb R^4,\qquad 1\le i\le3 .
\]
These rows are independent: from a relation, subtract \(t_j^0\) times the first two-coordinate vector equation from the second, where the other two normals are independent. Distinct heights kill both coefficients and then the remaining coefficient. Restrict to witnesses in small neighborhoods of these normal and height data, so that \(\|(n_i,tn_i)-R_i^0\|\le\eta\) for each of the three choices; take \(\eta\) small relative to the fixed rank-three matrix with rows \(R_i^0\).

Given two such lines with difference \(\Delta=(p'-p,v'-v)\), evaluate the first line's supporting inequality at the second line's chosen point of contact, and vice versa. For each \(i\) this gives
\[
 (n_i,t'_i n_i)\cdot\Delta\le0,\qquad (n'_i,t_i n'_i)\cdot\Delta\ge0.
\]
Both rows are within \(\eta\) of \(R_i^0\), because the restrictions are product neighborhoods for the normals and heights. Therefore \(|R_i^0\cdot\Delta|\le\eta\|\Delta\|\). If \(D\subset\mathbb R^4\) is the one-dimensional common kernel of the reference rows, the perpendicular projection of \(\Delta\) to \(D^\perp\) has norm at most \(c_0\eta \|\Delta\|\), with \(c_0\) fixed on this patch. Take \(c_0\eta<1/2\). Projection onto \(D\) is consequently injective on the line-parameter family, with Lipschitz inverse. Countably many such witness neighborhoods suffice by second countability, including all choices of distinct contact heights. Each line family is thus parametrized by a Lipschitz map from a subset of a line, extendible coordinatewise to the whole parameter line. Sweeping out its points by the further parameter \(z\), and using bounded parameter intervals in both variables, gives (1) for this part.

In fact this part is contained in countably many **Lipschitz graphs** over two-planes. Write a unit kernel vector of the reference matrix as \((a_0,b_0)\) with \(a_0,b_0\in\mathbb R^2\), and fix a reference sweep height \(z_0\). If \(a_0+z_0 b_0\ne0\), choose a transverse horizontal unit vector \(w\) with \(w\cdot(a_0+z_0 b_0)\ne0\). Shrink the witness caps and height neighborhood around \(z_0\) so the cone bound on \(\Delta\) implies \(|w\cdot(\Delta p+z\Delta v)|\ge c\|\Delta\|\) throughout. Consequently, for two swept points \((X,z),(X',z')\) on lines in this bounded patch,
\[
 \|\Delta\|\le C\big(|w\cdot(X'-X)|+|z'-z|\big).
\]
Indeed \(X'-X=\Delta p+z\Delta v+(z'-z)v'\), with \(v'\) bounded. The remaining horizontal coordinate is therefore a Lipschitz function of \((w\cdot X,z)\); extend it to all of that coordinate plane. If \(a_0+z_0 b_0=0\), the three reference null equations give \((t_i^0-z_0)n_i^0\cdot b_0=0\). Since the normals are not all parallel and \(b_0\ne0\), some actual contact height \(t_i^0\) is exactly \(z_0\). That swept point belongs to the boundary of the corresponding convex body, already locally a Lipschitz graph; a lower-dimensional body is contained in a plane. Apply this at every augmented reference \((p,v,n_i,t_i,z_0)\) and use a countable subcover for the nondegenerate graph patches. This proves the graph strengthening for nonparallel witnesses, but not for the parallel-witness part below.

## 3. Parallel supporting normals: envelopes of common support planes

For every remaining tangent line choose one normal for each of its supporting planes. All three must be parallel in the transverse chart. Thus the planes in space also have parallel normals; as they contain the same line they coincide. It is enough to handle lines in a common supporting plane of two disjoint compact convex sets \(A,B\) that meet both sets. We allow the sets to lie on either the same or opposite sides of the plane.

Take global affine orthonormal coordinates \((r,x,y)\) with \(r\) in a separating direction and origin translated so \(A\subset\{r\ge a\}\), \(B\subset\{r\le-a\}\) for some \(a>0\). Such a direction exists for two disjoint compact convex sets (e.g. use their shortest joining segment). A normal purely in the \(r\) direction cannot support both by the same plane. In two affine charts for the remaining projective normal directions write common support planes as
\[
 v(t)r+t x+y=h(t).
\]
The chart chooses which transverse coordinate has coefficient \(1\). Fix the two signs (upper or lower support of the linear functional \(v r+t x+y\) on each set). For fixed \(t\), the difference of the two corresponding support values is strictly increasing in \(v\), with increment at least \(2a\Delta v\) for \(\Delta v>0\), whether each support value is a maximum or a minimum. Thus it has a unique zero \(v(t)\), with support offset \(h(t)\).

The functions \(v(t),h(t)\) are locally differences of convex functions (DC), as follows. With opposite support signs the difference of support values is jointly convex or concave in \((v,t)\), being a signed sum of support functions. Its monotonicity in \(v\) says the corresponding convex sublevel or concave superlevel set is the hypograph or epigraph of \(v(t)\). Hence \(v(t)\) is concave or convex. Then \(h(t)\), its substitution into the convex or concave support function, is locally DC.

With both signs upper, the equation is instead
\[
 v=\inf_{(r,x,y)\in A}\frac{h-tx-y}{r}
   =\sup_{(r,x,y)\in B}\frac{h-tx-y}{r}.
\]
The difference of the first and second functions is concave in \((t,h)\) and strictly increasing, with slope bounded below by a positive constant in \(h\), since the bodies are bounded and their \(r\)'s have opposite signs. Therefore its zero graph \(h(t)\) is convex, by the superlevel/epigraph test. Both signs lower interchange infimum and supremum; the difference is convex and still increasing in \(h\), so \(h(t)\) is concave. Substituting \(h(t)\) into either expression gives locally DC \(v(t)\). Here the elementary DC composition fact used in both arguments is that a locally Lipschitz convex (or concave) function of finitely many scalar DC functions of one variable is locally DC. Indeed choose a single convex control \(J\) such that \(J\pm f_j\) are convex for all input coordinates \(f_j\). The discrepancy of the inputs from their linear interpolations in sup norm is at most the Jensen gap of \(J\); adding a suitable Lipschitz constant times \(J\) to the convex composition makes it convex. Apply the same argument to the negative of the outer function if concave.

At any \(t\) where both \(h\) and \(v\) are differentiable, every point \((r,x,y)\) of either contact face satisfies
\[
 v'(t)r+x=h'(t).
\]
Indeed the supporting plane inequality for the fixed point remains valid at neighboring parameters, with its chosen side; it is equality at \(t\), so the derivative of the discrepancy is zero. Every line in the plane touching both \(A\) and \(B\) then contains two distinct points on the intersection with this second plane. These planes are independent (their \(y\) coefficients are \(1,0\) and the second has \(x\) coefficient \(1\)). The line is therefore contained in the envelope line
\[
 (r,\ h'(t)-v'(t)r,\ h(t)-t h'(t)+(t v'(t)-v(t))r),\qquad r\in\mathbb R .
\tag{2}
\]
The exceptional parameters are countable, because a convex function on an interval fails to be differentiable at only countably many points. Include their whole support planes in (1).

On bounded compact parameter intervals strictly inside the chart, \(v,h\) are Lipschitz and their right derivatives are of bounded variation. The vector \((t,v(t),h(t),v'_+(t),h'_+(t))\) has bounded variation there, so its image lies in a Lipschitz curve. Explicitly reparametrize by \(t\) plus cumulative total variation; the resulting map is Lipschitz on the range of this strictly increasing parameter, with Lipschitz extension across its gaps. Expression (2), restricted to bounded \(r\), is Lipschitz in this curve parameter and \(r\). Countably many compact intervals and \(r\)-ranges prove the desired cover for the parallel part as well. Together with §2 this proves (1).

