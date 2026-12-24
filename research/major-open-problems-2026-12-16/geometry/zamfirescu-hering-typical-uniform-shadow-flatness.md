# Uniform flat shadows at common scales on a typical convex body

**Source and scope.** Hering's second conjecture, from Oberwolfach 1986, is recorded by [T. Zamfirescu, *On Two Conjectures of Franz Hering About Convex Surfaces*, 1991, printed pp. 171–180](https://link.springer.com/content/pdf/10.1007/BF02574683.pdf). It asks for an exterior viewpoint at distance at most one and a hyperplane such that the maximal shadow distance to the hyperplane is arbitrarily small compared with the viewpoint's distance to it. Bárány's general counterexample, Zamfirescu's positive-curvature theorem, and the semicontinuity of the shadow multifunction are already in that paper. Zamfirescu asks in his last-page Problem 2 whether the assertion holds for typical bodies. We give a Baire-category argument, using those two geometric ingredients, which makes the conclusion simultaneous at every point and one common sequence of distances. We also record a \(C^{1,1}\) sufficient condition and a separate facet condition. The general \(C^1\) question (his Problem 1) is not claimed.

For a convex body \(K\subset\mathbb R^d\), \(d\ge2\), let
\[
 \Sigma_K(x)=\{y\in K:\operatorname{aff}\{x,y\}\cap\operatorname{int}K=\varnothing\}
 \qquad(x\notin K).
\]
Let \(\mathcal N(K)\) consist of pairs \((p,u)\) with \(p\in\partial K\) and \(u\) an outward unit support normal at \(p\). There is a residual set of convex bodies in the Hausdorff metric such that for each such body there exist distances \(t_j\downarrow0\) with
\[
 \sup_{(p,u)\in\mathcal N(K)}\ \sup_{y\in\Sigma_K(p+t_j u)}
 \frac{|\langle y-p,u\rangle+t_j|}{2t_j}\ \longrightarrow\ 0 .
 \tag{1}
\]
The comparison hyperplane here is the one parallel to the supporting plane at \(p\), at inward distance \(t_j\); the viewpoint-to-hyperplane distance is \(2t_j\). The viewpoint-to-body distance is exactly \(t_j\) by support, so this meets the additional bound in the original question.

## 1. The uniform Baire argument

For fixed \(t>0\), call the double supremum in (1) \(E_t(K)\). It is upper semicontinuous as a function of \(K\). Indeed, along \(K_i\to K\) in the Hausdorff metric, choose maximizing triples \((p_i,u_i,y_i)\) (or approximate maximizers), and pass to a convergent subsequence. Compactness of the common bounding ball and of the unit sphere gives limits \(p,u,y\). The support equality \(\langle p_i,u_i\rangle=h_{K_i}(u_i)\) passes to the limit, so \((p,u)\in\mathcal N(K)\). Write \(x_i=p_i+t u_i\), so \(x_i\to x=p+t u\) and \(x_i,y_i\) stay at least \(t\) apart. If the limiting line \(\operatorname{aff}\{x,y\}\) met \(\operatorname{int}K\), a point on it and a fixed small ball around that point would stay in the interiors of nearby \(K_i\), after decreasing the radius. This follows by uniform convergence of support functions. The corresponding points of the approximating lines would then meet \(\operatorname{int}K_i\), a contradiction. Thus the limiting triple is admissible and bounds the upper limit. This applies to both the shadow and the support normal in the same compactness argument.

For \(C^2\) bodies of positive Gauss curvature, \(E_t(K)\to0\). Here is a direct proof that makes the uniformity explicit. Use orthogonal coordinates at \(p\), with \(p=0\) and outward normal the last unit vector. In these coordinates the surface is locally a graph \((w,-f_p(w))\) with
\[
 f_p(w)=\tfrac12 w^\top A_p w+o(|w|^2),\qquad
 \nabla f_p(w)=A_p w+o(|w|),\qquad A_p\succeq\kappa\,\mathrm{Id}
 \tag{2}
\]
for a fixed \(\kappa>0\). By the compact \(C^2\) surface, the remainders are uniform in \(p\): use finitely many graph charts, rotate their tangent frames in overlapping neighborhoods, and use uniform continuity of their second derivatives on smaller compact charts. The shadow contacts approach their respective \(p\) uniformly as \(t\to0\). Otherwise take a convergent sequence of counterexample contacts and of normals to supporting hyperplanes containing their sightlines. Such a supporting hyperplane exists by separating the line from the open interior of \(K\). The limiting hyperplane supports at both limiting points \(p,y\); uniqueness of the normal and strict convexity force \(y=p\), a contradiction.

Thus the contacts are in (2). At \(x=(0,t)\), the equation for the tangent plane at \(y=(w,-f_p(w))\) to contain \(x\) is
\[
 t=w\cdot\nabla f_p(w)-f_p(w).
\]
It follows that \(|w|^2=O(t)\) uniformly and \(f_p(w)=t+o(t)\) uniformly. This proves \(E_t(K)\to0\); it is the compact, uniform version of Zamfirescu's local positive-curvature argument.

For each integer \(j\ge1\), the set
\[
 \bigcup_{0<t<1/j}\{K:E_t(K)<1/j\}
\]
is open by upper semicontinuity and dense by the Hausdorff density of \(C^2\) positive-curvature convex bodies (smooth support convolution followed by addition of a small Euclidean ball). The space of convex bodies with nonempty interior is Baire: it is an open subset of the complete Hausdorff space of all nonempty compact convex sets. The countable intersection gives (1), with a decreasing subsequence of the chosen distances if needed. In particular, no appeal to positivity of the Gauss curvature of a typical body is made; density is used separately at each scale.

## 2. Two further sufficient conditions for the existential statement

If \(\partial K\) is \(C^{1,1}\), its Gauss map is Lipschitz in a finite collection of compact graph charts and onto the unit sphere. By the area formula it has positive tangential Jacobian on a set of positive surface measure. Choose a point of that set where the first derivative of the local graph gradient exists (Rademacher). In tangent coordinates, convexity and the positive Jacobian give a positive-definite derivative \(A_p\), and both expansions in (2) hold at this one point. Its supporting face is a singleton: a second point in the same plane would create a segment contradicting positive definiteness near \(p\). The same localization and tangent equation give the conclusion at this one point. No assertion is made for a general continuous Gauss map, since the area-formula inference would not be justified.

If \(K\) has a facet \(F\), choose \(p\in\operatorname{relint}F\), with its unique support normal \(u\), and \(\rho>0\) so that \(F-p\) contains the radius-\(\rho\) ball in \(u^\perp\). For \(x=p+t u\), let \(y\) be any shadow contact and choose an outward unit normal \(n=q+\nu u\), \(q\perp u\), to a support plane containing \(x,y\). As \(t\to0\), all such normals tend uniformly to \(u\) and \(d(y,F)\to0\) uniformly: any subsequential limit supports at \(p\), hence is \(u\), and also supports at the limiting \(y\). For small \(t\), \(\nu>0\), and
\[
 h_{K-p}(n)=t\nu,\qquad
 t\nu\ge h_{F-p}(q)\ge\rho|q|.
\]
Writing the support equality at \(y\) and bounding \(q\cdot(y-p)\) by \(h_{F-p}(q)+|q|d(y,F)\) gives
\[
 0\le -\langle y-p,u\rangle
 \le \frac{|q|}{\nu}\,d(y,F)=o(t)
\]
uniformly. Now use the facet plane itself rather than the inward-shifted plane in (1). This argument requires no smoothness of \(K\).