# Analytic convex surfaces of constant antipodal distance without rotational symmetry

**Theorem.** There are real-analytic, strictly convex, centrally symmetric surfaces in \(\mathbb R^3\) on which the intrinsic distance between opposite points is constant, and whose full isometry group consists of the identity and central reflection. In particular they are not surfaces of revolution. Such examples arise from arbitrarily small analytic metric perturbations of the round sphere; indeed the construction has infinitely many independent analytic parameters. Every point's unique farthest point on these surfaces is its centrally opposite point.

This answers the explicit existence question in Cerdán–Schnell–Segura Gomis, [*On a relative isodiametric inequality for centrally symmetric, compact, convex surfaces*, Beiträge Algebra Geom. 54 (2013), 277–289, Remark 5](https://f-n.hszg.de/fileadmin/Redakteure/Fakultaeten/Mathematik-und-Naturwissenschaften/hochschullehrer_innen/schnell/rel_isodiam.pdf#page=5), [DOI](https://doi.org/10.1007/s13366-012-0123-5). Their examples and Vîlcu's family in [*On two conjectures of Steinhaus*, §3 and Theorem 9](https://www.imar.ro/~purice/Inst/2013/CVilcu/Vilcu_Geom_Dedicata.pdf#page=8) are rotational; they specifically ask for a nonrotational example with the same constant-distance property. This does not claim originality for the unique-farthest-point condition alone; Vîlcu already established it for other nonspherical bodies. Targeted searches for the relative-isodiametric question and nonrotational examples of constant antipodal distance have not located an earlier matching example.

## 1. A metric that keeps antipodal distances unchanged

On the unit sphere with ambient coordinates \((x,y,z)\), let \(g_0\) be the round metric, \(\omega=x\,dy-y\,dx\), and \(J(p)=-p\). For an even positive analytic \(F\) set
\[
 g_\epsilon=g_0+\epsilon F\,\omega\otimes\omega,\qquad \epsilon>0.
\tag{1}
\]
All terms are globally analytic, including at either pole \(N=(0,0,1)\), \(S=-N\). The involution \(J\) preserves \(g_\epsilon\). For small \(\epsilon\), the curvature remains strictly positive by \(C^2\)-closeness to \(g_0\) on the compact sphere.

Use colatitude \(s\) and longitude \(\theta\) away from the poles. Then
\[
 g_\epsilon=ds^2+\bigl(\sin^2s+\epsilon F(s,\theta)\sin^4s\bigr)d\theta^2.
\tag{2}
\]
Every meridian has exactly its round length, and \(g_\epsilon\ge g_0\). The two round meridian semicircles (through \(N\) or \(S\)) from any nonpolar \(p\) to \(Jp\) have length \(\pi\) in \(g_\epsilon\); the same is true of every pole-to-pole meridian. Thus \(d_{g_\epsilon}(p,Jp)=\pi\). For two arbitrary nonpolar points with colatitudes \(s_1,s_2\), the two pole routes give
\[
 d_{g_\epsilon}(p,q)\le \min(s_1+s_2,\,2\pi-s_1-s_2)\le\pi.
\]
If \(s_1+s_2=\pi\) but their longitudes do not differ by \(\pi\), the north-pole route has a corner with distinct incoming and outgoing unit tangent directions; it is not a minimizing geodesic in the smooth metric, so the inequality is strict. Polar endpoint cases follow from the same meridian distance to the pole. Equality is therefore possible exactly at antipodal pairs.

There are infinitely many minimizing geodesics from \(N\) to \(S\). Conversely, a minimizing curve from a nonpolar point to its antipode also has round length \(\pi\), since \(g_\epsilon\ge g_0\) and the endpoints are round-antipodal. It must be a round great semicircle. Equality of the two lengths forces \(\omega\) to vanish along its tangent, because \(F>0\). On any interval away from the poles, this is exactly longitude constancy. Thus its great circle is the meridian through that point and there are exactly two minimizing semicircles. In particular \(\{N,S\}\) is an intrinsically distinguished pair.

## 2. Exactly the desired isometries

Take
\[
 F(x,y,z)=3+(x^2-y^2)+z(x+2y)>0.
\tag{3}
\]
Indeed \(x^2-y^2\ge-1\) and \(|z(x+2y)|\le\sqrt5/2\). Any isometry of \(g_\epsilon\) permutes \(\{N,S\}\) by the preceding intrinsic characterization using the unique farthest point. Composing with \(J\) if needed, assume it fixes the poles. The distance from \(N\) to a point is exactly its colatitude \(s\), and the unique minimizing path from \(N\) to a nonpolar point is its round meridian arc, by the same equality under \(g_\epsilon\ge g_0\) (now the round path is unique). Thus the isometry has the form \((s,\theta)\mapsto(s,\varphi(\theta))\). By (2), dividing the angular metric coefficient by \(\sin^2s\) and letting \(s\downarrow0\) shows that \((\varphi')^2=1\). Consequently \(\varphi(\theta)=\theta+c\) or \(-\theta+c\). It must preserve \(F(s,\theta)\) at every latitude. At the equator \(F=3+\cos(2\theta)\), leaving just \(\varphi\in\{\theta,\theta+\pi,-\theta,\pi-\theta\}\). At a latitude with \(s\notin\{0,\pi/2,\pi\}\), the term
\(\cos s\sin s(\cos\theta+2\sin\theta)\) in (3) excludes every remaining choice except the identity. Thus the full isometry group of \(g_\epsilon\) is \(\{1,J\}\).

For the multi-parameter version, add to \(F\) a sufficiently small even analytic function of the form
\[
   z^2(z^2-1/4)^2 G(x,y,z)
\]
with \(G\) even. Positivity of \(F\) and curvature positivity persist under the stated smallness (say a sufficiently small \(C^2\) ball of such perturbations at a fixed sufficiently small \(\epsilon>0\)). The two tests in this proof still work at \(z=0\) and \(z=1/2\), respectively. The same tests for an isometry between two such metrics force it, after any polar swap is removed by \(J\), to be the identity. Distinct functions \(G|_{\mathbb S^2}\) therefore give distinct isometry classes: equality in (2) forces their equality on an open dense set. Already the spaces of even polynomial \(G|_{\mathbb S^2}\) have unbounded finite dimension.

## 3. Strictly convex Euclidean realization

By the analytic solution of the Weyl embedding problem (Hans Lewy, [*On the existence of a closed convex surface realizing a given Riemannian metric*, PNAS 24 (1938), 104–106](https://doi.org/10.1073/pnas.24.2.104)), the strictly positively curved analytic metric (1) has an analytic convex isometric embedding in \(\mathbb R^3\). Smooth existence also follows from [Nirenberg (1953)](https://doi.org/10.1002/cpa.3160060303). By global rigidity of closed strictly convex surfaces (Cohn-Vossen, *Zwei Sätze über die Starrheit der Eiflächen*, Göttingen Nachrichten (1927), 125–134; or Pogorelov's more general rigidity theorem), the intrinsic isometry \(J\) is the restriction of an ambient Euclidean isometry of the resulting convex body. Move the body's volume centroid to the origin, so this ambient isometry is linear orthogonal. Its square fixes the whole embedded surface pointwise, so is the identity on \(\mathbb R^3\) because the body is full-dimensional. If it had a nonzero fixed vector, the ray in that direction from the interior centroid would hit the boundary in a fixed point, contrary to freeness of \(J\). Thus it is \(-I\). The full intrinsic and extrinsic isometry groups are exactly the indicated two elements; in particular no circle of rotations can preserve the surface. Section 1 supplies the claimed distances, without needing an additional characterization of diameter-realizing pairs.
