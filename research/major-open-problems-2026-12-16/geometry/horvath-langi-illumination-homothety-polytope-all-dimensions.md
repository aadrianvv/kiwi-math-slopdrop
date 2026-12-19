# An illumination body cannot be homothetic to a polytope in dimension at least three

Let \(P\subset\mathbb R^d\) be a full-dimensional convex polytope, and let
\[
 Q=P^\delta=\{x:\operatorname{vol}_d(\operatorname{conv}(P\cup\{x\}))-\operatorname{vol}_d(P)\le\delta\},
 \qquad \delta>0.
\]
**Theorem.** If \(d\ge3\), then \(Q\) is not any positive homothetic copy of \(P\), including arbitrary centers of homothety. More generally, for any point \(o\in\operatorname{int}P\) and a generic two-plane \(L\) through \(o\), the section \(Q\cap L\) has at least as many sides as \(P\cap L\). On a nonempty open set of such planes the inequality is strict.

This gives the entire polytopal exclusion in dimensions \(d\ge3\) for the illumination case of [Werner–Ye's generalized homothety conjecture (2009 preprint, 2011 publication), §4](https://arxiv.org/pdf/0911.0642#page=15) and [Horváth–Lángi, Question 1 (2022), p.7](https://link.springer.com/content/pdf/10.1007/s10711-022-00673-y.pdf#page=7). Horváth–Lángi's Theorem 7 already proves the \(d=3\) exclusion; the new dimensional scope is \(d\ge4\), and the section-side assertion is stronger even for \(d=3\). Their Lemma 3 is the skeleton observation used below, which we give directly. No classification of planar polygons or nonpolyhedral bodies is claimed.

## 1. Original facet hyperplanes can meet the new boundary only on its skeleton

Write \(H_i=\{x:n_i\cdot x=h_i\}\) for the facet planes of \(P\), with unit outward normals, and \(A_i>0\) for the corresponding facet areas. Decompose the hull added by an exterior point into the pyramids coned from its visible facets (their interiors are disjoint, by following each ray from the apex to its first point of \(P\)). This gives the positive hinge formula
\[
 J(x)=\operatorname{vol}_d(\operatorname{conv}(P\cup\{x\}))-\operatorname{vol}_d(P)
      =\frac{1}{d}\sum_i A_i(n_i\cdot x-h_i)_+ .
\]
Thus \(Q=\{J\le\delta\}\) is polyhedral, and \(P\subset\operatorname{int}Q\) because \(J\) is continuous and vanishes on \(P\). It is bounded: if \(P\) contains a ball of radius \(a>0\) about \(o\), the cone from a point \(x\) to its equatorial \((d-1)\)-disk perpendicular to \(x-o\) lies in the enlarged hull and has volume growing linearly in \(\|x-o\|\). So \(Q\) is a polytope, and \(J=\delta\) on its boundary.

No \(H_i\) meets the relative interior of a facet \(F\) of \(Q\). Otherwise \(H_i\ne\operatorname{aff}F\), since \(H_i\) meets \(P\subset\operatorname{int}Q\). At any intersection in the relative interior of \(F\), restrict \(J\) to a short segment in \(F\) transverse to \(H_i\), with the intersection in its interior. The hinge from \(H_i\) has a strictly positive slope jump; every other hinge has nonnegative slope jump. This contradicts constancy on \(F\). Hence \(H_i\cap\partial Q\) is contained in the union of the ridges of \(Q\), with their lower-dimensional faces.

## 2. At most two original facet hyperplanes per section vertex

Translate \(o\) to zero. Choose the central two-plane \(L\) transverse to the direction spaces of the affine spans of every ridge of \(P,Q\), and to those of every nonempty \(H_i\cap H_j\), \(i\ne j\). Also require \(L\) to avoid the affine spans of all faces of \(Q\) of codimension at least three, and every nonempty intersection \(H_i\cap\operatorname{aff}R\) not containing \(\operatorname{aff}R\), where \(R\) is a ridge of \(Q\). These are generic conditions: the first finitely many direction spaces have dimension at most \(d-2\), and every affine space in the second list misses \(o\) and has dimension at most \(d-3\), so its linear span with \(o\) has dimension at most \(d-2\). Avoiding nonzero intersection with such finitely many linear spaces is open dense and has full Grassmannian measure.

Now every endpoint of \(H_i\cap(Q\cap L)\), when \(H_i\) cuts the interior of \(Q\cap L\), lies in the relative interior of a ridge \(R\) of \(Q\), by §1 and genericity. The independent restrictions to \(L\) of the two supporting facet normals at \(R\) ensure it is a vertex of \(Q\cap L\): their joint kernel in \(L\) is \(L\cap\operatorname{dir}R=\{0\}\). Moreover any original \(H_j\) through such a vertex must contain \(\operatorname{aff}R\), by the second avoidance condition.

There are at most two such \(H_j\) containing \(\operatorname{aff}R\). Orthogonally project along \(\operatorname{dir}R\) to its two-dimensional orthogonal complement. All \(H_j\) containing \(\operatorname{aff}R\) give distinct supporting lines of the projected \(P\) through the point \(p\) which is the projection of \(\operatorname{aff}R\). This point is outside the projected \(P\), since \(\operatorname{aff}R\) lies in a supporting plane of \(Q\), hence misses \(P\subset\operatorname{int}Q\), and \(\operatorname{aff}R\) is the entire fiber above \(p\). There are at most two supporting lines of a planar convex body through an exterior point, the two extremal directions of its cone of rays from that point.

## 3. Count the cuts, and produce a strict one

Let \(m\) be the number of sides of \(P\cap L\); since distinct \(H_i\cap L\) cannot overlap in a line by transversality, each side corresponds to a distinct original facet hyperplane. Each of these planes cuts through the interior of \(Q\cap L\), since a point on the inner side lies there. Their intersection segments with \(Q\cap L\) have two distinct endpoint vertices each. All other original \(H_j\) cutting through the interior of \(Q\cap L\) also contribute two endpoint vertices each. By §2 a vertex has at most two incidences in this census. Consequently
\[
  \#\operatorname{sides}(Q\cap L)\ \ge\
  \#\{i:H_i\text{ cuts the interior of }Q\cap L\}\ \ge\ m .
\]

Fix any original facet plane \(H_i\), and choose \(x\in H_i\cap\operatorname{int} Q\) outside \(P\cap H_i\). It exists because the compact facet \(P\cap H_i\) is contained in the relatively open \(H_i\cap\operatorname{int}Q\). Since \(\dim H_i=d-1\ge2\), strict separation in \(H_i\) provides a line through \(x\) disjoint from the facet (take its direction in the kernel of a separating linear functional on \(H_i\)). Span this line with \(o\notin H_i\) to obtain a two-plane \(L_0\). Its intersection with \(H_i\) is that line, so \(L_0\) misses the facet, yet \(H_i\) cuts through the interior of \(Q\cap L_0\) near \(x\). Both conditions persist on a neighborhood of \(L_0\) in the central Grassmannian: the facet is compact and disjoint from \(L_0\), and the cut is certified by two points of \(L_0\cap\operatorname{int}Q\) strictly on opposite sides of \(H_i\). For all generic planes in that neighborhood the extra plane \(H_i\) yields strict side-count inequality. The generic conditions are open, so this gives the stated nonempty open set.

If \(Q\) were a positive homothetic copy of \(P\), \(P\subset\operatorname{int}Q\) forces the factor \(>1\) and the homothety center to lie in \(\operatorname{int}P\): after translating that center to zero, \(h_Q=\mu h_P>h_P\) in every direction. Taking \(o\) at this center would make every central planar pair of sections homothetic with equal side counts, contradicting the strict section above.

For the original homothetic-hull formulation \(0\le\lambda<1\), [Horváth–Lángi, Lemma 2](https://link.springer.com/article/10.1007/s10711-022-00673-y) identify nonminimal sublevel sets with \((1-\lambda)\) times positive illumination bodies. The qualifier matters: their minimal sublevel set \((1-\lambda)P\) is always homothetic and is not included in the theorem. Searches for the higher-dimensional polytopal conclusion and the central-section mechanism located the above dimension-three prior, but no exact prior for the new scope.
