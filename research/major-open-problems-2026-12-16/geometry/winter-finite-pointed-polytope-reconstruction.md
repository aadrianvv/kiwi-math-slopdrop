# Fixed edge lengths and vertex radii give only finitely many convex polytopes

**Theorem.** Fix a finite vertex-labelled graph, a length for each edge, and a distance to one common distinguished point for each vertex. There are only finitely many pointed isometry classes of convex polytopes realizing the data. No assumption is made on the distinguished point: it can lie outside, on the boundary, or in the interior. Dimensions and face lattices need not be specified. This answers **Question 5.12** of Martin Winter, [Rigidity, Tensegrity, and Reconstruction of Polytopes Under Metric Constraints, IMRN 2024](https://academic.oup.com/imrn/article/2024/9/7721/7480215), [§5.8 in the author manuscript](https://wrap.warwick.ac.uk/id/eprint/182244/1/WRAP-rigidity-tensegrity-reconstruction-polytopes-under-metric-constraints-Winter-2023.pdf#page=22). It is finiteness rather than uniqueness, and it does not concern arbitrary graph embeddings.

## 1. A planar face has finitely many possibilities even when its plane moves

Consider a strictly convex vertex-labelled \(m\)-gon, \(m\ge3\), in a plane in some Euclidean space; here strictly convex means the listed vertices are exactly the extreme points, with no straight boundary turns. Fix its cyclic order and positive side lengths \(\ell_i\) from \(i\) to \(i+1\), with indices modulo \(m\), and the **squared** distances \(a_i\) of its vertices to one common point. Let \(t\) be the squared distance of that point to the polygon plane. Center planar coordinates \(v_i\) at its orthogonal projection, and orient the polygon counterclockwise. For
\[
c_i=\frac{a_i+a_{i+1}-\ell_i^2}{2},
\qquad
H_i=\frac{a_i a_{i+1}-c_i^2}{\ell_i^2},
\]
the elementary identities are
\[
|v_i|^2=a_i-t,\quad v_i\cdot v_{i+1}=c_i-t,\quad
\det(v_i,v_{i+1})^2=\ell_i^2(H_i-t). \tag{1}
\]
The at most \(2m\) parameter values \(t\) equal to any \(a_i\) or \(H_i\) are exceptional. At any fixed feasible \(t\), exceptional or not, there are at most \(2^m\) planar shapes with the given labels. In fact the lengths and unsigned angles between consecutive nonzero radial vectors are fixed by (1), and one can choose the turn direction for each and start with one such vector on the positive coordinate axis. If an adjacent pair is collinear the angle is \(0\) or \(\pi\) and adds no ambiguity. At most one \(v_i\) is zero, by distinctness of the vertices, and deleting that one vertex from the cycle leaves a single path of nonzero vectors whose successive angles still determine it in precisely the same way. The known zero vertex is then restored.

At a nonexceptional feasible \(t\), all \(a_i-t,H_i-t\) are positive. Put \(\epsilon_i=\operatorname{sign}\det(v_i,v_{i+1})\) and let \(\theta_i(t)\in(0,\pi)\) be the unsigned angle. On the whole open real interval where the radicals and norms are positive, these unsigned angles are analytic, and
\[
\cos\theta_i(t)=\frac{c_i-t}{\sqrt{(a_i-t)(a_{i+1}-t)}},\qquad
\sin\theta_i(t)=\frac{\ell_i\sqrt{H_i-t}}{\sqrt{(a_i-t)(a_{i+1}-t)}}. \tag{2}
\]
For a fixed sign word \(\epsilon\), closure of the angular increments requires
\[
G_\epsilon(t):=
\prod_{i=1}^m\bigl(c_i-t+\mathrm i\,\epsilon_i\ell_i\sqrt{H_i-t}\bigr)
-\prod_{i=1}^m(a_i-t)=0. \tag{3}
\]
The second product is the product of the denominators in (2) because every \(a_i-t\) appears twice under the square roots and is positive.

## 2. A radical identity would force a zero-area polygon

Work over \(\mathbb C(t)\) and let \(K\) be the field obtained by adjoining \(\sqrt{H-t}\) for the distinct values \(H\) occurring in (1). There are \(s\le m\) of them. They are independent square classes: a nonempty product of distinct \(H-t\) has odd valuation at each corresponding zero \(t=H\), and cannot be a square even over \(\mathbb C(t)\). Thus \(K\) is multiquadratic of degree \(2^s\) and has independent sign flips for the radicals. Equivalently, around a single branch point \(t=H\) analytic continuation flips just that radical, so its coefficient in an identity with rational functions must separately vanish. When using \(G_\epsilon\), choose the field embedding into analytic germs near any regular real parameter in which all the square roots are positive there.

Suppose the element \(G_\epsilon\) in (3) vanishes identically for a sign word realized by a nonexceptional convex polygon. On a real interval around this parameter, by (2) the angular product is identically one, so \(\sum_i\epsilon_i\theta_i(t)\) is constant modulo \(2\pi\) and hence constant. Differentiating the cosine in (2), then dividing by minus the sine, gives
\[
\theta_i'(t)=\frac{1}{2\ell_i\sqrt{H_i-t}}
\left(\frac{a_i-c_i}{a_i-t}+\frac{a_{i+1}-c_i}{a_{i+1}-t}\right).\tag{4}
\]
The numerator in this differentiated expression before simplifying is \(1-\tfrac12(c_i-t)[(a_i-t)^{-1}+(a_{i+1}-t)^{-1}]\), which gives exactly the two terms in (4). The identity \(\sum_i\epsilon_i\theta_i'(t)=0\) in \(K\) and the individual flips show that for each \(H\) the rational coefficient
\[
\sum_{i:H_i=H}\frac{\epsilon_i}{\ell_i}
\left(\frac{a_i-c_i}{a_i-t}+\frac{a_{i+1}-c_i}{a_{i+1}-t}\right)
\]
vanishes identically (the common factor \(1/(2\sqrt{H-t})\) was omitted). Its \(1/t\) coefficient at infinity is
\[
-\sum_{i:H_i=H}\frac{\epsilon_i}{\ell_i}(a_i+a_{i+1}-2c_i)
=-\sum_{i:H_i=H}\epsilon_i\ell_i .
\]
All these signed length sums are therefore zero. But the shoelace formula in the oriented polygon, valid whether or not its projected origin is inside, gives at the given feasible parameter
\[
2\,\operatorname{area}=\sum_i\det(v_i,v_{i+1})
=\sum_H\sqrt{H-t}\sum_{i:H_i=H}\epsilon_i\ell_i=0.
\]
This contradicts nondegeneracy.

It follows that for every sign word with any regular convex realization, \(G_\epsilon\) is a **nonzero** element of \(K\). Its norm to \(\mathbb C(t)\), the product of all radical sign conjugates (signs tied for repetitions of \(H\)), is a nonzero polynomial: the invariant product contains only even powers of each formal radical, after whose squares are replaced by \(H-t\). It has degree at most \(m2^s\), since at infinity each individual factor \(G_\epsilon\) or its conjugate is \(O(|t|^m)\). Every regular feasible \(t\) for that sign word is a zero of this one polynomial by (3). Summing over all \(2^m\) sign words and including exceptional \(t\) shows in particular that **at most \(m4^m+2m2^m\)** labelled face shapes occur. The bound is only for concreteness; nothing relies on sharpness.

## 3. Recover finiteness of the whole polytope

The fixed finite vertex set allows only finitely many candidate face lattices, since each face is determined by its set of vertices. For each candidate, the corresponding planar two-faces have fixed cyclic orders and side lengths, and the fixed vertex radii give the numbers \(a_i\) for each face. Sections 1–2 give finitely many labelled shapes for each two-face independently, so there are finitely many possible tuples of these shapes. Given a tuple, there is at most one unpointed isometry class respecting the labels: apply [Winter's exact Cauchy formulation, Appendix B, Theorem B.1](https://wrap.warwick.ac.uk/id/eprint/182244/1/WRAP-rigidity-tensegrity-reconstruction-polytopes-under-metric-constraints-Winter-2023.pdf#page=23), which uses the face lattice and labelled isometries on every two-face. This theorem in all dimensions is the standard dimension induction from the facet form of Cauchy's theorem. Dimension two is already our planar argument, and segments and points require no Cauchy theorem.

Finally, restore the distinguished point. In any representative of the fixed labelled unpointed polytope, subtract the squared-radius equation at one vertex from the equations at all other vertices. Their differences span the direction space of the affine hull, so the projection of the distinguished point onto the affine hull is uniquely prescribed. One original radius then fixes its perpendicular distance to that affine hull. All directions at that same perpendicular distance are equivalent by Euclidean isometries fixing the entire affine hull pointwise. This proves pointed finiteness even if not assumed that the point lies in the affine hull. Unused ambient directions do not change the metric isometry class. In particular the same argument applies to Winter's prescribed origin and orthogonal congruence.

**Priority checkpoint.** Winter's §5.8 explicitly distinguishes these genuine convex realizations (with all faces planar) from graph-only realizations, which can form continua. The proof uses the existing labelled two-face Cauchy theorem; the new step is the polygon finiteness when the radius center is an arbitrary distance from its supporting plane. Targeted searches for the literal Question 5.12, later papers by Winter, and the indexed Kiwi, Cinna, EulerSolve and Left to Solve results did not find an exact prior answer.