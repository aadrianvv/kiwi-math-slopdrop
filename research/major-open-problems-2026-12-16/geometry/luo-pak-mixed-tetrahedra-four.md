# The missing-edge dihedral angle can give four tetrahedra

Research draft, December 18, 2026.

**Theorem.** Prescribe five edge lengths of a labelled Euclidean tetrahedron and the interior dihedral angle at the sixth, unmeasured edge. There are at most four congruence classes of nondegenerate tetrahedra with the prescribed data. The bound is attained by four *unlabelled-noncongruent* tetrahedra on an open set of data. The same assignment of five lengths and one angle also has nontrivial infinitesimal flexes at other nondegenerate tetrahedra. In particular [Luo–Pak's OWR 2009 Problem 12](https://publications.mfo.de/bitstream/handle/mfo/3103/OWR_2009_02.pdf?isAllowed=y&sequence=1#page=36) has a negative answer even for tetrahedra with only one angle constraint. The sharp finite multiplicity answers the single-angle tetrahedral case of [Winter's 2024 Question 5.10, p. 21–22](https://wrap.warwick.ac.uk/id/eprint/182244/1/WRAP-rigidity-tensegrity-reconstruction-polytopes-under-metric-constraints-Winter-2023.pdf#page=21). We do not claim a finite multiplicity bound for arbitrary triangulated convex 3-polytopes or arbitrary mixes.

The OWR report already notes that *some* mixed assignments fail global rigidity, and [Pak's 2010 notes, Exercise 33.9(b)–(c)](https://www.math.ucla.edu/~pak/geompol8.pdf#page=306) give a different task with three lengths incident at a vertex and three complementary angles. Thus general mixed *global* nonuniqueness is not claimed as new. At five lengths and one angle, the familiar hinge formula gives uniqueness if the angle is at the edge **opposite** the missing edge (for example the symbol-calculus construction in [this tetrahedron figure and formula](https://arxiv.org/pdf/1105.4220#page=11)); it does not address the question here, where the prescribed angle is at the missing edge itself. Targeted searches found no earlier sharp four-fold bound or the one-angle infinitesimal obstruction.

[Wirth and Dreiding (2014), Theorem 1](https://doi.org/10.1007/s10910-014-0342-0) give an equivalent determinantal dihedral-angle formula. Our claim is the sharp multiplicity and rigidity obstruction, not priority for expressing an angle by lengths.

## 1. A nonzero quartic gives the universal bound

Let \(AB\) be the missing edge, and write \(x=|AB|^2>0\), \(t=|CD|\), and for \(i=C,D\) put
\[
 A_i=\frac{|Ai|^2+|Bi|^2}{2},\qquad c_i=\frac{|Ai|^2-|Bi|^2}{2}.
\]
Place \(A=(-\sqrt x/2,0,0)\), \(B=(\sqrt x/2,0,0)\). The axial coordinate of \(i\) is \(c_i/\sqrt x\), and its squared radial distance is
\[
 r_i^2=A_i-x/4-c_i^2/x,\qquad Q_i(x)=x r_i^2=A_i x-x^2/4-c_i^2.
\]
Both radial distances are positive for a nondegenerate tetrahedron. The interior dihedral angle \(\theta\in(0,\pi)\) at \(AB\) is precisely the angle between the two radial rays from the line \(AB\) to \(C,D\): in a perpendicular cross-section near an interior point of \(AB\), the inward half-planes of the adjacent faces bound that wedge. Taking the squared distance between \(C\) and \(D\) gives
\[
 \cos\theta =
 \frac{N(x)}{2\sqrt{Q_C(x)Q_D(x)}},
 \qquad
 N(x)=(A_C+A_D-t^2)x-x^2/2-2c_Cc_D.                                               \tag{1}
\]
Consequently \(x\) is a root of
\[
 N(x)^2-4\cos^2\theta\, Q_C(x)Q_D(x)=0.
\]
The coefficient of \(x^4\) is \((1-\cos^2\theta)/4>0\), so there are at most four real roots. Squaring does not increase the claimed bound; to recover exact candidates one retains roots with \(x>0\), \(Q_C,Q_D>0\), and the signed equation (1). Conversely these conditions realize the prescribed data by placing the radial rays at the specified angle; the two possible choices of its orientation give congruent tetrahedra through a reflection. Six edge lengths determine a labelled Euclidean tetrahedron up to isometry, so the number of distinct \(x\)'s bounds the number of congruence classes.

## 2. Four distinct simple branches and an infinitesimal flex

Fix
\[
 C=(-1/2,0,0),\quad D=(1/2,0,0),\quad A=(1,2,0),\quad
 B_\phi=(1,\cos\phi,\sin\phi),\qquad 0<\phi<\pi .
\]
Every convex hull here is a nondegenerate tetrahedron (the first three points form a noncollinear triangle in \(z=0\), the fourth has positive third coordinate). The five fixed squared edge lengths are \(AC^2=25/4\), \(AD^2=17/4\), \(BC^2=13/4\), \(BD^2=5/4\), \(CD^2=1\), and \(x=AB_\phi^2=5-4\cos\phi\) runs monotonically over \((1,9)\). In (1) we have \(c_C=c_D=3/2\), and putting
\[
 k(x)=r_D^2=\frac{11-x-9/x}{4},\qquad r_C^2=k(x)+2
\]
gives
\[
 \cos\theta_{AB}(x)=\frac{2k(x)+1}{2\sqrt{k(x)(k(x)+2)}}=:F(k(x)).
\]
The values of \(k\) at both flattened endpoints are \(1/4\); it rises strictly to \(5/4\) at \(x=3\) and then strictly falls. The derivative
\[
 F'(k)=\frac{k-1}{2[k(k+2)]^{3/2}}
\]
has its only zero at \(k=1\) in this interval. So \(F\) falls strictly from \(1\) to \(\sqrt3/2\) on \([1/4,1]\), then rises strictly to \(7/\sqrt{65}\) on \([1,5/4]\). The rational value \(13/15\) lies strictly between \(\sqrt3/2\) and \(7/\sqrt{65}\), as follows by squaring. It gives exactly two distinct \(k\)'s strictly between the endpoints and not equal to 1, and each has two preimages \(x\) strictly inside \((1,9)\), all distinct. The signed cosine derivative is nonzero at all four of these preimages. As the five fixed lengths and the angle vary in a small open neighborhood of these data, the four simple roots persist by the implicit function theorem applied to (1); all strict positivity conditions persist. No further root can appear by the quartic bound. Since the four length multisets differ by their one added value \(\sqrt x\), even unlabelled congruence is impossible.

For infinitesimal rigidity, take \(x=3\) in the same family, corresponding to \(\phi=\pi/3\). We have \(k'(3)=0\), so the derivative of the dihedral angle at \(AB\) vanishes. The other five lengths are exactly fixed along the hinge; \(x'(\phi)=4\sin\phi\ne0\), so the velocity is not an infinitesimal ambient isometry. This is a genuine failure of the linearized mixed system at a strictly convex tetrahedron. It is **not** a continuous deformation with all six mixed data constant: the quartic in §1 excludes any such deformation for this assignment.

Both obstructions persist for arbitrarily large simplicial convex 3-polytopes with only one prescribed angle, as existence statements rather than an upper multiplicity statement. In the four configurations just constructed, the face \(ACD\) is identical and its outward side is the same. A point placed sufficiently near a relative interior point of \(ACD\), just outside its supporting plane, is strictly below all the other facet planes of all four configurations, by continuity and the finite strict gaps. Stack it there simultaneously. The convex hull adds three triangular faces in place of \(ACD\), the only new edges join fixed vertices, and neither face incident to \(AB\) changes. Declare all new edges length-constrained. Repeat on any common new facet. The same operation applied at the infinitesimally flexible configuration keeps the added points fixed along a neighborhood of the hinge curve, by strictness at each stacking step, and hence preserves the infinitesimal obstruction. For the four discrete solutions, all additional edge lengths are fixed across the realizations, so unlabelled noncongruence persists by edge multisets.
