# Congruent maximal hyperplane sections force a ball in odd ambient dimension

**Research draft, 19 December 2026.** [Ryabogin–Yaskin–Zvavitch, §4, Question 5](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=5), [2012 online / 2013 proceedings, pp. 327–337](https://doi.org/10.1007/978-1-4614-4565-4_26), ask whether a body whose maximal-volume hyperplane sections are all congruent must be a ball. We answer affirmatively for **every odd ambient dimension \(d\ge3\)**, in particular dimension three, with no regularity or strict convexity. This is separate from their Question 4 on volume and unsigned offset data. We do not settle Question 5 in general even dimension.

The prior theorem of [Schneider (1980)](https://doi.org/10.1112/blms/12.1.52) concerns sections through a *common point*. The tangent-family method for such sections is classical (Hadwiger, Gromov, Mani; see [Montejano's survey, §3](https://ems.press/content/book-chapter-files/28269?nt=1#page=3)). The pair-coverage property used below also follows from [Makai–Vrećica–Živaljević (2001), Theorem 6](https://doi.org/10.1007/s004540010070) by applying the common-maximal-section theorem to the body and two balls centered at the prescribed points. We give a direct argument using the unique continuous maximizing family, without assuming that the planes have a common point.

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge3\) odd, be a full-dimensional compact convex body. For each unit vector \(u\), select a section of maximal \((d-1)\)-volume among all affine hyperplanes perpendicular to \(u\). If the selected sections are mutually congruent, then \(K\) is a Euclidean ball. Allowing an arbitrary choice when there is a tie does not change the conclusion.

## 1. Uniqueness and continuity without boundary regularity

Write \(m=d-1\), \(H(u,t)=t u+u^\perp\), and \(C(u,t)=K\cap H(u,t)\). The hypothesis implies that the largest \(m\)-volume \(A>0\) is the same in every direction. This alone implies the maximizing height in each direction is unique.

Indeed, suppose \(t_-<t_+\) both attain \(A\) in direction \(u\). Translate the slices into \(u^\perp\); their midpoint Minkowski combination is contained in the intermediate slice after translating back. The two slices are full-dimensional in their planes, and Brunn–Minkowski implies their midpoint combination has measure at least \(A\). Since the intermediate slice has measure at most \(A\), equality and the equal endpoint volumes imply that the two slices are translates. Write \(C(u,t_+)=C(u,t_-)+v\) with \(u\cdot v=t_+-t_->0\). Then \(K\) contains the entire oblique prism
\[
 P=S+[-1/2,1/2]v,\qquad S=C(u,t_-)+v/2 .
\]
Choose \(c\in S\) and a unit vector \(u'\) arbitrarily close to \(u\) with \(0<|u'\cdot v|<|u\cdot v|\) (if \(v\) is parallel to \(u\), any small nonzero tilt works). For \(x\in S\) put \(T(x)=x-v\,u'\cdot(x-c)/(u'\cdot v)\). The coefficient of \(v\) tends uniformly to zero as \(u'\to u\), since \(S\) is compact and \(u\cdot(x-c)=0\). Thus the entire image \(T(S)\) lies in \(P\cap(c+(u')^\perp)\) for small enough tilt. Its \(m\)-dimensional Jacobian is \(|u\cdot v|/|u'\cdot v|\): adjoining \(v\) as the last vector to an \(m\)-dimensional parallelepiped leaves the ambient determinant unchanged by the projection along \(v\). The image therefore has volume \(>A\), a contradiction.

Write \(t(u)\) for the unique maximizing height and \(C_u=C(u,t(u))\); in particular \(t(-u)=-t(u)\), \(C_{-u}=C_u\). To see continuity, if \(u_j\to u\), take a subsequence so that the bounded \(t(u_j)\) converge to \(t'\), and \(C_{u_j}\) have a Hausdorff limit \(C'\subset K\), by compactness of nonempty compact subsets of \(K\). Then \(C'\subset C(u,t')\). Isometries tending to the identity align the translated hyperplanes, so continuity of \(m\)-volume on convex compact sets in a fixed \(m\)-plane gives \(\operatorname{vol}_m C'=A\). Hence \(t'=t(u)\); and a proper closed convex subset of a full-dimensional convex body cannot have the same volume, giving \(C'=C_u\). This proves continuity for the entire sequence, including possible supporting-plane configurations. The centroids \(c(u)\) of the sections also vary continuously, using the same aligned volume convergence and first moments.

## 2. Tangent congruence and the even-sphere obstruction

The centered section \(C_u-c(u)\) is a convex body in \(u^\perp=T_u S^m\) and is orthogonally congruent to a single body \(B\subset\mathbb R^m\) centered at zero. Orient \(S^m\) and use positively oriented orthonormal local frames. In each frame the shape is in the \(SO(m)\)-orbit of \(B\) or that of its mirror image. These two compact orbits either coincide or are disjoint. Since oriented frame changes preserve each orbit, continuity and connectedness show that globally only one orbit is used; replace \(B\) by its mirror if necessary.

Let \(G=\{g\in SO(m):gB=B\}\), a closed subgroup. The orbit in the Hausdorff metric is homeomorphic to \(SO(m)/G\) by compactness. The principal bundle \(SO(m)\to SO(m)/G\) has continuous local sections, so one can choose local oriented tangent frames that send \(B\) to \(C_u-c(u)\). They have transitions in \(G\). The resulting \(G\)-bundle is trivial over each closed hemisphere, giving a clutching map \(g:S^{m-1}\to G\) along the equator.

If \(G\) is not transitive on the unit sphere in \(\mathbb R^m\), choose a unit vector \(w\) in the frame on the northern hemisphere. In the southern frame the boundary values of this constant vector lie in the proper orbit \(G w\), and hence miss a point of \(S^{m-1}\). They are nullhomotopic and extend as a continuous unit vector over the southern hemisphere. This gives a nowhere-zero tangent field on \(S^m\), impossible because \(m\) is even and its Euler characteristic is 2. Equivalently, the clutching evaluation cannot have the required nonzero Euler degree if its image misses a point. Thus \(G\) is transitive, \(B\) is a ball, and every maximal section is an \(m\)-ball of a common radius \(R>0\).

## 3. Two points in one maximizing plane

The following part works in every ambient dimension \(d\ge3\). For any distinct \(x,y\in K\), restrict the continuous odd function \(u\mapsto u\cdot x-t(u)\) to the connected sphere \(S^{d-1}\cap(x-y)^\perp\). There is a zero, at which both \(x\) and \(y\) lie in \(C_u\). If these slices are all balls of radius \(R\), it follows that \(\operatorname{diam}K\le2R\).

Fix a normal \(u\). For \(w\in u^\perp\), the ball \(C_u\subset K\) gives
\[
    h_K(w)\ge w\cdot c(u)+R|w|,\qquad
    h_K(-w)\ge -w\cdot c(u)+R|w| .
\]
The diameter bounds their sum by \(2R|w|\), so both inequalities are equalities. Consequently \(w\mapsto h_K(w)-R|w|\) is linear on every linear hyperplane. Each pair of vectors spans at most a two-dimensional space contained in some such hyperplane; therefore this difference is globally linear. Thus \(K\) is a translate of \(R B^d\), proving the claim.
