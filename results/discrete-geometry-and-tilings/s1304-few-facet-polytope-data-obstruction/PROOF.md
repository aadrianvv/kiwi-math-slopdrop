# Few facets do not make moments or central sections identify polytopes stably

**Scope and primary source.** Section 10(1) and (2) of [Patrick Spencer's September 2013 AIM problem list, pp. 5–6](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=5) ask two distinct questions. First, is the map from a \(d\)-polytope with \(d^t\) facets to its first \(k(t)\) uniform moment tensors injective, with \(k(t)\) independent of \(d\)? Second, for an isotropic centrally symmetric \(d\)-polytope with at most \(d^t\) facets, does simultaneous absolute error at most \(d^{-t'(t)}\) in the relative central section function \(|P\cap u^\perp|_{d-1}/|P|_d\) force Hausdorff error at most \(1/10\)? The same section asks for polynomial-in-dimension reconstructions, including from sample estimates for (1) and a noisy section oracle for (2). We give a common explicit negative witness but distinguish exact moment noninjectivity from failure of noisy section stability. The polynomial facet budget is also explicit in [Rademacher’s presentation from the same workshop](https://www.math.ucdavis.edu/~lrademac/presentations/paloalto2013.pdf#page=18). Section 5 gives an additional linear-facet result.

**Theorem.** Fix an integer \(t\ge2\). For every sufficiently large even dimension \(d\) there are noncongruent origin-symmetric \(d\)-polytopes \(P,Q\), each with exactly \(d^t\) facets, with the following properties:
1. The uniform distributions on \(P,Q\) have covariance the identity, and have identical moment tensors through order \(2\lfloor\sqrt d/40\rfloor-1\).
2. \(d_H(P,Q)>1\).
3. The sup norm of the difference of their relative central section functions and the total variation distance between their uniform distributions are both at most \(\exp(-d\log d+O_t(d))\).

Before optional padding there are only \(O(d^{3/2})\) facets. One can alternatively impose the volume-one convention for isotropic position by a common dilation; the two sets retain all three properties, with covariance a common scalar multiple of the identity.

## 1. The polytope and its caps

Write \(q=d-2\), \(M=2\lfloor\sqrt d/40\rfloor\), and \(\delta=1/(20M^2)\), so \(M\sim\sqrt d/20\) and \(d\delta\to20\). Let \(G\subset\mathbb R^2\) be the regular \(2M\)-gon with cyclic unit vertices \(v_j=(\cos(\pi j/M),\sin(\pi j/M))\), \(0\le j<2M\). Normalize its side equations to \(a_j\cdot x=1\). In \(\mathbb R^2_x\oplus\mathbb R^q_z\) take the free sum
\[
 X=\{(x,z):\gamma_G(x)+\|z\|_\infty\le1\}.
\]
Its \(4Mq\) defining inequalities are \(a_j\cdot x+e z_i\le1\), \(e\in\{-1,1\}\), \(1\le i\le q\). Each is an actual facet: take \(x\) one quarter of the relative interior midpoint of side \(j\), take \(z_i=3e/4\), and take all other \(z\)-coordinates zero. Exactly the indicated inequality is tight there.

The varying caps are \(C_j=X\cap\{v_j\cdot x>1-\delta\}\). Even their closures in \(X\) are disjoint: if two planes' outer halfspaces meet \(X\), then \(2(1-\delta)\le(v_j+v_\ell)\cdot x\le2\cos(\pi/(2M))\) since \(|x|\le1\), which is false by \(1-\cos s\ge 2s^2/\pi^2\) on \([0,\pi/2]\). Also \(v_j\cdot x\le\gamma_G(x)\), since the maximum of \(v_j\cdot x\) on \(G\) is 1, so \(\|z\|_\infty\le\delta\) in every closed cap. Delete the even caps for \(P_0\) and the odd caps for \(Q_0\); each set of caps is antipodal because \(M\) is even. Every such cut creates exactly one facet: \(((1-\delta)v_j,0)\) is strictly inside \(X\), lies on its new plane and satisfies all other cuts strictly.

In addition make identical shallow cuts in both bodies. Fix \(\xi=1/10\) and \(b\in\mathbb R^2\) of length \(1/20\) at angle \(\pi/(4M)\) from \(v_0\), so its line is not a reflection axis of \(G\). Use the distinguished antipodal pair
\[
 \pm(b\cdot x+\mathbf1\cdot z)\le q-\xi.
\]
Use as many further distinct pairs \(\pm\varepsilon\cdot z\le q-\xi\), \(\varepsilon\in\{\pm1\}^q\), as needed, not using the \(\mathbf1\)-pair again. A closed common cap at corner \(\varepsilon\) forces \(\sum_i(1-\varepsilon_i z_i)\le \xi+|b|<1/5\); the sum of two such deficit sums is at least 2 at different corners. Thus all common caps have disjoint closures. They are disjoint from the varying caps since on each varying cap the left sides of all common inequalities are at most \(|b|+q\delta<q-\xi\) for large \(d\). Each common cut creates an actual facet, since \(x=0,\ z=(1-\xi/q)\varepsilon\) lies on its plane and meets all other constraints strictly. The earlier witnesses for the original facets still work: all their common left sides are at most \(|b|/4+3/4\), and varying left sides are at most \(1/4\). This proves the exact facet counts without redundancies. As \(4Mq+M+2<d^2\) for large \(d\), and all counts are even, the \(2^{q-1}-1\) available padding pairs more than suffice to give exactly \(d^t\) facets. For the unpadded version keep only the distinguished pair. Both objects contain a neighborhood of 0.

## 2. Exact moments, covariance, and the metric gap

The varying caps are rotations of \(C_0\) through angles \(\pi j/M\) on the \(x\)-coordinates, leaving \(z\) fixed. For every polynomial \(p(x,z)\) of degree at most \(M-1\), its integral on the rotated \(C_0\) is a trigonometric polynomial in the rotation angle with frequencies at most \(M-1\), by expansion in sines and cosines. The sums on the even and odd grids coincide: each grid sums to zero on the nonzero frequencies, and both contain \(M\) angles. The common caps and the base polytope are identical, so all unnormalized moments through that order, including volume, agree on \(P_0,Q_0\). Dividing by the common volume \(V\) proves exact equality for the uniform moments. The means vanish by symmetry, and since \(M-1\ge2\) the covariance \(\Sigma\) is common.

The volume \(V_X\) and covariance \(\Sigma_X\) of the uniform law on \(X\) are elementary. For \(s=\gamma_G(x)\), the projected planar volume element has radial factor \(2|G|s\,ds\), and the fiber in \(z\) is the cube of side \(2(1-s)\). In particular
\[
 V_X=2^q |G|\frac{2}{(q+1)(q+2)}\asymp 2^q d^{-2}.
\]
The variable \(s\) is \(\operatorname{Beta}(2,q+1)\) and is independent of the cone direction \(Y=x/s\in\partial G\). The latter assertion follows by homogeneity of planar area in each cone: the relative mass of a cone up to scale \(s\) is independent of \(s\). Thus \(\mathbb E s^2=6/[(q+3)(q+4)]\). Conditional uniformity in the \(z\)-cube gives zero cross covariances, and its coordinate variances are \((1-s)^2/3\). The planar rotation symmetry gives \(\mathbb E YY^\top=(\mathbb E|Y|^2/2)I_2\), with \(\cos(\pi/(2M))\le |Y|\le1\). Consequently
\[
 \Sigma_X=\operatorname{diag}(\alpha I_2,\beta I_q),\qquad
 \alpha\sim 3/d^2,\qquad
 \beta=\frac{(q+1)(q+2)}{3(q+3)(q+4)}\longrightarrow1/3 .
\]
Each varying cap has volume at most \(|G|(2\delta)^q\). A common cap is contained in a product of \(G\) and a deficit simplex of volume \((1/5)^q/q!\); this applies also to the tilted pair. After division by \(V_X\), summing at most \(d^t\) caps of the two types gives removed fraction
\[
 \eta\le \exp(-d\log d+O_t(d)).
\]
All points of \(X\) have squared norm at most \(q+1\), so \(\|\Sigma-\Sigma_X\|_{\rm op}\le 2(q+1)\eta/(1-\eta)\). In particular, relative to \(\Sigma_X\), \(\Sigma=(1+o(1))\Sigma_X\) in the two-sided Loewner sense, since \(\lambda_{\min}(\Sigma_X)\asymp d^{-2}\).

Apply the same invertible map \(T=\Sigma^{-1/2}\) to both and write \(P=TP_0,\ Q=TQ_0\). They now have covariance \(I_d\) and identical moments as claimed. For an even \(j\), the point \((v_j,0)\) survives every cut defining \(Q_0\): other varying left sides are at most \(\cos(\pi/M)<1-\delta\), and common constraints are strict. Its image under \(T\) is at distance at least
\[
 \frac{\delta}{|T^{-\top}(v_j,0)|}
 =\frac{\delta}{\sqrt{(v_j,0)^\top\Sigma(v_j,0)}}
 \longrightarrow \frac{20}{\sqrt3}
\]
from \(P\), by the violated support plane. Finally \(|TP_0|^{1/d}\longrightarrow2\sqrt3\) by the volume and covariance formulas; the common volume-one dilation leaves the Hausdorff gap tending to at least \(10/3\), and only multiplies the relative section functions by a common factor tending to \(2\sqrt3\).

## 3. The bodies are not congruent

In the normalized coordinates, the distance of a supporting plane \(\{a\cdot y=c\}\) from the origin, where \(y\) denotes raw coordinates, is \(c/\sqrt{a^\top\Sigma a}\). Uniformly in each class of facets, the three distances satisfy:
\[
\begin{array}{c|c}
 \text{original facets }(a_j,e e_i),\ c=1 & (1+o(1))\sqrt3\\
 \text{common caps},\ c=q-\xi & (1+o(1))\sqrt{3q}\\
 \text{varying caps }(v_j,0),\ c=1-\delta & (1+o(1))d/\sqrt3.
\end{array}
\]
Here the \(a_j\) are uniformly bounded, the common \(z\)-norm is exactly \(\sqrt q\), and \(\Sigma\) is relatively close to \(\Sigma_X\) uniformly on every vector. Thus the three sets of distances are pairwise separated for large \(d\).

A congruence fixes the origin because both compact full-dimensional bodies have their unique center of symmetry there. Pulled back by \(T\), it is a linear map \(U\) preserving the three facet classes and carrying their inward halfspaces onto corresponding halfspaces. Intersect the original halfspaces alone to obtain \(U(X)=X\). Since \(U\) preserves the uniform law on \(X\), it preserves the norm \(y\mapsto|\Sigma_X^{-1/2}y|\). The vertices of \(X\) are precisely \((v_j,0)\) and \((0,\varepsilon)\), \(\varepsilon\in\{\pm1\}^q\): \(X\) is the convex hull of the two bodies in their coordinate subspaces, and every listed vertex is exposed by a functional in its own subspace with positive support value. The two vertex types have these preserved norms of orders \(d\) and \(\sqrt d\), respectively. Hence \(U\) is block diagonal and its planar restriction is an automorphism of the regular polygon, thus dihedral.

Among the common facet planes just the distinguished pair has nonzero planar normal component; the block form preserves this invariant. Since the raw positive offsets within that class are all \(q-\xi\), the transpose of the planar restriction sends \(b\) exactly to \(b\) or \(-b\). No polygon reflection preserves the line \(\mathbb R b\) (the perpendicular to any reflection axis is another reflection axis here). Only identity and half-turn remain among the rotations. Both preserve the parity of \(j\), since \(M\) is even. This contradicts the required exchange of the two varying facet classes.

## 4. Uniform noisy data and sampling implications

Because the volumes of \(P_0,Q_0\) are identical, their uniform total variation distance is \(|P_0\triangle Q_0|/(2V)\le O(\eta)\). A common linear map preserves this distance.

For every unit \(\theta\), delete a coordinate \(l\) with \(|\theta_l|\ge d^{-1/2}\) by orthogonal projection from \(\theta^\perp\) to the coordinate hyperplane perpendicular to that coordinate axis. This bijective linear projection has \((d-1)\)-dimensional Jacobian \(|\theta_l|\). Each varying cap lies in \([-1,1]^2\times[-\delta,\delta]^q\), so its section by \(\theta^\perp\) has area at most \(4\sqrt d(2\delta)^{q-1}\), whether \(l\) deletes an \(x\)-coordinate or a \(z\)-coordinate (use \(\delta\le1\)). Only the varying caps affect the section difference, and their total number is \(2M\). Dividing this bound by \(V=(1-O(\eta))V_X\) proves a raw relative section sup difference \(\exp(-d\log d+O_t(d))\). For an invertible linear map \(T\) the relative section function transforms as
\[
 a_{TK}(u)=\frac{a_K(T^\top u/|T^\top u|)}{|T^\top u|},
 \qquad a_K(w)=|K\cap w^\perp|_{d-1}/|K|_d .
\]
Indeed the section Jacobian is \(|\det T|/|T^\top u|\). Here \(|T^\top u|\) is bounded uniformly below since \(\|\Sigma\|_{\rm op}\) stays bounded. The estimate therefore holds for the final isotropic pair simultaneously in all directions.

For (1), the first \(k\) **exact** tensors coincide for every fixed \(k\) once \(d\) is large; even \(k\) of order \(\sqrt d\) is insufficient on this sequence. No deterministic output can be within \(1/10\) of both; and any randomized output from identical data cannot succeed with probability greater than \(1/2\) for both. This is stronger than mere failure of injectivity in fixed ambient coordinates, since the bodies are not Euclidean-congruent, although the stated approximation obstruction is in the problem's common ambient coordinates.

For (2), pick any fixed polynomial accuracy \(d^{-t'}\). The displayed sup difference is smaller than it for large \(d\). The midpoint function is a legitimate common adversarial oracle, regardless of the number or adaptivity of queries; this disproves the literal uniform stability implication and the corresponding worst-case oracle guarantee. We do **not** assert noninjectivity of noiseless relative central sections.

Even giving the estimator the actual independent uniform volume points rather than just sample moment tensors does not help at polynomial sample sizes. The \(N\)-sample total variation distance is at most \(N\) times the one-sample distance by product coupling. A common estimator succeeding with probability \(2/3\) on each of these two inputs would distinguish the two disjoint \(1/10\)-success sets with total variation at least \(1/3\). Hence some input forces \(N\ge\exp(d\log d-O_t(d))\). This is a fixed-coordinate Hausdorff **shape** lower bound, not a volume-estimation lower bound (the two volumes are equal), nor a lower bound in symmetric-difference loss (the two bodies are already extremely close in that loss).

## 5. Independent linear-budget fallback

For completeness, the two negative conclusions also hold with **exactly \(3d\)** facets for even \(d\), which is stronger than needed for the polynomial budget in the original problem. This proof does not require the noncongruence feature above. Let \(m\) be the largest even integer at most \(\tfrac12\log_2 d\), and split the coordinates of \([-1,1]^d\) into \(m+1\) blocks of sizes within one of \(d/(m+1)\). Take corner signs constant across each block, use parity of the first \(m\) signs to choose the varying caps, and use both signs of the remaining block. Each cut at sign corner \(\varepsilon\) uses \(\varepsilon\cdot x\le d-\sqrt d\). Distinct chosen corners differ in at least \(\lfloor d/(m+1)\rfloor>\sqrt d\) coordinates, so their closed deficit caps are disjoint (their deficit sums add to at least twice Hamming distance). Each side has exactly \(2^m\) varying caps and is antipodal. For every degree \(<m\) monomial, its integral over a signed cap, as a function of the \(m+1\) block signs, is a constant times the character of the blocks on which its degree is odd. Its sum against parity of the first \(m\) signs vanishes. This gives equal moments, including volume and covariance, by exactly the same subtraction.

If desired pad to exactly \(3d\) with common antipodal depth-\(1/10\) corner cap pairs whose sign vectors have Hamming distance greater than \(\sqrt d+1\) from all varying signs, and distinct from each other; such pairs exist because the union of \(O(\sqrt d)\) balls of Hamming radius \(\lfloor\sqrt d+1\rfloor\) has size \(\exp(O(\sqrt d\log d))\ll2^d\). These common caps have disjoint closures from one another and from the varying caps. Old facets survive (use coordinate unit points); the new facets have relative interior witnesses at constant diagonal levels \(1-1/\sqrt d\) or \(1-1/(10d)\) inside the cube and on their respective planes. Before whitening, the volume fraction removed is at most \(3d\,(\sqrt d)^d/(2^d d!)=\exp(-\tfrac12d\log d+O(d))\). Any section of a varying cap has area at most \(\sqrt d\,(\sqrt d)^{d-1}/(d-1)!\) by the same coordinate deletion and projected deficit simplex. Whitening by the common covariance, which is relatively \(1+o(1)\) times \(I_d/3\) by the same norm bound, preserves both superpolynomial data estimates. A surviving corner violates its counterpart's cut by \(\sqrt d\), giving whitened Hausdorff distance tending to \(\sqrt3\) from below or above as a lower bound via the supporting plane. Under the common volume-one convention the lower bound tends to \(1/2\), still above \(2/10\).

**Priority and distinctions.** The GLPR, FJK, AG(R) results already cited by [AIM §10](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=5) reconstruct from a dimension-/vertex-dependent number of moments or cover specific classes such as parallelepipeds and simplices. None conflicts with the negative statements here. The [UnsolvedMath AIM index](https://www.unsolvedmath.com/problems?category=6&set=14) lists related v1.4 entries AIM-CONVEX_GEOMETRY-0009 ("A necessary moment order and a scale obstruction") and -0010 ("Explicit conditioned stability for relative central sections"), both marked partially solved. Full versions of those entries were not accessible in the priority check, so precise overlap with their intermediate results remains unverified. Targeted searches for the literal questions and exact-moment cut-corner constructions, including the Kiwi and solved-conjectures indexes, did not locate a matching published general obstruction. The distinctive joint data here are exact equality through growing order and uniform superpolynomial sectional closeness in the same isotropic, noncongruent, exactly \(d^t\)-facet witness. The random-point-oracle application is distinct from estimating the volume of a body or approximating it in measure.
