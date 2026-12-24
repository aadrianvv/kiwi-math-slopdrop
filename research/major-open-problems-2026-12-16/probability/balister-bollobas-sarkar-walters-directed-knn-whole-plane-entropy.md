# Whole-plane entropy formulas for the directed kNN and coverage constants

Use the planar Poisson directed nearest-neighbor and coverage models, and write \(c_X\), \(X\in\{\mathrm{dir},\mathrm{cov}\}\), for the constants of the [local-rate theorem](balister-bollobas-sarkar-walters-directed-knn-critical-constants.md). Let \(J_X\) be the infimum of
\[
            \int_{\mathbb R^2}\Phi(f_B+f_R)\,dx,
                   \qquad \Phi(u)=u\log u-u+1,
\]
among the following **bulk** profiles. The blue density \(f_B\) equals one outside a compact set. For coverage set \(f_R=0\) and \(A=\{0\}\); for the directed problem \(f_R\ge0\) is compactly supported, possibly zero, and \(A=\operatorname{supp}(f_R\,dx)\cup\{0\}\). In either case require
\[
       \int_{B(x,\operatorname{dist}(x,A))} f_B(z)\,dz\ \ge 1
                              \quad\text{for all }x\in\operatorname{supp}(f_B\,dx).
                                                                  \tag{1}
\]
Then
\[
                       c_X=J_X^{-1}.                              \tag{2}
\]
Both infima are attained by compactly supported perturbations of the unit background. Thus the original square's faces do not increase either threshold over its large bulk-window value. No *strict* suppression of boundary obstructions, equality of the two constants, or numerical evaluation is claimed. [Walters (2012)](https://arxiv.org/abs/1101.2619) previously established a stronger boundary exclusion for the **undirected** model; that is a different result.

**Reflection and extension.** Recall the finite-window \(D_j,U_j\) and rates \(I_j^X(M)\) in the companion theorem. Reflect a feasible profile across each of its \(j\) genuine zero faces, reflecting the source and the anchor provisionally as well. If \(x\) and \(a\) are in the same original orthant, reflection of \(a\) across any of these faces cannot decrease its distance from \(x\), by the coordinatewise squared-distance comparison. Therefore every blue location in any reflected copy still gets its unit mass from at least its own copy: its distance to the union of reflected targets equals that to the target in its copy. Now keep only one anchor, as required in (1). Discarding the other anchors can only enlarge the testing disk; retain all reflected red densities in the directed case. This argument also treats a zero red mass. Reflected boundary locations are tested by approximation (the densities are absolutely continuous, so disk masses are continuous in center and radius).

After reflection the domain \(D^\sharp\) is a rectangle, and the target, including the provisional anchors, has a fixed margin at least \(M\) from all remaining faces. Extend blue density by one outside \(D^\sharp\), leaving the red density zero there. This only helps tests for old blue points. For a new blue location \(x\) outside or on the rectangle, \(\operatorname{dist}(x,A)\ge M\). A disk of radius two about \(x\) retains at least a half disk outside the rectangle: take the outward half for an artificial face that separates \(x\) from the rectangle, translating the separating line to \(x\). This gives more than unit mass at background density. The extension adds zero entropy. Translating the retained anchor to zero makes it an admissible whole-plane profile. Consequently
\[
                        J_X\le 2^j I_j^X(M).                      \tag{3}
\]

**Restricting a bulk profile.** Conversely, fix a whole-plane feasible profile and take \(R\) so large that its nontrivial perturbation, the red support and its anchor lie in \(B(0,R)\). Restrict it to \(D_0\) at sufficiently large \(M\). Every blue point with \(|x|\le2R+4\) has its full testing disk within \(D_0\), since the anchor is zero and hence its test radius is at most \(|x|\). Every blue point with \(|x|>2R+4\) has test radius greater than two, and \(B(x,2)\cap D_0\) retains at least a quadrant of radius two with untouched unit density, hence mass at least \(\pi\). Red support and anchor are in \(U_0\), and the outside blue mass condition is automatic for large \(M\). The restriction preserves entropy. Taking the infimum over bulk profiles shows \(\limsup_{M\to\infty} I_0^X(M)\le J_X\), and (3) gives the reverse inequality for every \(M\). Thus \(I_0^X(M)\to J_X\). By the established finite-window formula \(c_X=\max\{1/I_0^X(M),1/(2I_1^X(M))\}\) for all sufficiently large \(M\), (3) implies \(c_X\le1/J_X\); the limit of the bulk term gives the reverse. In particular \(J_X>0\) since \(c_X\) is finite. No mixed-size tiling argument is required.

**Attainment.** Each finite-window infimum is attained. Bounded entropy controls total mass on the compact window. Take subsequential weak limits of the red and blue measures and the anchor; entropy lower semicontinuity makes the limiting total measure absolutely continuous. Its exterior mass constraint persists because the boundary of \(U_j\) has zero measure. For each point of a limiting support choose approximate points of the sequence supports; pass the ball constraints by Portmanteau on slightly enlarged fixed closed disks, then shrink them using absolute continuity. This is the deterministic version of the support-closure argument in §2 of the local-rate theorem, and preserves feasibility, including the red-vanishing case. At a fixed admissible \(M\), (2) and the finite-window max identity force at least one of \(I_0^X(M)=J_X\) or \(2 I_1^X(M)=J_X\). Extend the corresponding minimizer by the reflection construction above. Its entropy is \(J_X\) and its perturbation is compact, as claimed.
