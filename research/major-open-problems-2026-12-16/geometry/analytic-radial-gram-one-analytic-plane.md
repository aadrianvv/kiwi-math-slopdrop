# Planar anchored two-point rigidity with only one analytic body

**Corollary.** Let $K_f,K_g\subset\mathbb R^2$ be star bodies with positive smooth radial functions about their specified origins. Suppose $f$ is real-analytic, with no analyticity assumption on $g$ beyond $C^\infty$. For any one fixed common prescription of volume or boundary-area sampling at each of the two labels, if the anchored Gram laws agree, the bodies are orthogonally congruent. The prescribed origin is part of the data (two radii and the mutual distance); this is not a claim about ordinary unanchored distance distributions.

**Proof.** Use §2 of the companion “Finite anchored Gram laws determine analytic radial bodies.” Its boundary-radius support conclusion requires only positive $C^1$ radial profiles, not analyticity: the radial tests at volume labels give the boundary value, and at surface labels the positive continuous area Jacobian gives the same support. Thus for any two angular directions $(\theta_0,\theta)$ in $K_g$ their two boundary radii can be matched by one orthogonal image of those directions in $K_f$.

Fix $\theta_0$. If $f$ is constant, this forces every value of $g$ to equal that constant. Otherwise $f^{-1}(g(\theta_0))=\{\phi_1,\ldots,\phi_m\}$ is a nonempty finite set: its level equation is nonzero analytic on the compact circle. Every orthogonal map acts by an angular shift or a shift followed by reversal. Therefore at every $\theta$,
$
 g(\theta)\ \in\
 \{\,f(\phi_j+\epsilon(\theta-\theta_0)):\ 1\le j\le m,\ \epsilon\in\{-1,1\}\,\}. \tag{1}
$
Discard duplicate functions from this finite list. Any two distinct remaining analytic circle functions agree at only finitely many angles. On each component of the complement of those finitely many crossing angles, continuity makes the selected function in (1) locally fixed, so it is fixed on the whole component. If at a crossing $g$ continued from one list member into a distinct one, smoothness would force all derivatives of those two analytic functions at the crossing to agree. They would then agree identically, contrary to the removed duplicates. Hence the same member is selected all around the circle, including at the crossings by continuity. If there are no crossing angles the same conclusion follows directly by connectedness. Each list member is an orthogonal image of $f$, which proves the corollary.

This sharpens the planar anchored result in the regularity package; it does not alter the higher-dimensional theorem's hypotheses.
