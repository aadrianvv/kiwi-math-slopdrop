# One analytic radial profile suffices for finite anchored Gram rigidity

**Theorem.** Let $K_f,K_g$ in $\mathbb R^d$, $d\ge2$, have positive radial functions about prescribed origins. Require $f$ to be real-analytic and $g$ to be $C^\infty$, not necessarily analytic. Let $H=\{U\in O(d):f(U\omega)=f(\omega)\ \forall\omega\in S^{d-1}\}$. For
$
 r>\dim O(d)-\dim H,
$
the labelled **anchored Gram law** of $r$ independent samples, for any one common prescription of volume or boundary-area sampling at each label, determines $K_f$ among these smooth radial bodies up to an orthogonal map. The uniform bound is $r>\binom d2$. This does not assert the same for ordinary unanchored volume distances. The plane has a separate elementary proof with two samples, where a single anchor leaves finitely many possibilities from one analytic level set.

## 1. What the measurements imply

Section 2 of the anchored Gram manuscript gives the following consequence of equal laws without any analyticity assumption: for every tuple $(\omega_1,\ldots,\omega_r)$ there is a common $U\in O(d)$ such that $g(\omega_i)=f(U\omega_i)$ for all $i$. In brief, the Gram fibers are simultaneous orthogonal orbits, hence their laws determine the Haar-symmetrized product measures. In polar variables, testing a volume radius by $t^{1-d}\psi'(t)$ evaluates $\psi$ at the radial boundary, while the same evaluation at a surface label comes with a strictly positive area Jacobian. Continuity in the angular tuple lets one identify the actual weighted Haar boundary-radius supports at every tuple. These are compact images, which gives the common map. This condition also holds for tuples of fewer directions by repeating an entry.

## 2. Analytic anchors cut the feasible orbit to finitely many functions

The symmetry group $H$ is closed. By the real-analytic closed-subgroup and homogeneous-space theorem (see [Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter II, §4, Theorem 4.2](https://doi.org/10.1090/gsm/034)), $Q=H\backslash O(d)$ is a compact real-analytic manifold, the quotient has analytic local sections, and its dimension is $q=\dim O(d)-\dim H$. For $a=[U]\in Q$ set $F_a(\omega)=f(U\omega)$. This is well-defined because $H$ acts on the left, and two distinct elements give distinct functions: equality for $U,V$ would give $VU^{-1}\in H$. For any fixed direction $\omega$, evaluation $a\mapsto F_a(\omega)$ is real-analytic via the local sections.

Start with feasible set $A_0=Q$. After selecting directions $\omega_1,\ldots,\omega_j$ it is
$
 A_j=\{a\in Q:F_a(\omega_i)=g(\omega_i)\ \text{for }1\le i\le j\}.
$
This is a compact real-analytic subset of $Q$, even though $g$ need not be analytic: its values at the anchors are just constants. It is nonempty for $j\le r$ by §1. Each $A_j$ has a finite stratification into connected real-analytic submanifolds; for example apply the locally finite semianalytic stratification in [Bierstone–Milman, *Semianalytic and subanalytic sets*, Proposition 2.10 and Corollary 2.11](https://www.numdam.org/item/10.1007/BF02699126.pdf#page=11) and use compactness.

If $A_j$ has positive dimension $s$, choose two distinct points $a_S,b_S$ in each of its finitely many $s$-dimensional strata $S$. They define distinct analytic orbit functions, so the equality locus $F_{a_S}(\omega)=F_{b_S}(\omega)$ has empty interior in the connected sphere. Choose **one** direction avoiding the finite union of these closed equality loci. On every top stratum, the next equation $F_a(\omega)-g(\omega)=0$ is then a nonidentically zero analytic equation (the two chosen evaluations are different). Its zero set there has dimension at most $s-1$; any lower stratum already had dimension at most $s-1$. This is a dimension bound on $A_{j+1}$, since the finitely many pieces are semianalytic. Repeating at most $q$ times leaves a nonempty compact zero-dimensional analytic set $A$, hence a finite set of parameters. If $q=0$, $Q$ itself is finite and no anchor is needed.

## 3. The last query and smooth selection

One more direction, together with the chosen anchors, is allowed since $r\ge q+1$. For every $\omega$, it forces $g(\omega)=F_a(\omega)$ for some $a$ in that **same fixed finite set** $A$.

A smooth function which is a pointwise selector of finitely many distinct analytic functions on a connected real-analytic manifold is one of them globally. To see this, let $U_a$ be the open locus on which the selector agrees with $F_a$ in a neighborhood. The union of the $U_a$ is dense: away from the finite union of the proper pairwise equality sets the selection is locally fixed by continuity. If a point belonged to $\overline U_a\cap\overline U_b$ for $a\ne b$, all derivatives of the selector at it would equal those of both analytic functions, by smoothness. The analytic identity theorem would force $F_a=F_b$, a contradiction. Thus the finitely many closures are disjoint. Near any point of $\overline U_a$ avoid all other closures; density and continuity then give agreement with $F_a$ throughout that neighborhood. Hence each nonempty $U_a$ is also closed. Connectedness proves global equality with one $F_a$, and therefore orthogonal congruence of the bodies.

This is a strengthening of the anchored analytic rigidity statement and uses the same measurement step. It has no bearing on choosing different centers, on ordinary unanchored volume samples, or on pairs with neither radial function analytic.

With one extra sample, the smooth-selector argument is unnecessary. After at most q anchors leave the finite set A, choose one more direction at which the distinct candidate functions have pairwise distinct values, by avoiding their finitely many proper analytic coincidence sets. Its value for g selects one member of A. Applying the common-match condition to these anchors and any last direction then forces that same member everywhere. Thus at r≥q+2 only continuity of g is needed for pure volume samples, and C¹ suffices if boundary-area labels are present, as required in the measurement step.
