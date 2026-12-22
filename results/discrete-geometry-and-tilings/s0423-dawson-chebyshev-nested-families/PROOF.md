# Exactly which nested families are Čebyšev in Hausdorff hyperspaces?

**Research proof draft, 18 December 2026.** The new direction of [Dawson–Moszyńska, Conjecture 4.9, Canad. J. Math. 61 (2009), p. 313](https://cs.smu.ca/~dawson/CMSDawson.pdf#page=15) is true in all four stated ambient spaces: a nested Čebyšev family must be strongly nested. In fact there is an exact classification of arbitrary nested families, including when one may omit a limiting singleton. The reverse implication in the literal Conjecture 4.9 omits closure and order density, and is false as printed for just two concentric balls. The authors' [Theorem 2.8, p. 306](https://cs.smu.ca/~dawson/CMSDawson.pdf#page=8) already supplies the reverse implication with these conditions in the full compact-convex hyperspace. No assertion is made about their separate Conjecture 4.8 (whether an arbitrary Čebyšev arc of convex bodies must be nested).

Let \(\mathcal K^n\) denote the nonempty compact convex sets in Euclidean \(\mathbb R^n\) and \(\mathcal K_0^n\) its full-dimensional members. Write \(\Theta^n\) for the strictly convex members of \(\mathcal K^n\), defined by absence of nontrivial segments in the ambient boundary, and \(\Theta_0^n=\Theta^n\cap\mathcal K_0^n\). Thus the only lower-dimensional members of \(\Theta^n\) are singletons, exactly as in the source ([pp. 302–303](https://cs.smu.ca/~dawson/CMSDawson.pdf#page=4)). All distances are Hausdorff. A family is nested if totally ordered by inclusion, strongly nested if \(A\subsetneq A'\) always implies \(A\subset\operatorname{int} A'\), and order-dense if between any two distinct members it contains a third.

**Theorem.** Let \(\mathcal H\) be any of these four hyperspaces and let \(\mathcal A\subset\mathcal H\) be a nonempty nested family. Form its Hausdorff closure \(\mathcal C=\overline{\mathcal A}^{\mathcal K^n}\) in the full compact-convex hyperspace. Then \(\mathcal A\) is Čebyšev in \(\mathcal H\) if and only if:
1. \(\mathcal C\) is strongly nested and order-dense;
2. \(\mathcal C=\mathcal A\) if \(\mathcal H=\mathcal K^n\) or \(\Theta^n\); if \(\mathcal H=\mathcal K_0^n\) or \(\Theta_0^n\), then \(\mathcal C\setminus\mathcal A\) is empty or consists of the single set \(\{x\}\) for some point \(x\).

In particular no nontrivial lower-dimensional or nonstrict Hausdorff limit may be omitted even when it lies outside the test hyperspace. A bounded compact continuously nested arc is Čebyšev exactly when it is strongly nested, for every stated choice of ambient space.

## 1. A two-sided test body

For a compact convex \(D\), let \(h_D\) be its support function and \(F_D(v)\) its face in unit direction \(v\). Denote the closed Euclidean unit ball by \(\mathbb B\). We use \(d_H(A,X)=\|h_A-h_X\|_\infty\) on the unit sphere.

Suppose \(B\subseteq D\), \(u=-v\) is a unit direction with \(x\in B\cap F_D(u)\), and \(W=h_D(u)+h_D(v)>0\). For a sufficiently large \(R\), construct a test body \(X\) such that
\[
 X\subset x+R\mathbb B,\qquad D\subset X+R\mathbb B,\qquad
 h_X(u)=h_D(u)+R,\qquad h_X(v)=h_D(v)-R. \tag{1}
\]
If \(F_D(v)\) is a singleton, we can make \(X\) strictly convex even when \(D\) is not.

Indeed, put \(d(c)=h_D(v)-v\cdot c\in[0,W]\) and let \(D'\) be the affine image of \(D\) under
\[
 c\longmapsto c'=c+(R-d(c)/2)u.
\]
This map compresses the \(v\)-coordinate by \(1/2\). For any \(c\in D\), \(|c'-c|\le R\), and
\[
 u\cdot(c'-x)=R-W+d(c)/2,\qquad
 v\cdot c'=h_D(v)-R-d(c)/2.
\]
The components of \(c'-x\) perpendicular to \(u\) stay bounded independently of \(R\). As the displayed \(u\)-component is in \([R-W,R-W/2]\), taking \(R>W\) sufficiently large puts all of \(D'\) in \(\operatorname{int}(x+R\mathbb B)\). Put \(p=x+Ru\). Then \(v\cdot p=h_D(v)-R-W\), and \(E=\operatorname{conv}(D'\cup\{p\})\) lies in the ball \(x+R\mathbb B\) and in the halfspace \(v\cdot z\le h_D(v)-R\). The plane cutting out that halfspace contains \(F_{D'}(v)\); the full \(u\)-support of the ball is attained at \(p\). Taking \(X\) as the intersection of ball and halfspace proves (1); \(x'\) is strictly inside both, so \(X\) has interior.

Here is the refinement if \(F_D(v)\) is a singleton. The plane at \(v\)-height \(h_D(v)-R\) meets \(E\) only at a point \(e\). Write coordinates of \(z-e\) as \((y,t)\) along \(v^\perp\oplus\mathbb Rv\), so \(t\le0\) on \(E\), with equality only at \((0,0)\). For \(s>0\), let
\[
 a(s)=\min\bigl(1,\inf\{-t:(y,t)\in E-e,\ |y|\ge s\}\bigr),\qquad \inf\varnothing=+\infty.
\]
The function \(a\) is positive and nondecreasing on \((0,\infty)\) by compactness. Fix \(M>\max(1,\max_{z\in E}|P_{v^\perp}(z-e)|)\) and set \(\phi(r)=(4M^2)^{-1}\int_0^r(r-s)a(s)\,ds\). It is strictly convex and strictly increasing for \(r>0\), with \(\phi(0)=0\). On the horizontal range of \(E\) one has \(\phi(r)\le a(r)r^2/(8M^2)<a(r)\) for \(r>0\). Hence
\[
 G=\{e+(y,t): t+\phi(|y|)\le0\}
\]
contains \(E\), with every point of \(E\) except \(e\) in its interior. The set \(G\) is strictly convex: different horizontal coordinates give strictness by strict convexity of the radial graph, while for the same horizontal coordinate at most one point is on the boundary. Thus \(X=G\cap(x+R\mathbb B)\) is a strictly convex body, as witnessed by \(x'\) in its interior, and still satisfies (1).

## 2. Touching is impossible for Čebyšev nests

Suppose \(B,D\in\mathcal A\), \(B\subsetneq D\), and \(B\not\subset\operatorname{int}D\). If \(D\) has interior, take a touching point \(x\) and any outward supporting unit normal \(u\) at \(x\); use §1 with \(v=-u\). If \(\mathcal H\) requires strict convexity, \(D\) has singleton faces and §1 supplies an admissible strictly convex test body. We have \(d_H(X,B)=d_H(X,D)=R\): both distances are at most \(R\) by (1) and \(x\in B\subset D\), and equality follows in direction \(u\). Every other member \(A\subseteq D\) has \(h_X(u)-h_A(u)\ge R\), and every \(A\supseteq D\) has \(h_A(v)-h_X(v)\ge R\). The family has at least two nearest points to \(X\).

If \(D\) has empty interior, this distinct pair is admissible only in \(\mathcal K^n\). Take \(x\in B\), \(R=\max_{c\in D}|c-x|>0\), a farthest point \(c_*\), and unit vectors \(u\perp(\operatorname{aff}D-x)\), \(v=(c_*-x)/R\). The segment \(X=[x,x+Ru]\) is now the test set. Orthogonality gives \(d_H(X,B)=d_H(X,D)=R\); \(h_X(u)=h_D(u)+R\), and \(h_X(v)=h_D(v)-R\) since \(v\cdot x\) is constant on \(X\) and \(c_*\) attains \(h_D(v)\). The same comparison with every family member applies. Thus any Čebyšev nest must be strongly nested.

## 3. All nontrivial limits must be attained

Assume now that \(\mathcal A\) is strongly nested and that \(D\in\mathcal C\setminus\mathcal A\) is not a singleton. Inclusion is closed in the Hausdorff topology, so each \(A\in\mathcal A\) is either below or above \(D\). At least one of these two order sides has a sequence approaching \(D\).

For the lower side, if \(\overline{\bigcup_{A\subsetneq D} A}=D\), then there is no greatest lower member, and every lower \(A\) is contained in the interior of an intermediate larger member, hence in \(\operatorname{int}D\). It follows that \(h_A(u)<h_D(u)\) for every unit \(u\). If the closed union is a proper subset of \(D\) and the lower side is nonempty, it is compact convex, so there is a nonempty open set of unit directions \(u\) with \(h_A(u)<h_D(u)\) for all lower \(A\). Dually, if \(\bigcap_{A\supsetneq D} A=D\) on the nonempty upper side, there is no least upper member, and \(D\subset\operatorname{int}A\) for every upper \(A\); if the intersection strictly contains \(D\), its support gives an open set of directions \(v\) with \(h_A(v)>h_D(v)\) for every upper \(A\). Empty sides impose no restriction. A side approaching \(D\) is of the first type, so at most one of the two sides imposes a directional restriction. We can therefore choose \(v=-u\) satisfying
\[
 h_A(u)<h_D(u)\ \ (A\subsetneq D),\qquad h_A(v)>h_D(v)\ \ (A\supsetneq D).
\]
We can also insist that \(F_D(v)\) be a singleton, since differentiability points of the convex support function are dense in every open direction cone, and that the width in direction \(v\) be positive, since \(D\) is not a singleton.

Use §1 with \(B=D\) and \(x\in F_D(u)\) to obtain a strictly convex body \(X\). By (1) it has \(d_H(X,D)=R\), and the strict directional inequalities force \(d_H(X,A)>R\) for every \(A\in\mathcal A\). Since \(D\) was a Hausdorff limit, the infimum is \(R\) and is not attained. This one test set belongs to every \(\mathcal H\) in the theorem. A missing singleton, if allowed as a test in \(\mathcal H\), also gives a nonattainment test by using itself at distance zero. There can be at most one missing singleton because the Hausdorff closure of a nested family is itself nested: approximate any pair by pairs in \(\mathcal A\) and pass to a subsequence with the same inclusion relation.

If \(\{x\}\) is the only missing element in the body-only classes, it is below every member. For each \(A\in\mathcal A\) some approximating member \(B\) is a proper subset of \(A\): \(d_H(B,\{x\})\) can be arbitrarily small and any superset of the positive-dimensional \(A\) has diameter at least \(\operatorname{diam}A\). Hence \(x\in B\subset\operatorname{int}A\). Only now do we infer that \(\mathcal C\) is strongly nested, including the added singleton.

Finally, if the closure has two consecutive members \(B\subsetneq D\), both are in \(\mathcal A\): an added singleton cannot be consecutive with any member since it is approached by smaller members. Use \(X=(B+D)/2\), which belongs to \(\mathcal H\) because bodies stay full-dimensional under averaging and Minkowski averaging preserves singleton supporting faces. In a direction maximizing \(h_D-h_B\), both endpoints have distance \(\frac12d_H(B,D)\) to \(X\); every other comparable is at least as far because no element lies between them. This is exactly the affine-midpoint obstruction in Dawson–Moszyńska Theorem 2.8, used here in all four classes. In particular two concentric balls already disprove the literal reverse implication without order density.

## 4. Sufficiency and the singleton exception

Suppose conditions 1–2 hold. For a compact convex \(X\), a minimizing sequence in \(\mathcal C\) lies in a fixed ball and therefore has a Hausdorff-convergent subsequence by compactness of bounded convex-set hyperspaces. Thus the minimum over the closed family \(\mathcal C\) is attained. If \(B\subsetneq D\) were two minimizers at the same distance, take \(B\subsetneq A\subsetneq D\) in \(\mathcal C\). Strong nesting and compactness give uniform positive gaps \(h_A-h_B>0\) and \(h_D-h_A>0\) on the sphere. It follows that \(\max(h_X-h_A)<\max(h_X-h_B)\) and \(\max(h_A-h_X)<\max(h_D-h_X)\). Their maximum is the Hausdorff distance, so \(A\) is strictly closer, a contradiction. This is the closed, order-dense, strongly nested sufficiency of the authors' Theorem 2.8. Their order closure agrees with Hausdorff closure for nested compact sets: bounded closed unions are Hausdorff limits of larger members by a finite net, and nonempty intersections are limits of smaller members by compactness inside any one member.

The only remaining case is an omitted singleton \(\{x\}\) with a full-dimensional test \(X\). Put \(R=\max_{z\in X}|z-x|\). One has \(\operatorname{dist}(x,X)<R\), since squared Euclidean distance cannot be constant on a nontrivial segment. Take \(A\in\mathcal A\) sufficiently close to \(\{x\}\) that \(\max_{a\in A}\operatorname{dist}(a,X)<R\). As \(x\in\operatorname{int}A\) by strong nesting with the singleton in \(\mathcal C\), also \(\max_{z\in X}\operatorname{dist}(z,A)<R\), by comparison with a small ball about \(x\) contained in \(A\). So the unique nearest point in \(\mathcal C\) is never the omitted singleton, and belongs to \(\mathcal A\). For example \(\{r\mathbb B:0<r\le1\}\) is Čebyšev in both body-only spaces, but not the spaces allowing singleton tests.

**Source distinctions.** The original printed Definition 2.1 explicitly distinguishes nested, strongly nested, dense (in order), and closed. The note after Conjecture 4.9 identifies the obstruction to its nontrivial direction: a formerly tied test can be beaten by inserting further members in the nest. The simultaneous two-sided test (1) deals with all additional members at once. The follow-up [Dawson, J. Geom. 98 (2010), 1–19](https://link.springer.com/article/10.1007/s00022-010-0044-0) states in the accessible publisher abstract results about monotone arcs, including a characterization within the monotone class; [Dawson's 2013 survey, pp. 12–13](https://notes.math.ca/archives/Notesv45n6.pdf#page=12) defines monotonicity so that two nested touching members cannot belong to such an arc. The full 2010 article and [its erratum](https://link.springer.com/article/10.1007/s00022-010-0050-2) are subscription-only at the checked links; their accessible descriptions do not establish the arbitrary nested-family obstruction above. Dawson–Levy's [2012 one-dimensional article](https://cs.smu.ca/~dawson/papers.html) is likewise not asserted to have new overlap or firstness here; the substantial result is \(n\ge2\).