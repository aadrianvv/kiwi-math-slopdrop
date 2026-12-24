# Line graphs of triangle-free regular graphs: a parent-mass comparison through squares

Research draft, 17 December 2026. Different enlargement of the girth-five line-graph theorem: squares in the root graph are arbitrary, but root degree is constant. No priority claim. The exact weighted comparison below shows the seam if the two endpoint root degrees differ.

**Theorem.** Let \(H\) be a connected \(d\)-regular triangle-free simple graph, finite or infinite. If the half-lazy simple walk on \(G=L(H)\) has nonnegative Ollivier curvature, then all spheres in \(H\) are bounded by \(d(d-1)\) from radius two onward. Interlayer edge counts are nonincreasing past the second layer. Thus both \(H\) and \(G\) have a uniform counting-volume doubling bound depending only on \(d\). The \(d\le1\) cases are immediate.

## Local dual, with degrees still arbitrary

Take any 2-path \(x-y-z\) in \(H\) and put \(a=d_H(x),b=d_H(y),c=d_H(z)\). Triangle-freeness gives \(x\not\sim z\). Put \(t=|N_H(x)\cap N_H(z)|-1\), excluding \(y\). In the line graph at adjacent edge-vertices \(e=xy,f=yz\), call a left residual point \(xu\) (with \(u\ne y\)) bad if \(d_H(u,z)>2\), and let \(R\) be their number. Right residual points are \(zv\) with \(v\ne y\); call them common-root points if \(v\in N_H(x)\cap N_H(z)\). These form a set of size \(t\). In contrast the middle-star common neighbors are the other edges incident to \(y\), of count \(b-2\).

Assign values \(0,1\) to \(e,f\); value \(1\) on the middle-star common line neighbors; \(-1,0\) to bad and not-bad left points respectively; and \(1,2\) to common-root and remaining right points respectively. These categories are disjoint in \(L(H)\) even when a root vertex \(u=v\) is common to both residual stars.

The potential is 1-Lipschitz in the full line distance. For a difference-three pair \(xu,zv\), the left point is bad and the right label \(v\) is not common-root. The edges \(xu,zv\) are not incident (coincidence \(u=v\) would make that label common-root). A length-two line path requires some intermediary edge joining endpoints of \(xu,zv\). No such edge exists: \(x z\) is absent by triangle-freeness; \(x v\) is absent by the right label condition; and \(u z,u v\) are absent because \(d_H(u,z)>2\) and \(v\sim z\). For difference-two pairs, a bad left point is not adjacent to \(f\) or to any middle-star point (the latter would give a triangle through \(x y\)), nor to a common-root right point (adjacency could only come from \(u=v\), making the left point not bad). The remaining difference-two cases are \(e\) or a not-bad left point versus a non-common-root right point; adjacency is likewise excluded by disjoint endpoints. Extend by McShane.

The exact drift inequality on \(e,f\) gives
\[
 \frac{c-2-t}{b+c-2}
 \ \le\ \frac{b-1-R}{a+b-2},
 \qquad
 R\ \le\ b-1-\frac{a+b-2}{b+c-2}(c-2-t).
 \tag{1}
\]
Indeed the ordinary \(G\)-drift at \(e\) gets \(+1\) from \(f\) and from each of the \(b-2\) middle-star points, and \(-1\) on the \(R\) bad points. At \(f\) the middle-star increments are zero, the edge to \(e\) contributes \(-1\), and there are \(c-1-t\) right increments of \(+1\). Divide by the two line-graph degrees and use \(Qg(f)-Qg(e)\le1=g(f)-g(e)\) for the half-lazy law \(Q\).

## Regular root: global consequence

When all root degrees are \(d\), (1) simplifies to \(R\le t+1\). Fix a root \(o\) of \(H\), and for any \(x\) of root distance \(i\ge2\) take the 2-path to its parent \(y\) and grandparent \(z\) along a shortest path. Every outward neighbor \(u\) of \(x\) has \(d_H(u,z)\ge(i+1)-(i-2)=3\), and so is bad. Every common \(H\)-neighbor of \(x,z\) has root distance \(i-1\), because its distances from the root are bounded below by \(i-1\) through \(x\) and above by \(i-1\) through \(z\). Thus
\[
 \#\text{children of }x\ \le R\ \le t+1\ \le\#\text{parents of }x. \tag{2}
\]
If \(E_i\) counts edges from layer \(i-1\) to \(i\), summing (2) over layer \(i\ge2\) gives \(E_{i+1}\le E_i\). Therefore \(|S_H(o,i)|\le E_i\le E_2\le d(d-1)\) for \(i\ge2\), including empty terminating layers. An integer-radius inner ball of radius \(r\) contains at least \(r+1\) vertices unless it is already the whole component. The outer ball then contains at most \(1+2r d(d-1)\) points, giving an actual relative doubling bound. Round real radii as before. The edge-path inequalities in `doubling-line-graphs-girth-five.md` transfer to \(L(H)\): \(|B_{L(H)}(e,r)|\ge |B_H(x,r)|/2\) and \(|B_{L(H)}(e,2r)|\le d\,|B_H(x,2r+1)|\) for integer \(r\ge1\).

This statement for regular roots is not subsumed by the arbitrary-degree girth-five packet: the many common-root points may occur, and are paid for by corresponding parents in the global edge count. For nonconstant degrees (1) has a genuine ratio and degree drift term; deriving (2) in full generality would be unjustified.

**Primary comparison.** [Chen–Liu–Zhang, *On Lichnerowicz sharp distance-regular graphs*, Lemmas 3.2–3.3](https://arxiv.org/pdf/2602.10396) prove the positive-curvature obstruction for regular girth-at-least-five line roots of diameter at least three, and compute precisely the positive line-graph curvature of Moore roots. Credit the Moore-positivity half of our separate inversion example to their Lemma 3.3. Their proof in the girth-at-least-five setting uses the same line-star neighbor transport structure; it does not address the square-rich parent accounting in (1)–(2) or a volume conclusion in the nonnegative regime. The latter is the only broader assertion here, and a priority search beyond that source is not complete.