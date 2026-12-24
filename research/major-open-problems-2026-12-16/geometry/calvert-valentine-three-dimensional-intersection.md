# Two compact 3-convex polyhedra in R³ can have non-5-convex intersection

**Theorem.** There are full-dimensional, compact polyhedral sets \(E,F\subset\mathbb R^3\), both star-shaped with the same interior center, such that each is 3-convex and \(E\cap F\) is not 5-convex. Thus the sharp universal intersection bound for two compact 3-convex sets is 6 in dimension three and higher.

Here a set is \(m\)-convex if among every \(m\) distinct points some pair's entire segment lies in the set. This answers the **intersection** branch of Croft–Falconer–Guy [A38, printed p.47](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html). [Eggleston 1982](https://doi.org/10.1017/S0305004100059636) credits Calvert's London thesis with the positive bound 5 in the plane. More recently, [Ian Calvert's June 2016 MathOverflow question](https://mathoverflow.net/questions/242073/intersection-of-valentine-convex-sets) explicitly states the bound 5 in both dimensions two and three for compact sets, without giving the proof. The construction here disproves the dimension-three assertion as stated; the planar theorem is unaffected. No claim here concerns the Minkowski-sum or finite convex decomposition branches of A38.

## 1. Geometry and the two types of removal

Take the triangular bipyramid \(P=\operatorname{conv}\{j,i,a,b,c\}\), where
\[
 j=(0,0,1),\quad i=(0,0,-1),\quad
 a=(1,0,0),\quad b=(-1/2,1,0),\quad c=(-1/2,-1,0).
\]
Color the ten pairs by complementary 5-cycles: red \(j-i-b-c-a-j\), blue \(j-b-a-i-c-j\). Every pair except \(ji\) is an exposed edge of \(P\). For each such edge \(e=pq\) use an affine deficit \(d_e\) equal to zero at its endpoints and at least 1 at every other vertex. Explicitly write \(u=(x,y)\); for \(r\in\{a,b,c\}\), take \(v_a=(1,0),v_b=(-1,1/2),v_c=(-1,-1/2)\) and set \(d_{jr}=1-v_r\cdot u-z\), \(d_{ir}=1-v_r\cdot u+z\). For \(ab,ac,bc\) use \(1-v\cdot u\) with \(v=(1,3/2),(1,-3/2),(-2,0)\), respectively.

For an ordered edge \(e=pq\), set \(\lambda_e(x)=\langle x-p,q-p\rangle/|q-p|^2\) and \(\ell_e=\lambda_e-t_e\). Use \(t_{ib}=7/8,\ t_{bc}=1/2,\ t_{ca}=1/12\), with the displayed endpoint order, for the three red exposed edges not incident to \(j\); use \(t_e=1/2\) in either order for every blue edge. Write
\[
 \varepsilon=10^{-4},\qquad
 O_e=\{x\in P:d_e(x)<\varepsilon(1/24-|\ell_e(x)|)_+\}.
\]
The notation \((s)_+=\max(s,0)\) makes the profile nonnegative. On \(P\), \(O_e\) is equivalently the intersection of the two relative open halfspaces \(d_e\pm\varepsilon\ell_e<\varepsilon/24\).

The fourth red removal will exclude a piece of both \(ji\) and \(ja\). Put
\[
 H(x,y,z)=1-z,\qquad G(x,y,z)=z-1-3x,\qquad
 O_j=\{x\in P:0<H(x)<1/10,\ G(x)<0\}.
\]
Thus \(G(j)=0,\ G(i)=-2,\ G(a)=-4,\ G(b)=G(c)=1/2\). Let \(E\) be \(P\) minus \(O_j,O_{ib},O_{bc},O_{ca}\), and let \(F\) be \(P\) minus all five blue removals.

These sets are finite unions of closed polytopes, since each removed set is a relative open intersection of finitely many halfspaces. Both retain the five vertices: on-edge vertices have \(|\ell_e|\ge1/12>1/24\), off-edge vertices have \(d_e\ge1>\varepsilon/24\), and the near-apex removal misses all vertices by the height cutoff. The center point \(s=(-2/5,0,0)\) is interior to \(P\), has \(H(s)=1,\ G(s)=1/5\), and all deficits \(d_e(s)\ge1/5\); hence it is interior to both sets. The edge-removal bound below shows no edge-removal can block a pair involving \(s\). For \(x\in E\), if \(H(x)\ge1/10\), its segment to \(s\) never enters \(O_j\), by affinity of \(H\). If \(H(x)<1/10\), then \(G(x)\ge0\), and affinity of \(G\) again keeps the segment out of \(O_j\). Thus both sets are star-shaped with center \(s\).

## 2. A finite certificate for all triples, not just vertex triples

Call a pair blocked by a removal if both endpoints are in the retained set and the segment meets that removal. An edge removal \(O_e\) can block \(x,y\) only if
\[
 d_e(x),d_e(y)<3\varepsilon
 \quad\text{and}\quad
 \ell_e(x),\ell_e(y)\ \text{have strictly opposite signs}.                 \tag{1}
\]
Indeed \(g(v)=(1/24-|v|)_+\) is 1-Lipschitz and convex separately on each closed halfline. Affinity therefore precludes blocking when both endpoint parameters are on one closed halfline. If blocking occurs at \(z=(1-t)x+ty\), \(0<t<1\), the endpoint inequality \(d_e(x)\ge\varepsilon g(\ell_e(x))\) and the Lipschitz inequality at \(z\) give \(d_e(y)<\varepsilon[g(\ell_e(x))+|\ell_e(y)-\ell_e(x)|]\le3\varepsilon\); exchange \(x,y\) for the other endpoint. Here \(\operatorname{diam}(P)=2\) and \(\ell_e\) is 1-Lipschitz since all edge lengths exceed 1.

If \(d_e(x)<3\varepsilon\), write \(x\) as a convex combination of the five vertices. The total weight off \(e\) is then \(<3\varepsilon\), so normalizing the two endpoint coefficients gives a point of \(e\) within \(6\varepsilon\) of \(x\). Likewise, if two different edge removals are incident to \(x\) in a proposed bad triple, summing the two deficits shows that the edges share a vertex \(v\): otherwise every vertex contributes at least 1 to the sum, whereas the sum is \(<6\varepsilon<1\). The combined weight off \(v\) is \(<6\varepsilon\), so \(|x-v|<12\varepsilon\). Because \(|\ell_e(v)|\ge1/12>12\varepsilon\) at either end of each chosen edge, such an \(x\) has the same strict longitudinal sign as \(v\) for either incident removal.

It follows that no triple can be blocked solely by edge removals from a triangle-free edge set. Assign one blocking edge to each of the three pairs. If all are equal, the two longitudinal signs in (1) cannot separate all three pairs. If two labels are one edge \(e\) and the remaining one \(f\ne e\), both endpoints of the \(f\)-pair are within \(12\varepsilon\) of the same vertex \(e\cap f\), contradicting their opposite \(f\)-signs. If all three labels are different, each point is within \(12\varepsilon\) of the vertex shared by its two labels, and the opposite signs force those three shared vertices to be distinct. The three labels would then form a triangle. This proves 3-convexity of \(F\), and also rules out an \(E\)-triple using only the three red edge removals.

For \(E\), an \(O_j\)-blocked pair must have one endpoint with \(H<1/10\) and the other with \(H\ge1/10,\ G<0\). Indeed a retained point with \(H<1/10\) has \(G\ge0\) (including \(j\)); a segment can enter \(O_j\) only with one endpoint below the height cutoff, and if both were below it there would be no negative \(G\). The near-\(j\) endpoint has weight \(>9/10\) at \(j\) in every convex representation because \(H\ge1\) at the other vertices. None of the three red edges \(ib,bc,ca\) contains \(j\), so its deficit at that endpoint is \(>9/10\), in contradiction with (1) if this point is also incident to a red edge-blocked pair. Thus a blocked triple with exactly one \(O_j\)-label is impossible, and three \(O_j\)-labels are impossible by the two height classes. With exactly two \(O_j\)-labels, they must share the near endpoint (otherwise the remaining edge-labeled pair would have two near endpoints). The remaining pair has \(G<0\) at both endpoints.

That last pair cannot be blocked by a red edge \(e\). To see this quantitatively, for an endpoint \(x\) with \(G(x)<0\) and \(d_e(x)<3\varepsilon\), choose the point \(x'\in e\) above with \(|x-x'|<6\varepsilon\). Thus \(G(x')<24\varepsilon\) since \(\operatorname{Lip}(G)<4\). At the three red notch centers \(q_e\) defined by \(\ell_e=0\) on \(e\), the values of \(G\) are \(3/16,1/2,1/8\), respectively. The change in \(G\) per unit \(\lambda_e\) on each such edge is at most \(9/2\). Hence \(G\ge1/16\) on the part \(|\ell_e|\le1/72\). The sublevel \(G<24\varepsilon<1/16\), if nonempty, lies entirely on one longitudinal side and at parameter distance \(>1/72\) from zero, by affinity along \(e\). Since \(\ell_e\) changes by \(<6\varepsilon<1/72\) between \(x'\) and \(x\), all eligible endpoints have the same strict sign, contradicting (1). This finishes 3-convexity of \(E\).

## 3. Sharpness

Every chosen edge removal contains its specified edge center \(q_e\); the vertex removal \(O_j\) meets the relative interiors of \(ji\) and \(ja\) because \(H(j)=G(j)=0\) and the respective other endpoints have positive \(H\) and negative \(G\). Thus among the five common vertices every red segment fails inclusion in \(E\), and every blue segment fails inclusion in \(F\). This disproves 5-convexity.

The elementary Ramsey upper bound is dimension free: if no pair among six points has its segment in both sets, color each failed pair by a set that fails it. At any vertex three incident edges have one color; either an edge between their endpoints has that color, making a monochromatic triangle, or all three opposite edges have the other color. Either is contrary to 3-convexity of that set. This is sharp in every dimension \(d\ge3\) by taking products of the construction with \([-1,1]^{d-3}\). Products with a convex factor preserve 3-convexity (if two projected points coincide they already see each other), and the original five witnesses lift at one common factor point.
