# Additive graph models for all proper geodesic spaces

Proposed proof; not externally refereed.

In [Benjamini, *Coarse Geometry and Randomness* (2013), Open Problem 1.32, author PDF p. 10](https://www.wisdom.weizmann.ac.il/~itai/stflouraug24.pdf#page=10), Kozma asks whether the Euclidean plane is roughly isometric to a graph with multiplicative constant one, explicitly allowing the alternative of unbounded degree. The answer to the locally finite, not necessarily bounded-degree alternative is yes, more generally in every proper geodesic space. This is a genuinely additive statement with arbitrarily small coarse-surjectivity radius, not the usual fixed-mesh multiplicative discretization. We make no assertion about bounded degree. In particular, the bounded additive question for weighted edges of the fixed square lattice in the [SoCG 2026 *Squishy Grid Problem*, §6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/html/LIPIcs.SoCG.2026.27/LIPIcs.SoCG.2026.27.html) is a separate problem, untouched here. Targeted searches by Kozma's problem number and additive locally finite graph models found no exact earlier statement.

**Theorem.** Let \(X\) be a nonempty proper geodesic metric space. For every \(\epsilon>0\) there is a locally finite connected simple graph \(G\) with \(V(G)\subset X\) such that \(V(G)\) is \(\epsilon\)-dense and the ordinary unweighted graph metric satisfies
\[
 d_X(u,v)\le d_G(u,v)\le d_X(u,v)+1+\epsilon
 \qquad (u,v\in V(G)).
\]
In particular the inclusion is a rough isometry with multiplicative constant one in the sense of the printed Kozma question.

**Proof.** Fix \(o\in X\) and a small parameter \(a>0\), below \(1/16\). Put \(e(r)=a(1+r)^{-2}\). In each nonempty compact annulus \(j\le d_X(o,x)\le j+1\), \(j=0,1,\ldots\), take a finite \(e(j+1)\)-net of that annulus with centers in it. Their union \(V\) meets each bounded set in finitely many points and has the approximation property
\[
 \forall x\in X,\qquad \inf_{w\in V}d_X(x,w)\le e(d_X(o,x)).
\]
The infimum is attained by one of the finite annular nets. Join distinct points of \(V\) exactly when their \(X\)-distance is at most one, with graph-edge cost one. Each vertex has finite degree by local finiteness, and the triangle inequality gives \(d_G\ge d_X\) on connected pairs.

For \(u,v\in V\), take a distance-realizing arclength-parametrized geodesic \(\gamma:[0,D]\to X\) with \(D=d_X(u,v)>0\). Start at \(t_0=0\). At a current \(t_i\), with \(r_i=d_X(o,\gamma(t_i))\), take a full advance \(t_{i+1}-t_i=1-8e(r_i)\) if the remaining length exceeds that amount; otherwise take the final advance directly to \(D\). Round each intermediate \(\gamma(t_i)\) to a point of \(V\) within \(e(r_i)\); use the exact endpoints. As the geodesic advance is at most one, \(r_{i+1}\ge\max(0,r_i-1)\), hence \(e(r_{i+1})\le4e(r_i)\). The rounded endpoints of each advance are consequently at distance at most \(1-8e(r_i)+5e(r_i)\le1\), including the final shortened advance. Removing repeated vertices gives a graph walk and proves connectivity.

The slack sacrificed along the full advances is summable *uniformly over all geodesic segments*. Indeed, if two points of an arclength geodesic lie in \(B(o,R)\), their parameter separation is the distance between them and is at most \(2R\). The full-advance start parameters have separation at least \(1/2\). Thus at most five have radius below one, and at most \(2^{j+3}+1\) have radius in \([2^j,2^{j+1})\). Summing gives \(\sum_{\rm full} e(r_i)\le a(5+\sum_{j\ge0}(2^{j+3}+1)2^{-2j})<23a\). The number of full advances is their total arclength plus \(8\sum_{\rm full}e(r_i)\), and the final advance contributes at most one extra graph edge. Therefore \(d_G(u,v)\le D+1+184a\). The case \(u=v\) is automatic. Taking \(a<\min(1/16,\epsilon/184)\) proves both the metric bound and density. In Euclidean dimension at least one this construction has unbounded degrees: far from \(o\), a fixed small Euclidean ball must contain arbitrarily many of the improving mesh points, and points in a ball of diameter less than one form a clique.
