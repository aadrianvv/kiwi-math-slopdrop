# Antipodal partial cubes of every rank and minimum degree three

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** For every integer \(r\ge3\) there is a finite antipodal partial cube of rank exactly \(r\) and minimum degree exactly \(3\). For \(r\ge4\) the graph can have isometric dimension \(r+1\), the smallest possible, and exactly two vertices of degree \(3\). In particular there are infinitely many nonplanar partial cubes of minimum degree \(3\).

This answers [Knauer–Marc, *Corners and simpliciality in oriented matroids and partial cubes* (arXiv 2020, *European J. Combin.* 2023), Question 2 and the following weaker infinitude question](https://arxiv.org/html/2002.11403#S6.SS1). Their Proposition 6.1 obtains minimum degree \(4\) in arbitrary rank using three added cube coordinates, and minimum degree \(3\) in rank \(4\). The mechanism here is an elementary exact criterion for cutting down to **two** extra coordinates; the answer does not extend to **cubic** partial cubes, i.e. graphs in which *every* vertex has degree \(3\). The Desargues uniqueness question in the same paragraph remains distinct. Searches for exact constructions for Question 2 and the degree-\(3\) keywords in subsequent work and AI repositories did not locate an earlier answer.

## The two-coordinate criterion

For \(x\in\{0,1\}^n\), let \(\bar x\) denote its bitwise complement. Suppose \(A\) induces an isometric subgraph of \(Q_n\), and write \(\bar A=\{\bar x:x\in A\}\). In \(Q_{n+2}\), use coordinates \((x,y)\) with \(x\in Q_n\) and \(y\in Q_2\). Retain the following vertices and all cube edges between them:
\[
\begin{array}{c|cccc}
y&00&01&10&11\\ \hline
\text{allowed }x&A&Q_n&Q_n&\bar A .
\end{array}
\]
The resulting graph is complement-invariant and isometric **if and only if**
\[
 A\cup\bar A=Q_n.
\]

For necessity, the vertices \((x,01)\) and \((x,10)\) are always present and at Hamming distance two. Their only possible two-step cube paths pass through \((x,00)\) or \((x,11)\), so at least one must remain. For sufficiency, consider any two retained vertices. If their last coordinates agree, use an internal geodesic in their fiber. If the last coordinates differ in just one bit, at least one endpoint fiber is full; carry out all differing \(x\)-coordinate flips in that full fiber before or after the \(y\)-flip, as appropriate. If both endpoints lie in opposite truncated fibers \(00,11\), first enter a full intermediate fiber, make the \(x\)-flips there, then perform the other \(y\)-flip. If both endpoints lie in opposite full fibers \(01,10\), use the coverage condition at the starting \(x\) to make the two \(y\)-flips through a retained intermediate vertex, and then make the \(x\)-flips in the destination full fiber. Every exhibited path has exactly Hamming length. Complement invariance, which holds by construction, then makes the graph antipodal: every vertex has its cube antipode, at distance \(n+2\), and the interval between them contains all retained vertices.

## Choice of the truncated fiber, degree, and rank

For \(n\ge3\), take
\[
 A=\{x:x_1=0\}\cup\{(1,0,\ldots,0)\}.
\]
This is an \((n-1)\)-cube plus one pendant point, isometric because any geodesic out of that point can first flip \(x_1\) and then adjust exactly the remaining differing bits in the full halfcube. The coverage condition holds since \(A\) contains one full first-coordinate halfcube and \(\bar A\) the other.

In either truncated fiber the degree is its internal degree plus exactly two (both full neighbors in the last-coordinate square). Each pendant therefore has degree \(3\) in the full graph, while every other truncated vertex has degree at least \((n-1)+2\ge4\). All vertices of a full fiber have internal degree \(n\), and at least one truncated neighbor by coverage, so have degree at least \(4\) as well. The only two vertices of degree \(3\) are the antipodal pendant pair.

Recall that the rank of a partial cube is the largest \(k\) such that it has a \(Q_k\) **partial-cube minor**: one can repeatedly restrict to a coordinate halfspace or contract all edges of a coordinate class. In the cube realization, coordinate contraction is projection dropping that bit. For clarity, the fibers of this projection are singletons or edges, and if two projected vertices are adjacent in the cube their chosen preimages are at distance at most two. The isometric path between preimages either already realizes the edge or does so after contracting a flip of the discarded coordinate, so the projected graph is induced as required.

Dropping \(x_1\) gives all of \(Q_{n+1}\), since each \(y\)-fiber includes one full first-coordinate halfcube. The constructed graph is a proper subset of \(Q_{n+2}\); it cannot contain a \(Q_{n+2}\) partial-cube minor even just by vertex count. Thus its rank is exactly \(n+1\). Its isometric dimension is exactly \(n+2\) since it has an antipodal pair at distance \(n+2\). This is optimal for rank \(n+1\) and minimum degree \(3<n+1\): a rank-\(r\) isometric subgraph of \(Q_r\) must have at least \(2^r\) vertices from its cube minor and hence equal \(Q_r\), whose degree is \(r\).

Set \(n=r-1\) for every \(r\ge4\), and use \(Q_3\) itself for \(r=3\). Coordinate contractions are ordinary graph-minor operations, so the cases \(r\ge4\) are nonplanar by their \(Q_r\) minor: \(Q_4\) is bipartite with \(16\) vertices and \(32>2(16)-4\) edges. The ranks differ, yielding infinitely many nonisomorphic examples.
