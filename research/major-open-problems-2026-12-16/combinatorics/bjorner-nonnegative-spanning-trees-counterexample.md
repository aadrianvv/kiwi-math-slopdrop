# Björner’s nonnegative spanning-tree conjecture fails for every proposed order

**Statement and scope.** In the [2017 Oberwolfach Combinatorics report, Problem Session (2), printed p. 75](https://ems.press/content/serial-article-files/46666#page=71), Anders Björner asks whether every real zero-sum weighting of the edges of \(K_n\), for \(n\ge8\), gives at least \(2n^{n-3}\) nonnegative spanning trees. No: the construction below is strictly below this threshold for every \(n\ge3\). The number \(2n^{n-3}\) is the count of trees **containing** a specified edge, attained by assigning one large positive weight and assigning all the others the same negative weight. The explanatory sentence after the displayed conjecture in the report reverses that sign and would count trees avoiding the edge; the quantitative displayed conjecture is unambiguous. This is a statement about weights on graph edges and sums over spanning trees, not weights on graph vertices and sums over edges as in [Király–Kulkarni–McMeeking–Mundinger](https://egres.elte.hu/tr/egres-18-11.pdf) and the graph cases of [Džavoronok](https://arxiv.org/abs/2605.22708). As an MMS-hypergraph question the tree system has nonconstant codegrees, outside the constant-codegree theorem of [Huang–Sudakov](https://arxiv.org/abs/1309.2549). A targeted search by author, report, threshold and the MMS formulation found no earlier instance of the same counterexample.

## 1. An exact counterexample

Fix a vertex \(v\) and an edge \(e\) incident with \(v\). Set \(m=\binom n2\) and
\[
 w(f)=1-n{\bf1}_{\{v\in f\}}+m{\bf1}_{\{f=e\}}.
\]
The total is \(2m-n(n-1)=0\). Any spanning tree \(T\) has
\[
 w(T)=n-1-n\,d_T(v)+m{\bf1}_{\{e\in T\}}.
\]
If \(e\notin T\) the weight is at most \(-1\), and if \(e\in T\) the weight is nonnegative exactly when \(d_T(v)\le\lfloor n/2\rfloor\), since \((m+n-1)/n=n/2+1/2-1/n\). In particular the star centered at \(v\) contains \(e\) but is negative. Vertex symmetry and Cayley’s formula give \((n-1)n^{n-2}/\binom n2=2n^{n-3}\) trees containing \(e\); now strictly fewer are nonnegative.

Prüfer coding gives \(\binom{n-2}{d-1}(n-1)^{n-1-d}\) trees with \(d_T(v)=d\). By symmetry among the \(n-1\) possible neighbors of \(v\), a fraction \(d/(n-1)\) of these contain the chosen \(e\). The number of nonnegative trees in this construction is therefore exactly
\[
 \frac1{n-1}\sum_{d=1}^{\lfloor n/2\rfloor}
 d\binom{n-2}{d-1}(n-1)^{n-1-d}.
\]
For the first proposed order \(n=8\), this is \(64,974\), versus the conjectured threshold \(65,536\).

## 2. Which individual trees can be removed while keeping the fixed-edge support?

Here is a structural explanation, not a claim about the actual global minimum. For \(n\ge3\), fix \(e\) and a tree \(T\ni e\). There exists a zero-sum weighting for which every tree avoiding \(e\) is negative and \(T\) too is negative **if and only if** \(\Delta(T)>n/2\).

For sufficiency choose \(v\) any vertex with \(d_T(v)>n/2\) and use the formula in §1. It is valid whether or not \(v\) is incident with \(e\). For necessity, suppose \(\Delta(T)\le n/2\). In \(G=K_n-E(T)\) give every edge the fractional coordinate \(2/(n-2)\). Its total is \(n-1\). For a vertex subset \(S\) of size \(s\le n-2\), the internal coordinate sum is at most \(s(s-1)/(n-2)\le s-1\) when \(s\ge1\). If \(S=V\setminus\{u\}\), the unscaled number of its edges is \(\binom{n-1}{2}-(n-1)+d_T(u)\le (n-2)^2/2\), giving the same inequality. Thus the vector lies in the spanning-tree polytope by the [Edmonds rank inequalities](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-40%3AGreedyAlg.pdf#page=3) (sum the internal-vertex inequalities over the components of any edge subset). It is a convex combination of trees avoiding \(e\), so its weighted sum is negative. That weighted sum is \(2w(E(G))/(n-2)=-2w(T)/(n-2)\), and hence \(w(T)>0\).

The necessity applies to arbitrary zero-sum weights under the fixed-edge support requirement, but no such requirement is assumed for the original conjecture. Nor does the criterion say all high-degree trees can be removed by one common weighting.
