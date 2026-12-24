# An adjacency spectral gap under a weak curvature bound

Proof-checked addendum to the [star-satellite and line-graph sphere arguments](doubling-line-satellites-spectral.md), 17 December 2026. This uses the published computer-assisted extension tests of Acharya–Jiang and an additional explicit arithmetic obstruction. It is separate from the immediate corollary at their first accumulation threshold.

## 1. Claim and inputs

Write \(Q_x\) for the half-lazy simple random walk law at \(x\) in a connected locally finite simple graph \(G\), with \(W_1\) using its unweighted graph distance. Write \(A_G\succeq-\lambda I\) for the lower bound on the unnormalized adjacency quadratic form on **finitely supported** real vectors. Put \(\lambda=95/47\).

**Proposition.** There is an absolute \(N\) such that if \(|V(G)|>N\) (including infinite graphs), \(A_G\succeq-\lambda I\), and
\[
 W_1(Q_x,Q_y)<7/6 \qquad\text{for every edge }xy,
\]
then every finite induced subgraph of \(G\) is a generalized line graph. In particular \(A_G\succeq-2I\).

Consequently when the degree is bounded by \(D\) and Ollivier curvature is **nonnegative**, the hypothesis \(A_G\succeq-(95/47)I\) implies the uniform sphere bound, linear upper growth and counting doubling of the companion notes: apply the proposition followed by their generalized-line conclusion if \(|V(G)|>N\), and otherwise use \(N\) as a sphere bound. The weaker strict curvature bound alone is used for the gap, not for the sphere conclusion.

Use [Acharya–Jiang, *Beyond the classification theorem of Cameron, Goethals, Seidel, and Shult*](https://doi.org/10.1017/S0963548325100278) (also [arXiv:2404.13136](https://arxiv.org/pdf/2404.13136)), Theorems 2.2–2.3, Lemma 2.5 and Propositions 2.11 and 8.4. The last two tests are computer-assisted in their Appendix A. Here are the precise inputs.

* Generalized line graphs have adjacency bounded below by \(-2\); the finite class has 31 minimal forbidden **induced** subgraphs.
* For a finite graph \(F\), a nonempty \(R\subset V(F)\) (possibly all of \(V(F)\)), a path extension adds a path on \(m\) new vertices, joining its first vertex to exactly \(R\) in \(F\). If for every \(R\) the limiting least eigenvalue as \(m\to\infty\) is **strictly below** \(-\lambda\), then all sufficiently large connected finite graphs with least eigenvalue at least \(-\lambda\) exclude \(F\) as an induced subgraph. By zero extension this also excludes \(F\) in every infinite connected graph with the same quadratic lower bound: any fixed occurrence would persist in arbitrarily large finite connected induced subgraphs.
* Of the minimal obstructions other than \(E_6\), all rooted choices pass this strict test except one, the rooted \(E'_6\) of [Figure 12](https://arxiv.org/pdf/2404.13136#page=26). Here \(E_6\) is the tree with three arms of lengths \(1,2,2\). Every connected seven-vertex induced extension of \(E_6\) other than the tree \(E_7\) of arm lengths \(1,2,3\) passes the strict test for every root set.
* In the order \(c,a,b,h,d,e\), \(E'_6\) has edges
\[
 ca,cb,ab,ch,cd,de.
\]
The exceptional root set is \(\{e\}\) alone.

We will show that every seven-vertex graph \(F\) obtained from this last graph by adding a vertex \(z\) with a nonempty neighborhood other than exactly \(\{e\}\) in \(E'_6\) passes the strict test for every root set. Only this last assertion requires new spectral arithmetic.

## 2. A seven-vertex obstruction at the exceptional root

Let \(R\) be the chosen root set of \(F\), and let \(B\) be the neighborhood of \(z\) in \(E'_6\). If \(R\) misses \(E'_6\), it consists of \(z\), and the resulting extension is just a path extension of \(E'_6\) at \(B\ne\{e\}\) with one more path vertex. If \(R\cap V(E'_6)\) is nonempty but not \(\{e\}\), delete \(z\) and apply the same input with that intersection as the root set; interlacing can only lower the least eigenvalue in the original extension. Thus it remains to treat \(R=\{e\}\) or \(R=\{e,z\}\). Write \(r=1_{z\in R}\), and \(b\) for the six-entry indicator vector of \(B\).

Eliminating the \(m\) new path vertices from the shifted adjacency matrix by Schur complements leaves
\[
 \lambda I+A_F-t_m\,1_R1_R^{T},\qquad t_0=0,\qquad
 t_{j+1}=1/(\lambda-t_j).
\]
Indeed the path block is positive definite as \(\lambda>2\), and elimination from the far end gives this recursion. The multipliers increase to the smaller root \(t=(95-3\sqrt{21})/94\) of \(t^2-\lambda t+1=0\), which strictly exceeds \(\tau=8643/10000\). Thus it suffices to show non-positive-semidefiniteness at multiplier \(\tau\): then some finite path length gives a strictly negative direction, and all longer extensions retain that strictly subthreshold eigenvalue bound by interlacing.

Use the fixed vector
\[
 q=(1000,-331,-331,-495,-864,747)^T
\]
on \(E'_6\) and an arbitrary scalar \(u\) on \(z\). At multiplier \(\tau\) this quadratic form is
\[
 C+2u(b^Tq-r\tau q_e)+(\lambda-r\tau)u^2,\qquad
 C=q^T(\lambda I+A_{E'_6})q-\tau q_e^2
   =108246011/470000<231 .
\]
The subset sums \(b^Tq\) for \(B\ne\varnothing,\{e\}\) have absolute value at least 57 and lie outside \((590,669)\). To see this, start with the four values \(0,747,1000,1747\) and subtract one element of
\[
 \{0,331,662\}+\{0,495,864,1359\},
\]
omitting the two prohibited sums \(0,747\) obtained by subtracting zero. Hence for \(r=0\) the absolute mixed coefficient before the factor \(2u\) is at least 57, and for \(r=1\) it exceeds 23 since \(\tau q_e=645.6321\). In either case its square is \(>231\lambda>C(\lambda-r\tau)\). The quadratic is strictly negative at its minimum. This proves the required strict test.

## 3. Curvature excludes the two surviving shapes

Take \(N\) to exceed the maximum of the finitely many thresholds supplied by Lemma 2.5 for the strict tests above. Thus a minimal forbidden induced subgraph in \(G\) could only be \(E_6\) or \(E'_6\).

If an induced \(E_6\) occurs, each vertex outside it but adjacent to it must extend it to an \(E_7\). This means that the outside vertex has one neighbor there, a tip of a length-two arm: deleting the new leaf must leave the lengths \(1,2,2\). In particular the center \(c\) and the middle vertex \(d\) of either length-two arm have exactly their displayed neighborhoods, of sizes \(3,2\). Write \(e\) for the tip beyond \(d\). If instead an induced \(E'_6\) occurs, §2 shows that every outside vertex touching this graph attaches only at \(e\), and \(c,d\) have degrees \(4,2\).

In either case set \(h(c)=0,h(d)=1,h(e)=2\) and \(h=-1\) on the other neighbors of \(c\). These values are 1-Lipschitz on the union of the closed stars in the **ambient** graph: the only possible issue is a path of length at most two from one of those other neighbors to \(e\), excluded by the listed induced edges and by the fact none of the other neighbors of \(c\) has an outside neighbor. It follows directly by testing any coupling that
\[
 W_1(Q_c,Q_d)\ \ge\ Q_d h-Q_c h
 =1+\frac{\deg(c)-2}{2\deg(c)}
 \ \ge\ 7/6 .
\]
This is a contradiction. Hence no finite induced subgraph contains a minimal obstruction. The quadratic lower bound \(-2\) follows by applying the generalized-line spectral inequality on the finite support. The proof uses neither curvature on finite truncations nor a global reconstruction of a single infinite root graph.

The interval above \(-2\) in this statement is a gap for weakly curved large graphs, not a classification of all graphs with smallest eigenvalue just below \(-2\), and no optimality of \(95/47\) is asserted.
