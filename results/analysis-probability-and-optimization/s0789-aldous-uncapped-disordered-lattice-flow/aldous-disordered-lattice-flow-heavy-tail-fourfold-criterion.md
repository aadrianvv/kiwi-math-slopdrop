# The exact finite-volume heavy-tail condition for Aldous's lattice flow

[Aldous, *Optimal flow through the disordered lattice*, Ann. Probab. 35 (2007), §5.4, printed p. 435](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=39) suggests that \(\mathbb E c^{1/4}<\infty\) is necessary, citing the minimum of the four incident costs at a vertex. In fact for nonnegative iid costs that argument yields the strictly weaker condition
\[
  I_4:=\int_0^\infty \mathbb P(c>t)^4\,dt<\infty.
  \tag{1}
\]
It is the exact condition for a finite expected optimum at any fixed capacity \(B>1/4\) for all sufficiently large finite tori. At a sufficiently large absolute finite \(B\), it also gives a uniform bound on the normalized mean. We do not assert existence of the normalized large-torus limit for unbounded laws; that part of §5.4 is separate.

Use Aldous's \(N^{-3}\) unit of demanded path mass for every ordered pair of vertices of the \(N\)-torus, and unoriented edge cost \(c_e f_e^2\). At each vertex \(x\), all the flow it sends to other vertices must use an incident edge, so \(\sum_{e\ni x}f_e\ge(N^2-1)N^{-3}\). Its incident cost is at least \(\min_{e\ni x}c_e\) times one fourth the square of this quantity. Thus if \(I_4=\mathbb E\min(c_1,c_2,c_3,c_4)=\infty\), the expectation is infinite at every \(N\) with four distinct incident edges, independently of any capacity.

## 1. Four local detours and a uniform normalized bound

An adjacent pair such as \((0,0),(1,0)\) has four mutually edge-disjoint paths within sup-distance 2 of \((0,0)\), all of length at most 9: the direct edge, the length-3 paths around the upper and lower unit squares, and
\[
 (0,0),\,(-1,0),\,(-1,1),\,(-1,2),\,(0,2),\,(1,2),\,
 (2,2),\,(2,1),\,(2,0),\,(1,0).
\]
Use rotations and translations for the other edges. These choices embed injectively in every torus of side \(N\ge6\). Start with the all-pairs shortest-coordinate path flow, horizontal first, using a fixed translation-invariant choice for cyclic ties. In each direction its edge load is \(N^{-1}\mathbb E d_N(U,V)\le1/4\), where \(d_N\) is cyclic distance and \(U,V\) are independent uniform cyclic coordinates.

Replace each edge of each such path by the cheapest of its four detours in linear cost \(\sum c\), and delete any resulting cycles. Denote the minimum detour cost for \(e\) by \(\tau_e\). Independence of the four disjoint edge sets and a union bound within each route give
\[
 \mathbb P(\tau_e>t)\le 9^4\mathbb P(c>t/9)^4,\qquad
 \mathbb E\tau_e\le 9^5 I_4.
\]
No independence between the detours of different original edges is needed. A repaired edge can receive traffic only from original edges whose positive-coordinate anchor lies within sup-distance 2 of either fixed endpoint of that repaired edge (both endpoints of any used edge are vertices of the chosen detour). There are at most \(2\cdot 25\) such original edges, each with original load at most \(1/4\). Thus the repaired maximum load is at most \(B_0=25/2\). Its quadratic cost is bounded by \(B_0\) times its linear cost, which is at most \(\sum_e f^0_e\tau_e\) for the original loads \(f^0_e\). Consequently for every \(B\ge B_0\) and every \(N\ge6\),
\[
 N^{-2}\mathbb E\operatorname{cost}_{(N)}(\mathbf c,B)
 \le (B_0/2)9^5 I_4.
 \tag{2}
\]

## 2. Finite expected cost at any fixed \(B>1/4\)

Fix \(B>1/4\). There is a deterministic \(N_0(B)\) above which one can avoid any given set \(F\) of at most three edges and still route all pairs with load at most \(B\). To see this mark as forbidden row labels those containing a horizontal edge in \(F\), and as forbidden column labels those containing a vertical edge in \(F\). Fix a large integer \(L\). For each endpoint, replace each of its forbidden coordinate labels by a uniform choice among \(L\) healthy coordinate labels within cyclic distance \(L+3\), leaving healthy labels fixed, with independent choices. For \(N\) large enough each such choice set exists. The proxy of a uniform endpoint has point mass at most \(N^{-2}(1+3/L)^2\); in each coordinate this follows because at most three forbidden labels can contribute mass \(1/(NL)\) each to a given healthy label.

Give each original demand pair independent proxy choices and use horizontal-first shortest-coordinate routing between the proxies. The horizontal segment starts on a healthy row and the vertical segment ends on a healthy column, so neither uses \(F\). Each ordered proxy pair has total demand at most \(N^{-3}(1+3/L)^4\), by the product of the proxy marginal bounds and total demand \(N\). Thus the bulk load is at most \((1+3/L)^4/4\) on every edge. Connect each endpoint to its proxy by a short coordinate path, replacing each chosen step if necessary by one of its four detours that avoids \(F\) (three forbidden edges cannot hit all four edge-disjoint choices). Delete cycles in the connector. The connector lies within sup-distance \(O(L)\) of the original endpoint, and an edge receives connector mass at most \(O(L^2/N)\) because at most \(O(L^2)\) original endpoints can contribute, and each contributes total entering plus leaving mass \(2/N\). Delete cycles of the finally concatenated paths as well. Choose \(L=L(B)\) and then \(N_0(B)\) so the sum of these two load bounds is at most \(B\), uniformly in \(F\).

Take \(F\) to be the three most expensive edges, breaking ties deterministically. All used costs are at most the fourth largest cost \(C_{(4)}\) in the torus. By independence and a union bound over quadruples, \(\Pr(C_{(4)}>t)\le\binom{2N^2}{4}\Pr(c>t)^4\). Thus (1) gives a finite bound on the expected feasible cost \(2N^2B^2\mathbb E C_{(4)}\) for each fixed \(N\ge N_0(B)\). This last argument does not give a uniform bound in \(N\).

**Strict improvement of the stated necessary condition.** A survival tail \(t^{-1/4}(\log t)^{-1/2}\) for \(t\ge e\), extended monotonically to a survival function, has finite \(I_4\) but infinite \(\mathbb E c^{1/4}\). It satisfies (2) and the finite-volume assertion for every fixed \(B>1/4\). The source's fixed finite-volume obstruction is therefore corrected sharply. Targeted searches under the original paper's title, heavy-tailed edge costs, and the quarter-moment question found no same statement; no novelty is claimed for the layer-cake identity or the elementary edge-connectivity observation in isolation.