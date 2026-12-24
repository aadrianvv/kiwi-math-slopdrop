# The exact near-minimal spanning-tree constant on the disordered lattice

## 1. Result and exact prior scope

In the disordered lattice model of Aldous–Bordenave–Lelarge, let \(Q_m=\{1,\ldots,m\}^d\), \(d\ge2\), have nearest-neighbor edges with independent identically distributed nonnegative lengths of bounded continuous density \(f\) and finite mean. Put \(n=m^d\), denote the MST by \(T_m\), and, exactly as in their (3), put
\[
 E_m(\delta)=\min_{T':\,|T'\setminus T_m|\ge\delta n}
                    \frac{\operatorname{len}(T')-\operatorname{len}(T_m)}{n}.
\]
The trees span all of \(Q_m\); the inequality rounds the number of changed edges up. For every fixed \(0<\delta<1/5\), the expectation has a limit \(E(\delta)=\lim_{m\to\infty}\mathbb E E_m(\delta)\). On the full independently weighted lattice let
\[
 W_e=\inf_{\pi:u\leadsto v,\ e\notin\pi}\max_{g\in\pi}\xi_g,\quad e=\{u,v\},
 \qquad A=d\,\mathbb E f(W_{\{0,e_1\}}).
\]
Then \(0<A<\infty\), and
\[
                     \boxed{\displaystyle E(\delta)\sim \frac{\delta^2}{2A}
                         \quad(\delta\downarrow0).}                  \tag{1}
\]
The asymptotic also holds directly with the inner limit replaced by either liminf or limsup. No comparable Euclidean conclusion, or joint \(m,\delta\) limit, is asserted here.

Primary source: D. Aldous, C. Bordenave and M. Lelarge, *Near-minimal spanning trees: a scaling exponent in probability models*, Ann. Inst. H. Poincaré Probab. Statist. 44 (2008), 962–976, https://doi.org/10.1214/07-AIHP138 ; author's PDF https://www.di.ens.fr/~lelarge/papiers/2008/AIHP138.pdf#page=3 . Their §1.2 (2) proposes the exact constant \(1/(2f_\mu(0+))\), with \(\mu\) counting positive excesses per vertex; §1.3 Model 1 has the distribution above, and Theorem 2 proves finite nonzero quadratic bounds with the inner limsup/liminf rather than the limit and the stated exact coefficient. Our \(A\) is exactly their \(f_\mu(0+)\) in the lattice model. Their Lemma 5 implies the lower exchange bound below; we give a simultaneous linear algebra proof also useful for the upper bound. Targeted searches for subsequent exact lattice asymptotics did not find an earlier proof of (1).

## 2. Attainment and excess measure

It suffices first to assign iid uniform \([0,1]\) labels \(U_g\) and later pass through the increasing quantile for \(f\). Alexander, *Percolation and minimal spanning forests in infinite graphs*, Ann. Probab. 23 (1995), 87–104, Prop. 2.2 and the following paragraph, https://www.stat.berkeley.edu/users/aldous/206-SNET/Papers/alexander.pdf#page=6 , gives simultaneous uniqueness of infinite components at all closed threshold levels for this stationary lattice model. In particular this is not a separate-a.s.-for-each-level assertion. For any fixed \(q<1\), condition on \(U_e>q\), which leaves the joint law of all other labels unchanged and removes \(e\) for every level \(p\le q\). Thus the edge-deleted graph inherits simultaneous uniqueness for \(p\le q\). Take countably many \(q\uparrow1\), and then countably many \(e\); level 1 is connected after deleting any one edge. The actual threshold argument therefore applies even at the critical level, without a no-infinite-cluster-at-critical hypothesis.

For \(e\) deleted, let \(b_e\) be the infimum of levels at which the endpoints connect. A finite square detour gives \(b_e<1\). If they are in different components at level \(b_e\), at least one is finite. All its finitely many available outgoing labels are strictly greater than \(b_e\), so there cannot be a connection just to the right of \(b_e\), a contradiction. Hence a finite witnessing path exists at \(b_e\), and the maximum on it equals \(b_e\). The increasing quantile maps this attained minimum to an attained minimum for the lengths, regardless of gaps in their support. All edge lengths are distinct a.s.; every witness of \(W_e\) contains the same unique edge of that length. Denote that edge by \(g(e)\) and let \(R_e\) be the least integer radius of an attaining path measured in sup distance from the positive-orientation initial endpoint of \(e\). These variables are measurable, translation covariant, and determined without the mark at \(e\).

Write \(\Delta_e=\xi_e-W_e\) and define the one-sided positive-gap count per vertex \(U(x)=d\,\mathbb P(0<\Delta_e\le x)\), for a fixed coordinate edge; coordinate symmetries make the choice immaterial. Independence, the bounded continuous density, and dominated convergence give \(U(x)=Ax+o(x)\), and in fact its density for \(x>0\) is \(d\,\mathbb E f(W_e+x)\). Since \(W_e\) is the weight of some sampled edge and \(f(\xi_g)>0\) a.s. for each edge \(g\), \(A>0\). For fixed \(R\), impose \(R_e\le R\) in the definition of \(U\), calling the resulting count \(U_R\) and the corresponding truncated excess first moment \(K_R\). Then
\[
 U_R(x)=A_R x+o_R(x),\qquad K_R(x)=A_R x^2/2+o_R(x^2),\qquad
 A_R=d\,\mathbb E[f(W_e)\mathbf 1_{\{R_e\le R\}}]\uparrow A.
\]
All the observed unit-edge fields satisfy the multiparameter ergodic theorem on cubes, being translation-covariant functions of the iid marks.

Let \(W_{e,m}\) be the analogous edge-deleted threshold restricted to \(Q_m\), and put \(\Delta_{e,m}=\xi_e-W_{e,m}\). For fixed \(R\), these thresholds coincide with the infinite ones whenever \(R_e\le R\) and the radius-\(R\) ball is contained in the cube. The boundary is \(o_R(n)\); the limiting proportion of other possibly changed edges is at most \(d\,\mathbb P(R_e>R)\). Sending \(R\to\infty\) proves almost sure and mean convergence of empirical sums per vertex of every fixed bounded measurable function of \(\Delta_{e,m}\) to the corresponding infinite-volume expectation times \(d\). In particular this identifies the measure \(\mu\) from the source and shows \(f_\mu(0+)=A\).

## 3. Sharp lower and upper bounds

For a finite MST \(T\) with distinct lengths and any other tree \(T'\), index a matrix over \(\mathbb F_2\) by rows \(g\in T\setminus T'\) and columns \(e\in T'\setminus T\). The column for \(e\) gives incidences along the unique \(T\)-path of \(e\). This square matrix is invertible: a kernel vector would give a nonempty symmetric difference of fundamental cycles contained in \(T'\), impossible for a tree. Expanding the determinant matches the inserted edges injectively to deleted edges on their respective \(T\)-paths. For a non-MST edge, the maximum along that path equals the edge-deleted threshold, since a strictly lower path would cross the cut obtained by deleting the maximum MST edge and violate minimality. Also an edge is outside the MST exactly when its positive gap is strictly positive, by Kruskal. The paired length increases thus give
\[
 E_m(\delta)\ge \delta x-
   n^{-1}\!\sum_{e\in Q_m:\,0<\Delta_{e,m}\le x}(x-\Delta_{e,m}).
\]
Taking the expectation limit inferior, using the empirical transfer and layer-cake, gives \(\delta x-\int_0^x U(s)\,ds\). Choose \(x=\delta/A\) for the lower coefficient in (1).

For the upper bound use candidates \(e\) with \(R_e\le R\), \(0<\Delta_e\le x\), and the witnessed ball contained in \(Q_m\). Their finite fundamental cycles have \(g(e)\) as unique longest old edge. The obstacle to performing these exchanges is only repeats of \(g(e)\), not general overlap of the fundamental cycles. In fact, for any subset with distinct \(g(e)\), remove those edges and insert the candidate edges. The corresponding path-incidence matrix is triangular in the order of the \(g(e)\)-weights, with ones on the diagonal: no edge of a column's path exceeds its own maximum. It is therefore invertible; any cycle of the new graph would yield a kernel relation, since fundamental cycles are a basis of the cycle space after adding the candidates to the MST. The edge count is unchanged, so the new graph is a tree, at increase exactly \(\sum_e\Delta_e\).

Pairs with repeated \(g(e)\) are within bounded distance \(O(R)\). Each of the two candidate attaining paths avoids the other candidate edge, because both proposed edges are heavier than the common bottleneck. Therefore on the collision event the two thresholds equal the corresponding thresholds in the graph with both candidates deleted. Condition on all remaining lengths: the event requires each independent proposed edge weight to be in an interval of length \(x\) above its respective doubly deleted threshold. Its probability is at most \(\|f\|_\infty^2 x^2\), irrespective of whether those two thresholds are equal under the conditioning; infinite threshold values contribute no admissible interval. The number of collision pairs per vertex has limit bounded by \(C_R x^2\), by summing over the finitely many offsets and applying the ergodic theorem. Keeping one candidate per repeated maximum discards at most the number of collision pairs. Consequently their limiting available density is at least \(U_R(x)-C_Rx^2\), with upper cost per vertex bounded by the full-candidate excess \(K_R(x)\).

Fix \(R\) with \(A_R>0\) and \(\eta>0\), and set \(x=(1+\eta)\delta/A_R\). For sufficiently small fixed \(\delta\) the available density exceeds \(\delta\), almost surely eventually, so exchange any \(\lceil\delta n\rceil\) distinct-maximum candidates. A deterministic fallback for exceptional configurations in sufficiently large cubes is obtained by packing vertex-disjoint unit squares in the first two coordinates of every remaining coordinate slice, picking one edge outside the MST from each square, and extending this matching to a tree. The packing has \(\lfloor m/2\rfloor^2 m^{d-2}\) squares and suffices for \(\delta<1/5\). Its normalized cost is bounded by the normalized sum of all lengths, which is uniformly integrable by the iid finite-mean law of large numbers in \(L^1\). The required fallback probability goes to zero; its expected contribution goes to zero for each fixed \(\delta\). Therefore \(\limsup_m\mathbb E E_m(\delta)\le K_R((1+\eta)\delta/A_R)\). Divide by \(\delta^2\), send \(\delta\downarrow0\), then \(\eta\downarrow0\) and \(R\to\infty\). This proves the upper coefficient in (1).

## 4. Existence of the fixed-\(\delta\) expected limit

This also follows by an elementary block comparison, independent of the dilute asymptotics. Fix \(\delta<1/5\); take a sufficiently large block side \(L\) such that both the feasibility fallback above and an absolute positive slack over \(\delta L^d\) hold in the \(L\)-block (the slack can be taken to exceed 1). Partition \(Q_m\) into disjoint full \(L\)-cubes and a residual vertex strip of size \(O_L(m^{d-1})\). On each full block use a local optimizer for (3), except for a deterministically selected small number of reserve blocks that use its local square-packing fallback. The reserve absorbs \(\delta\) times the residual size plus rounding: each such block offers at least \(\lfloor L/2\rfloor^2 L^{d-2}-\lceil\delta L^d\rceil>0\) additional edges, so at most \(O_L(m^{d-1})\) blocks are needed. Any edge outside a block's MST is outside the full MST if it belongs to that block: the strictly shorter local detour is also a global detour. Connect these block trees and residual singletons by edges of a spanning tree of the contracted block quotient. The resulting tree has at least \(\delta n\) edges outside the global MST.

The total length of the added connectors is bounded by the sum of lengths of all edges not interior to a full block. To compare the sum of local MST baselines with the global MST, restrict the latter to each full block. Every resulting component touches the vertex boundary of the block (follow a global tree path to outside the block), and that boundary's induced nearest-neighbor graph is connected for \(d\ge2,L\ge2\). Adding its boundary edges lets one span the block, so the cost to reconnect is at most their total length. The total number of boundary-side reconnection edges and interblock edges is \(O_d(n/L)\), apart from \(O_L(m^{d-1})\) edges near the residual strip. The cost of the reserve changes has expectation \(O_L(m^{d-1})\) as well. Dividing by \(n\), taking expectations, and sending \(m\to\infty\) thus gives
\[
 \limsup_m\mathbb E E_m(\delta)\ \le\ \mathbb E E_L(\delta)
                + C_d\,\mathbb E\xi_e/L.
\]
Choose an increasing sequence \(L\) realizing the liminf. This gives the asserted limit at every fixed \(\delta<1/5\). In particular no assumed limiting existence or exchange of the two limits enters (1).
