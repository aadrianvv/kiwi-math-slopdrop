# Permanental compound radii: a collision-avoidance strengthening of log-concavity

Let \(A\) be an \(n\times n\) nonnegative matrix. Write \(T_j=P_j(A)\) for its \(j\)-th permanental compound, \(T_j[I,J]=\operatorname{per}A[I,J]\), indexed by \(j\)-subsets, and \(T_0=[1]\). Put \(\rho_j=\rho(T_j)\). For \(1\le d\le \min(k,n-k)\), let \(B_{k,d}\) be the principal submatrix of \(T_k\otimes T_k\) on ordered pairs \((I,J)\) of \(k\)-subsets with \(|I\setminus J|\ge d\) (equivalently, \(|I\triangle J|\ge2d\)).

**Theorem.** For every such \(k,d\),
\[
  \rho_{k-d}\rho_{k+d}\ \le\ \rho(B_{k,d})\ \le\ \rho_k^2. \tag{1}
\]
In particular the adjacent log-concavity is strict whenever \(T_k\) has a unique Perron-maximizing strongly connected component and that component is primitive. This includes all entrywise positive \(A\) and all irreducible \(A\) with strictly positive diagonal. For \(d=1\), \(\rho(B_{k,1})<\rho_k^2\) holds **if and only if** this component condition holds, provided \(\rho_k>0\); this last iff concerns the middle bound, not equality in adjacent log-concavity itself. Monomial permutation matrices show that the original log-concavity need not be strict.

This strengthens the known ordinary radius log-concavity. [Lavi's Problem 18 page](https://yair-lavi.com/mincs-list/problem-18/index.html) explicitly credits that ordinary inequality, and [Davis, *Perron root of permanental compounds*, §3](https://itsdavis.com/solved-conjectures/results/perron-root-permanental-compounds/proof/) gives another derivation from real stability, as part of a distinct FPRAS for Minc's algorithmic problem. Neither proves the avoidance-radius bound here. Alternating path recoloring is a classical technique; the point is its exact all-layer intersection restriction and resulting exponential improvement for compounds with a primitive Perron component. Targeted exact-phrase searches and direct comparison to the above primary sources did not find (1). No FPRAS or exact-algorithm claim is made.

## 1. Exact finite-layer inequality

For \(t\ge1\) let \(S_j(t)=\mathbf 1^\top T_j^t\mathbf 1\). This is the total weight of chains of \(j\)-edge matchings across \(t+1\) consecutive copies of \([n]\): each layer has an occupied \(j\)-subset, its match to the next layer is a bijection using directed edges of weight \(A_{ab}\), and weighting multiplies these entries. Let \(m=\min(k,n-k)\). We show
\[
S_{k-d}(t)S_{k+d}(t)\ \le\
 \frac{\binom{2m}{m-d}}{\binom{2m}{m}}\,
 \mathbf 1^\top B_{k,d}^{\,t}\mathbf 1 . \tag{2}
\]
The same proof gives a coefficientwise polynomial statement if each weight in each layer is its own variable, with the right-hand side interpreted as the restricted product of the layer-by-layer transfer matrices.

Take a pair of such chains with \(k-d\) red and \(k+d\) blue particles. Erase colors, retaining edge multiplicities. Each directed edge is used at most twice, and a doubled edge must always be one red and one blue. A vertex is used zero, one or two times, as read from its incident multiplicities, and the incoming and outgoing totals agree at internal layers. Regroup by the resulting uncolored multiset; all its colorings have the same weight. At each singly used internal vertex match the incoming and outgoing edge colors by equality. At a doubly used vertex impose opposition on the two incoming edges if both are single, and likewise separately for the outgoing edges. A doubled incoming or outgoing edge needs no variable. At the first and last layers impose only the corresponding outgoing or incoming opposition conditions. Conversely these are precisely the constraints for a valid coloring by two chains of matchings: at a doubly occupied vertex each color has one incident edge in each available temporal direction, and at a singly occupied internal vertex the color is conserved. No independent choice of a pairing at a double vertex is counted.

The constraint graph on single-edge positions has maximum degree two: a position gets at most one condition at each of its two endpoints. All components are paths, isolated vertices or cycles. In a realized multiset every component has exactly two valid colorings, interchanged by the global color swap on it. Initial singly used vertices correspond to free ends in this constraint graph. A component with two initial ends must color them oppositely. Indeed, traverse it beginning along its first time-directed edge from layer zero: an equality condition continues the temporal direction, an opposition condition reverses it, and the traversal ends travelling backward into layer zero. Hence it has an odd number of opposition conditions. A component with exactly one initial end contributes a free choice of one red or one blue initial vertex. One with no initial ends does not affect initial counts. An isolated variable is included as a path of one edge, with at most one initial end.

If there are \(2v\) components of the one-initial-end kind, the others contribute equal initial counts (one of each from every doubly used initial vertex and from every two-initial-end component). The parity \(2v\) follows because the total initial population is \(2k\), and the balanced red count is obtained by \(v\) free red choices. Therefore the ratio of the number of \((k-d,k+d)\) colorings of this multiset to its number of \((k,k)\) colorings is exactly
\[
  \frac{\binom{2v}{v-d}}{\binom{2v}{v}}
  =\prod_{i=0}^{d-1}\frac{v-i}{v+1+i}\quad(v\ge d).
\]
There are at most \(2\min(k,n-k)\) singly used vertices per layer: if \(s\) are doubly used, \(2k-s\le n\) and \(2k-2s\le2k\). In particular \(v\le m\), giving the coefficient in (2).

Finally, any multiset coming from the unbalanced pair has at most \(k-d\) doubly used vertices at **each** layer. Every balanced recoloring of that same multiset thus has \(|I\setminus J|\ge d\) at every layer, exactly the condition defining the right-hand transfer restriction in (2). Different multisets give disjoint collections of balanced recolorings. This proves (2), with no walk irreducibility assumption or restriction on coinciding edges.

## 2. Exponential limit and strictness

For any nonnegative \(T\), \((\mathbf1^\top T^t\mathbf1)^{1/t}\to\rho(T)\), by norm comparison and the spectral-radius formula (the nilpotent case is eventually zero). Taking roots in (2) proves the first inequality in (1); principal submatrix monotonicity and Kronecker products give the second.

If \(T_k\) has a unique Perron-maximizing strongly connected component \(C\), primitive, then \(C\times C\) gives the only block of \(T_k\otimes T_k\) whose radius is \(\rho_k^2\). In detail, order the strong components of \(T_k\) upper triangularly and use the induced product ordering; the diagonal blocks are products of component matrices. Only \(C\times C\) can attain the maximal radius. Its product matrix is primitive, hence irreducible, and removing any diagonal pair \((I,I)\) in it strictly reduces its radius. All other diagonal blocks remain strictly below \(\rho_k^2\) after any deletion. This proves strictness for all \(d\ge1\).

Conversely for \(d=1\), if two distinct strongly connected components are maximizing, their product block survives untouched since their vertex sets are disjoint. If the unique maximizing component has period \(h>1\), label its cyclic classes by \(0,\dots,h-1\). Pairs in two classes with a prescribed nonzero separation modulo \(h\) form a nonempty invariant set within the square of that component; no pair there is equal. The restricted product on that set has a strictly positive eigenvector at \(\rho_k^2\), by restricting the product of two Perron eigenvectors (the set is closed under the component's allowed transitions). Thus in either situation \(\rho(B_{k,1})=\rho_k^2\). When \(\rho_k=0\), equality of the radii is automatic and is excluded from the iff.

If \(A\) is irreducible with positive diagonal, \(T_k\) has positive diagonal and is irreducible. For any distinct \(k\)-subsets take one excess occupied vertex and a deficit empty vertex, joined by a simple directed path in the support of \(A\). Transfer the last originally occupied vertex of the path to the empty endpoint, then the second last to the space it vacated, and so on, restoring all internal occupancies and vacating only the initial excess. Every one-particle step is available while holding other particles at their positive loops. Repeat to decrease the discrepancy. Thus \(T_k\) is primitive in this sparse class too.

As a quantitative check if \(0<a\le A_{ij}\le b\), the strict factor in (1) for \(d\ge1\) can be bounded above by \(1-(a/b)^{2k}/\binom nk\). In the Perron-Doob normalization of the positive \(T_k\), any state one's transition probability to \(L\) is at least \((a/b)^k v_L/\sum_J v_J\) for its positive right Perron vector \(v\). From any pair, an equality next step has probability at least \((a/b)^{2k}/\binom nk\) by Cauchy–Schwarz. This gives the substochastic row bound for the principal restriction by positive diagonal similarity. No constant optimization is intended.

The argument is exact and does not rely on finite numerical checks.
