# Aldous–Brightwell maximum coincidence is asymptotically a common-antichain problem

Research draft, 18 December 2026. Let \(P_n,Q_n\) be the independent random two-dimensional orders in [Aldous–Brightwell, *A problem concerning 2-dimensional random posets*](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf). Write \(X_n\) for the largest labeled subset on which the orders coincide, and \(Z_n\) for the largest labeled subset which is an antichain in each. Thus \(Z_n\) is precisely [their Subproblem 3, §0.4](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5), originally used only as a lower bound for \(X_n\).

**Theorem.** In the original joint model,
\[
 0\le X_n-Z_n=o_{\mathbb P}(n^{1/3}),\qquad
 \mathbb E X_n-\mathbb E Z_n=o(n^{1/3}).
 \tag{1}
\]
Consequently their main limit conjecture is equivalent, with the same constant, to the existence of the scale-\(n^{1/3}\) limit for their common-antichain subproblem. This proves neither existence nor a numerical value of that limit. It removes all nontrivial poset-structure matching from the optimization, not just a count of realizers. The [companion coincidence-probability theorem](aldous-brightwell-exact-poset-coincidence-probability.md) answers their different Subproblem 4; the precise prefactor \(3e\) is not needed below. Targeted literature searches did not locate the equivalence (1).

## 1. Arity entropy of a large coincident set

Use four independent uniform coordinates per label, in the order \((L_1,L_2,L_3,L_4)\), with \(P_n=L_1\cap L_2\) and \(Q_n=L_3\cap L_4\). Almost surely there are no coordinate ties. A fixed coincident set \(S\) of size \(m\) has a common incomparability graph \(G\). Its plane strong-module tree is ordered by \(L_1\). At a nonleaf node of arity \(k\ge2\), the quotient is empty, complete or prime. Its transitive orientation count is respectively \(1,k!,2\), by [Gallai's orientation decomposition](https://arxiv.org/pdf/1204.6391#page=6). An ordered pair of total orders realizing a given poset is determined by its orientation of the incomparability graph in the first order: the second keeps the comparable order and reverses the incomparable order. Conversely a transitive orientation of the incomparable pairs gives such two orders, because any directed triangle in either union would have two consecutive arrows of the same transitive relation. This is the same relabeling used in the coincidence-probability companion.

Every child at a strong node is an interval in each of the four orders restricted to that node. In each realizer, orient the incomparability graph and its complement by the first order. Gallai's orientation uniformity across strong siblings, and the fact that complementing preserves modules, place every pair of siblings in separate blocks. In the second order their block relation is either unchanged or reversed, according as the quotient pair is comparable or incomparable. Applying this at all levels proves the interval assertion. In particular the ordered child blocks and their relative value order specify the permutation at the node. There are at most one empty skeleton, one complete skeleton and \(k!\) prime skeletons, so the sum of skeleton orientation weights is at most \(4k!\) per node, even if child restrictions are ignored.

For the tree of \(S\) let \(u_i=k_i-1\) at its internal nodes, so \(\sum_i u_i=m-1\). For a fixed \(0<\epsilon<1\) define the small-arity debt
\[
 D_\epsilon(S)=\sum_{u_i\le\epsilon m}u_i.
\]
There is an absolute \(C\) such that the probability that a fixed \(m\)-set is coincident and has \(D_\epsilon\ge\delta m\) is at most
\[
                    \frac{C^m\epsilon^{\delta m}}{(m!)^2}.
 \tag{2}
\]
Indeed after fixing the first total order, the second is uniform among \(m!\) permutations. Given the first two, the number of ordered pairs of later orders realizing the same intersection is the transitive orientation count just described. Thus the sum of the relevant weights is divided by \((m!)^3\). A plane tree with \(m\) leaves and no unary nodes has at most \(2m-1\) vertices; the number of such shapes is at most \(4^{2m}\), by the plane tree Catalan bound summed over its possible number of vertices. For any shape,
\[
 \frac1{m!}\prod_i4k_i!
 \ \le\ (8e)^m\prod_i (u_i/m)^{u_i}.
\]
Here \((u+1)!\le 2^u u^u\), \(m!\ge(m/e)^m\), and the numerator powers of \(m\) total \(m-1\). If \(D_\epsilon\ge\delta m\) the product is at most \(\epsilon^{\delta m}\). This proves (2), and dropping the debt condition also gives \(p_m\le C^m/(m!)^2\) for the unrestricted coincidence probability, sufficient for everything that follows.

In particular, for every fixed \(c,\delta>0\), choose \(\epsilon\) sufficiently small that \(C e^3\epsilon^\delta/c^3<1/2\). A union bound over subsets and all \(m\ge c n^{1/3}\), using \(\binom nm\le n^m/m!\), shows that with probability tending to one **every** coincident \(S\) in that range has \(D_\epsilon(S)<\delta |S|\). The same first-moment estimate without \(\epsilon\) gives \(X_n\le C_0 n^{1/3}\) with an exponentially small failure probability for a fixed sufficiently large \(C_0\), and \(\mathbb E X_n=O(n^{1/3})\).

## 2. Retaining representatives of the large-arity nodes

Fix a coincident \(S\) of size \(m\) satisfying \(D_\epsilon<\delta m\), and call a node large when \(u_i>\epsilon m\). There are at most \(L=\lceil1/\epsilon\rceil\) large nodes. At each large node \(A\), take one representative of every immediate child that contains no proper large descendant of \(A\). A skipped child can be assigned one large descendant with nearest large ancestor \(A\). Distinct skips choose distinct descendants, since a descendant has at most one nearest large ancestor and lies in just one child of that ancestor. If there are \(l\) large nodes, the total number of skips is at most \(l-1\). The chosen pieces are disjoint and the total number of representatives is at least
\[
        \sum_{A\text{ large}}(u_A+1)-(l-1)
          \ \ge\ m-D_\epsilon(S).
 \tag{3}
\]
Here and below the small-arity bound with \(\delta<1/2\) ensures there is a large node for sufficiently large \(m\).

Each piece can be turned into a common antichain by one of three axis assignments with coordinate reflections. In an empty quotient all four orders agree on the representatives. In a complete quotient each original order pair reverses internally, so the piece is already a common antichain. In a prime quotient the orientations supplied by the two realizers are equal or opposite. Thus either \(L_1=L_3,L_2=L_4\) or \(L_1=L_4,L_2=L_3\) on the representatives: pairs comparable in the common poset are agreed in every order, and incomparable pairs are governed by the quotient orientation. Permute axes to put the agreeing pairings into the two coordinate squares, and reflect the second axis of each pair. The same rule for an agreeing pairing works in the empty case.

We also get disjoint geometric budgets, not just disjoint label sets. For each large node \(A\) and each axis \(j\), let \(I_{A,j}\) be the interval from the minimum to the maximum coordinate of its labels on that axis. Intervals of incomparable strong nodes are disjoint along **each** axis, and intervals of nested nodes are nested. Let \(I^*_{A,j}\) be \(I_{A,j}\) with the intervals of its nearest proper large descendants removed. These sets are disjoint over large \(A\) for each fixed \(j\). The representatives from node \(A\) lie in \(\prod_{j=1}^4 I^*_{A,j}\): their immediate children differ from any child containing a large descendant.

## 3. Removing random boundaries and packing into a fresh sample

Use a deterministic grid of \(M\) equal intervals on each axis, with \(M\) fixed for the moment. Let \(J_{A,j}\) be the union of grid cells contained in \(I^*_{A,j}\). The \(J_{A,j}\) are still pairwise disjoint along each axis. Any representative lost by replacing \(I^*_{A,j}\) with \(J_{A,j}\) lies in at least one boundary strip, a grid cell on one axis times all the others. The boundaries come only from the endpoints of the at most \(L\) large-node intervals on each axis; at most \(16L\) strips suffice across the four axes, allowing two grid cells per endpoint.

With probability tending to one, uniformly over the \(4M\) grid strips, no coincident subset inside one strip has more than \(C_1(n/M)^{1/3}+1\) labels, for a fixed sufficiently large \(C_1\). Indeed an \(m'\)-subset belongs to a fixed strip with probability \(M^{-m'}\) and conditional on that event has ordinary independent relative coordinate orders, by affine rescaling in its restricted axis. Thus the first-moment bound is at most \([C e^3 n/(M(m')^3)]^{m'}\); the grid has only finitely many strips. This controls the loss even for the grid boxes selected using the data.

Now fix any deterministic family of at most \(L\) such collections \(J_{A,j}\), disjoint in each axis, and fix one of the three pairing rules for each. These choices range over a finite set depending only on \(L,M\), not on \(n\). Let \(\ell_{A,j}\) be the length of \(J_{A,j}\) and \(s_A=(\prod_j\ell_{A,j})^{1/4}\), ignoring empty pieces. Hölder gives
\[
           \sum_A s_A\ \le\ \prod_{j=1}^4\Big(\sum_A\ell_{A,j}\Big)^{1/4}\le1.
 \tag{4}
\]
Map each \(J_{A,j}\) to a single interval by accumulating lengths monotonically, then rescale to side \(s_A\). The product map preserves volume because \(\prod_j(s_A/\ell_{A,j})=1\); it also preserves the four relative orders on that piece. Apply its chosen axis permutation and reflections. Place the resulting cubes along the reverse diagonal in each square: for any ordering of pieces and cumulative length \(b_A\), take cube factor intervals \([b_A,b_A+s_A)\) in axes 1 and 3, and \([1-b_A-s_A,1-b_A)\) in axes 2 and 4. Thus representatives from different pieces form antichains across both squares as well.

For points outside the chosen product sets, independently resample uniformly in the complement of the image cubes. This procedure is only a coupling device, not an invariance assumption conditional on a random chosen family. For each **fixed** family and pairing choice, the resulting full sample is i.i.d. uniform in the original four-dimensional cube: each volume-preserving piece map produces uniform intensity on its image and the complement supplies the remaining uniform intensity. Use independent auxiliary randomness for these finitely many fixed couplings if needed. Consequently the count of retained representatives for the actually selected configuration is at most the maximum of \(Z_n\) over this finite collection of transformed samples. No direct conditioning on the data-dependent boxes takes place.

## 4. Concentration and conclusion

Both \(X_n\) and \(Z_n\) are maxima over a hereditary subset condition. Deleting one label lowers either by at most one, and for any fixed maximizing set deletion outside it leaves the value unchanged. The sum of squared deletion differences is therefore at most the optimum itself. By variance tensorization (compare each coordinate with the optimum after deleting its label),
\[
 \operatorname{Var}(X_n)\le\mathbb E X_n,\qquad
 \operatorname{Var}(Z_n)\le\mathbb E Z_n\le\mathbb E X_n=O(n^{1/3}).
\]
In particular every fixed transformed copy of \(Z_n\) differs from \(\mathbb E Z_n\) by \(o_{\mathbb P}(n^{1/3})\); the maximum over the finite collection in §3 does so as well.

Given a target error \(\eta>0\), set \(c<\eta/4\), choose \(\delta>0\) with \(\delta C_0<\eta/4\), then fix \(\epsilon\) by §1 and \(M\) large enough that \(16L C_1 M^{-1/3}<\eta/4\). If \(X_n<c n^{1/3}\), the desired error bound is automatic by \(Z_n\ge0\). Otherwise use (3) on a maximizing coincident set, then the uniform strip bound and the simultaneous coupling estimate. With probability tending to one, \(X_n\le \mathbb E Z_n+3\eta n^{1/3}/4+o(n^{1/3})\), and \(Z_n=\mathbb E Z_n+o_{\mathbb P}(n^{1/3})\) in the original sample. Since \(\eta\) is arbitrary and \(Z_n\le X_n\), this proves the probability statement in (1). The same variance estimates show that the deterministic mean difference is \(o(n^{1/3})\).

The remaining limit concerns only a largest common antichain (equivalently, a largest subset agreeing in two specified pairings of total coordinate orders). Unlike the usual single-order-pair Hammersley problem, concatenating deterministic product boxes across both simultaneous comparisons costs four coordinate budgets: (4) permits \(k\) equal disjoint compatible cubes of side at most \(1/k\), thus point volume at most \(k^{-4}\) each. This basic concatenation alone provides exponent \(1/4\), not the required \(1/3\), and does not prove existence of the remaining limit.
