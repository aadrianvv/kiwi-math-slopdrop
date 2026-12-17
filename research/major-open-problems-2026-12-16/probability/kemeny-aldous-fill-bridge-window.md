# The two remaining odd-degree bridge windows for Aldous–Fill \(\tau_0\)

This note supplies the missing stochastic correction to a nested fundamental-cut bound in degrees \(d=5,7\), and gives the exact passage from local bounds to the weighted Kirchhoff sum. The complementary local bound for all other fixed degrees is separate. This does not concern the \(\tau_2\) problem.

Fix a simple connected \(d\)-regular graph \(G\) of order \(n\), a uniform spanning tree \(T\), and one specified original root vertex. For each tree edge \(e\), \(A_e\) is the shore containing the root, \(x_e=|A_e|\), \(c_e=|\partial_G A_e|\), and \(f(x)=x(n-x)\). Along a tree path oriented away from the root, the shores \(A_e\) are nested, and any two of their sizes separated by \(t\le d+1\) satisfy
\[
 c_e+c_{e'}\ge t(d+1-t).
 \tag{1}
\]
Indeed the difference of the shores has \(t\) vertices, graph boundary at most the sum, and boundary at least \(dt-t(t-1)\) by simplicity. Also \(c_e\equiv d x_e\pmod2\). The weighted forest identity is \(K(G)=(d/n)\mathbb E_T\sum_e f(x_e)/c_e\), as in the other Kemeny manuscripts.

## 1. Windows and the deterministic seam

Let \(\eta=3/(2d)\) and \(B=\lceil 2d/3\rceil-1\). On any oriented nonbranching segment call a cut low if \(c\le B\). For \(d\ge4\), distinct low positions cannot be separated by any gap in \([2,d-1]\) by (1), so lie in singletons or adjacent pairs. Assign a singleton starting at \(a\) the \(d\) integer slots \(a,\ldots,a+d-1\), or an adjacent pair starting there the \(d+1\) slots \(a,\ldots,a+d\). For a singleton **bridge** when \(d=5,7\), instead assign \(d+1\) slots. There are no other low cuts through its last slot: (1) would require at least \(d\) across the two cuts, but \(1+B<d\). Hence these windows are pairwise disjoint, including the bridge modification. Any high cut outside windows has \(1/c\le\eta\).

For a nonbridge window in \(d=5,7\), there is a direct finite bound on the reciprocal sum (missing positions have no contribution). If the anchor conductance is \(a_0\) (and \(a_1\) at offset 1 for a pair), the conductance at any nonanchor offset \(t\) is bounded below by
\[
\max\{B+1,\ t(d+1-t)-a_0,\ \mathbf1_{\rm pair}[(t-1)(d+2-t)-a_1]\},
\]
rounded up to the parity of \(a_0+d t\). For singletons the values \(a_0\) are \(2,3\) in \(d=5\), and \(2,3,4\) in \(d=7\). The maximal reciprocal sums of their \(d\) slots are respectively \(247/210<3/2\) and \(<1.126<3/2\) (the extremal profile for \(d=7\) is \(2,5,10,13,14,13,10\)). For adjacent pairs, \(a_0+a_1\ge d\) and their parities are opposite. The only possible pairs are the two orders of \(2,3\) for \(d=5\) and \(3,4\) for \(d=7\). The two orders have the same multiset of envelope entries, with one displayed orientation for each degree: \(2,3,6,7,6,5\) and \(3,4,9,12,13,12,11,8\), respectively. These give \(<1.510<9/5\) and \(<1.154<12/7\) (the respective \(\eta(d+1)\)). Thus every nonbridge window satisfies its required capacity deterministically.

For a bridge window the raw profiles from (1) are
\[
 (1,4,7,8,7,4)\quad(d=5),\qquad
 (1,6,11,14,15,14,11,6)\quad(d=7).
\]
Their reciprocal sums \(U_5=107/56\) and \(U_7=1+1/3+2/11+1/7+1/15\) exceed the allowed \(9/5\) and \(12/7\), respectively. If any slot is missing, their upper sums drop by at least \(1/8\) or \(1/15\), which is already enough. If all slots appear on this path then between the first cut at \(x\) and last cut at \(x+d\) there are exactly \(d\) successive vertices \(S\) of the tree path, with no side tree attachments, because all \(d\) unit increments in shore size are present. Let \(e\) be the original bridge, with forward component \(D\) and its endpoint \(u\in D\); then \(u\in S\) and there is exactly one further tree edge leaving \(S\) into \(D\setminus S\). There is no \(G\)-edge from \(S\) to \(A_e\) other than \(e\). If \(H=G[S]\) has \(j\) missing edges relative to \(K_d\), its raw last cut is \(d-1+2j\), using the degree sum on \(S\) and subtracting the original bridge. For \(d=5\), \(j\ge2\) gives the needed improvement \(1/4-1/8=1/8\). For \(d=7\), \(j\ge1\) gives \(1/6-1/8=1/24\), also enough. Consequently only \(K_5\), \(K_5-e\), and \(K_7\) can be bad, in their indicated dimensions.

## 2. Conditional UST repair (uniform in the bridge and outside tree)

For a fixed oriented graph bridge \(e\), suppose its forward component has \(|D|>2d\). Consider **all** USTs for which some \(d\)-vertex set \(S\subset D\) contains \(u\), induces a connected tree in \(T\), and has exactly one tree edge exiting to \(D\setminus S\). This includes all full bridge windows. For any one \(T\) there is at most one such \(S\): \(D\setminus S\) is a rooted subtree at a particular edge in \(T[D]\) rooted at \(u\), of size \(|D|-d>|D|/2\). Rooted subtrees of that same size must be disjoint or identical, and two disjoint ones of this size cannot exist.

Partition these trees by \(S\) and their exact edge set outside \(E(H)\), where \(H=G[S]\). Conditional on this data, the induced \(T[S]\) is a uniform spanning tree of \(H\): every choice of its edges gives one global completion, with no external alternative, and it remains in the same class. The fixed entry and exit portals are independent of this internal resampling. A full window forces a Hamilton path of \(H\) between its two specified portals. The conditional probability is at most \((d-2)!/\tau(H)\) (zero if the portals coincide). For \(H=K_5\) or \(K_5-e\), \(\tau(H)\ge75\) by Cayley and symmetry: 125 trees altogether, 50 using a fixed edge. For \(K_7\) there are \(7^5\) trees. Thus, for the exceptional shapes, the conditional expected sum of reciprocals in the bridge window is at most
\[
U_5-(1-.08)/8<9/5,\qquad
U_7-(1-120/7^5)/15<12/7. \tag{2}
\]
This gain includes all the typical non-Hamiltonian completions of the *same* external configuration. Outside the exceptional classes the upper bound is deterministic by §1.

## 3. Sharp global weighted lift, including the conditional windows

Fix \(0<\epsilon<1/2\) and keep the edges of \(T\) whose two shores have order at least \(\epsilon n\). The discarded contribution to \(\sum f(x_e)/c_e\) is at most \(\epsilon n^3\). The kept edges, if any, form a connected tree: a path between two kept edges separates a large shore of one from a large shore of the other. Any leaf edge points to a separate original shore of order at least \(\epsilon n\), so there are at most \(1/\epsilon\) leaves. Divide this core into \(O(1/\epsilon)\) maximal paths between branch/leaf vertices, also splitting at its entry vertex nearest to the original root if needed. Each chain is oriented away from the root.

On one chain let \(a_{\min},a_{\max}\) be the first and last cut sizes. Use all the low windows that fit, meaning their last integer slot is at most \(a_{\max}\). The bounded number of cut positions in any truncated terminal window can be discarded into an \(O_d(n^2)\) *upper error per chain*. At the start we need no backward window; a low cut at the first position is treated by its observed neighboring cut, with at most a bounded endpoint error if the chain is too short. The interval model uses unit intervals \([x,x+1)\) for integer slots, so the possible extra final unit beyond \(a_{\max}\) also gives just \(O(n^2)\) per chain.

A full bridge window involves a forward shore of order at least \(\epsilon n\), hence \(>2d\) for large \(n\). In each exceptional class of §2 containing a full, fitting bridge window, both the entry bridge and the exit cut of size \(x+d\) are kept. Their two shore sizes are fixed by the conditioning data. Under every internal completion, the unique tree path between those cuts has no core side branch, because off-path parts inside \(S\) contain at most \(d\) original vertices, fewer than \(\epsilon n\). The root is outside \(D\). Therefore the two cuts still lie on the same core chain and the window still fits; the existence of completions with missing slots cannot cause those completions to lose the window. Its conditional expected load is bounded by (2). The classes for each bridge are disjoint by §2, and the factor \(f(x)\) at the anchor is fixed across all completions (indeed the rooted shore of a graph bridge is independent of \(T\)). Thus for each fixed oriented graph bridge, the expectation of the excess of a fitting window over its allowed density is nonpositive: exceptional conditional classes containing a positive-excess tree satisfy (2), and elsewhere excess is nonpositive pointwise. Overlap between classes of different bridges is irrelevant to linearity of expectation and would not create additional load because windows on each chain are disjoint.

Within any assigned window starting at \(a\), replace \(f(x)\) by \(f(a)\). The error in the original weighted load, and also the error in using \(f(a)\) as the window-average mass in the comparison integral, is \(O_d(n)\) by the \(n\)-Lipschitz bound and bounded window length. There are at most \(n-1\) assigned windows. For nonwindow high cuts, the same comparison on their unit interval uses \(1/c\le\eta\). This proves, in expectation, that the kept-edge contribution is at most
\[
\eta\,\mathbb E_T\sum_{\rm core\,chains}\int_{a_{\min}}^{a_{\max}} f(x)\,dx
   +O_d(n^2/\epsilon).
\tag{3}
\]
The following argument bounds the integral for **each** tree. Give each core vertex its own mass and that of all the discarded branches attached to it. Replace each interior degree-two chain vertex by an interval of that mass, uniformly filled with unit density; junction masses remain atoms. Adjacent modeled pieces can be glued at shared endpoints, equivalently contracting the zero-length connections. This gives a finite real tree with total mass \(n\), and length measure on the open intervals is dominated by the mass measure. The total length on a chain is precisely \(a_{\max}-a_{\min}\); at a point of cumulative coordinate \(x\), the two separated masses are \(x,n-x\). Therefore the integral on all chains is the mass sum of pairs separated by a length point, integrated over that point. Among any three distinct points of the mass space, at most one can be strictly between the other two. Formally, integrate the strict-between indicator for an ordered triple against mass cubed, divide by two for the two orders of the other pair, and use that its three cyclic versions sum to at most one. Equal-point triples do not contribute. The chain integral is consequently at most \(n^3/6\).

Combining (3), the discarded-edge bound, and the forest identity gives for \(d=5,7\)
\[
K(G)\le \frac{n^2}{4}+ d\epsilon n^2+O_d(n/\epsilon).
\]
First \(n\) goes to infinity with fixed \(\epsilon\), then \(\epsilon\) goes to zero; alternatively \(\epsilon=n^{-1/2}\) gives error \(O_d(n^{3/2})\) for the fixed degrees. The same §3 applies to any fixed degree in which all windows satisfy their capacity deterministically, without using the conditional bridge classes. No other fixed-degree numerical assertion is needed for the two exceptional cases proved here.
