# Any fixed number of peaks on a regular tree

Keep the \(d+1\)-regular truncation \(\mathcal T_k\), \(d\ge2\), and the notation in [the two-peak theorem](burdzy-pal-regular-tree-twin-peaks-joint-limit.md). This companion handles every fixed number of peaks. It uses the same local valley constants but requires an additional bound for nearby cuts and thin components.

Put \(p_k=P_1(\mathcal T_k,o)\) for the probability of a sole peak at \(o\), \(Q=\sum_{x\in\mathcal T}q_{|x|}\), and \(W=\sum_{r\ge0}d^{-r}w_r\), with \(q_a,w_r\) as in the companion. For each fixed \(q\ge1\),
\[
 \Pr(\mathcal T_k\text{ has exactly }q+1\text{ peaks})
 \ \sim\ p_k d^{qk}\,\frac{Q}{q!}\left(\frac{d+1}{d}W\right)^q .
 \tag{1}
\]
Conditioned on this event, the highest peak converges to the vertex law \(q_{|x|}/Q\). Independently, the remaining \(q\) peaks, taken in independent uniformly random order, converge in their leaf deficits and ancestral ray prefixes to \(q\) independent copies of the two-peak defect law \((R,\xi)\). The same limit holds with the normalized ranks retained, using the mark law below, and the lower peaks in decreasing label order are obtained by sorting the limiting marks. Neither statement concerns the square-grid problem.

The starting primary source is [Burdzy–Pal, *Twin peaks*, Random Structures & Algorithms 56 (2020), §6–7](https://doi.org/10.1002/rsa.20883), which gives the single-peak hook product and analyzes two peaks on regular trees, not this many-peak joint law. Targeted searches for fixed-count joint asymptotics on regular trees found their two-peak concentration and line-permutation enumeration, not (1) or the multiple-defect limit.

To specify the mark, write \(D_{r,i},C_{r,i},U_{r,i},V_{r,i}\) for the quantities in §2 of the companion, with \(V_{r,i}\) using the rate-one exponential \(E'_0\) for the root of the leaf-side component. Define the finite measure on \(\mathbb N_0\times(0,1)\)
\[
 \nu(\{r\}\times J)
   =d^{-r}\sum_{i\ge1}D_{r,i}C_{r,i}
        \Pr\big(V_{r,i}>U_{r,i},\ \exp[-E'_0/M_{r+i}]\in J\big).
 \tag{2}
\]
Its total mass is \(W\), and the limiting defect has \((R,Z)\) with law \(\nu/W\) and an independent uniform ray \(\xi\). Here \(Z\) is its normalized label, and it has no atoms, since each term restricts a continuously distributed random variable.

## 1. The uniform many-cut estimate

Any labeling with \(q+1\) peaks admits a cut set of \(q\) edges leaving one original peak in each component: choose one higher neighbor for each nonpeak and keep just those edges. The chosen forest has \(N_k-q-1\) edges and each vertex follows its arrows to the unique peak of its component. For an upper bound, sum over all \(q\)-edge cuts \(S\) and over a chosen sole peak \(u_C\) in each component \(C\), dropping across-edge inequalities. Let \(b_C\) be the vertex of \(C\) closest to \(o\), \(n_v\) the original descendant size in \(\mathcal T_k\) rooted at \(o\), and \(s_v\) the descendant size in its component rooted at \(u_C\). The relative hook weight is exactly
\[
 \frac{\prod_C P_1(C,u_C)}{p_k}=\prod_{v\in\mathcal T_k}\frac{n_v}{s_v}.    \tag{3}
\]

Call a vertex bad if its descendant set in \(C\) rooted at \(u_C\) contains no original leaf of \(\mathcal T_k\). For every other vertex \(s_v\ge c_{d,q}n_v\). In fact choose an original leaf in that descendant set, let \(z\) be its last common ancestor with \(v\) in the original rooting, and consider the downward path from \(z\) to the leaf. The entire path is in the descendant set. If it has length at most \(q+2\), \(n_v\) is bounded by a constant. Otherwise there are \(q+2\) disjoint downward side branches within its first \(q+2\) steps. At most \(q+1\) edges were used to cut out the descendant set (the original \(q\) cuts and possibly the single component edge toward \(u_C\)), so one side branch is intact. Its root is at depth at most \(|v|+q+2\), giving the stated lower bound, also at \(v=o\).

The product over **good** vertices in (3) is summably bounded as a function of component peak depths from their \(b_C\). To see this off the paths \([b_C,u_C]\), rerooting does not change the orientation. The size deficit is bounded by the sum of sizes of the deleted original subtrees below \(v\). A subtree at distance \(j\) below \(v\) has original size at most \(C_d d^{-j}n_v\). Choose a fixed cutoff \(J_0\) with \(qC_dd^{-J_0}\le1/2\). Good vertices within distance \(J_0\) above some cut number at most \(qJ_0\) and each ratio is bounded by \(1/c_{d,q}\). Farther above their descendant cuts, \(\log(n_v/s_v)\) is at most twice the sum of these relative deficits. This is summable uniformly over all such vertices, since each cut has one ancestor at each distance.

On \([b_C,u_C]\), only the first \(O_q(1)\) good vertices need this constant bound: if the path length is at least \(q+1\), among the first \(q+1\) disjoint downward side branches at its successive vertices, one contains no cut and is intact within \(C\). Beyond its attachment, every vertex on the path has that branch in its descendant set when rooted at \(u_C\), so its \(s_v\ge c_{d,q}n_{b_C}\). As \(n_v\le C_d d^{-j}n_{b_C}\) at distance \(j\) from \(b_C\), these ratios decrease geometrically along the path. Consequently the product of all good factors is at most
\[
 C_{d,q}\prod_C F_{d,q}(\operatorname{dist}(b_C,u_C)),
 \tag{4}
\]
where \(F_{d,q}(a)\) can be chosen constant at small \(a\) and bounded by \(C_{d,q}^{\,a+1}d^{-a(a+1)/2}\) at large \(a\). In particular \(\sum_a d^aF_{d,q}(a)<\infty\), and summing over all peak sites in all components costs a constant depending only on \(d,q\), provided the bad factors have been bounded independently of the peak sites.

We charge the bad factors to clusters of cuts. Connect two cut edges when their endpoint distance (minimum of the four distances) is at most \(q+2\); take the connected components of this finite graph. Each has bounded diameter in the original tree, depending only on \(q\). The maximal leafless descendant sets in the component rootings are disjoint, and they partition the bad vertices. Each such twig of size \(u\) has all vertices of original degree \(d+1\). Its original boundary has size \((d-1)u+2\), of which at most one edge is not a cut. Thus \(u\le q\), and all its incident cut edges coincide in their cluster.

For a cluster with \(r_0\) cuts, let the assigned twigs have \(v_0\) bad vertices, in \(b_0\) twigs and \(c_0\) connected components of their original induced union. All edges between twigs are cut (maximal distinct leafless descendant sets in a component cannot be adjacent). There are \(b_0-c_0\) such internal cuts, and the union has \((d-1)v_0+2c_0\) boundary edges, at most \(b_0\) of which are noncuts. Thus if the union is nonempty,
\[
 r_0\ge (d-1)v_0+c_0\ge v_0+1.
\]
In particular a singleton cut cluster has no bad factor. Anchor any cluster at the child of one of its cut edges, of height \(h=k-\operatorname{depth}(\mathrm{anchor})\). Its bad vertices are within a fixed distance of this anchor. Their entire factor in (3) is at most \(C_{d,q}\,d^{(r_0-1)h}\), since each \(s_v\ge1\), each \(n_v\le C_{d,q}d^h\), and \(v_0\le r_0-1\). This is the bound independent of peak sites needed in (4).

There are \(O_d(d^{k-h})\) anchors at height \(h\) and only \(O_{d,q}(1)\) possibilities for the other edges of that cluster once the anchor is chosen. A singleton therefore contributes \(O_{d,q}(d^k)\) to the sum of cut weights, and a cluster with \(r_0\ge2\) contributes
\[
 O_{d,q}\!\left(\sum_{h=0}^{k-1}d^{k-h+(r_0-1)h}\right)
      =O_{d,q}(k d^{(r_0-1)k}).
\]
Multiply these upper bounds over clusters, dropping disjointness for an upper bound. It follows that cuts with any nonsingleton cluster carry \(o(d^{qk}p_k)\) total mass. Among all-singleton cuts, the mass with some cut height \(>H\), divided by \(d^{qk}p_k\), is \(O_{d,q}(d^{-H})\); the mass with root-component peak depth \(>J\) goes uniformly to zero as \(J\to\infty\) by (4). For bounded cut heights, all non-root components have size at most \(M_H\) and the root component has size at least \(N_k-qM_H\). Independently conditioned one-peak component maxima show that a non-root component beats the root component with probability \(O_{d,q,H}(N_k^{-1})\), which remains a valid upper bound on this mass ratio when the across-edge restrictions are dropped.

## 2. Exact asymptotics from separated deep peaks

Fix the root-component peak \(x\) at bounded depth. Label the other \(q\) peak sites temporarily \(y_1,\ldots,y_q\), with \(|y_j|=k-r_j\). Restrict first to cut heights at most \(H\), singleton clusters, and distinct prefixes of the \(y_j\) at a fixed depth \(J_1\). The collision restriction costs a mass tending to zero on the scale \(d^{qk}p_k\) as \(J_1\to\infty\), for fixed \(H\) and bounded \(x\) depth. Indeed the component top of any non-root peak is one of its ancestors within \(H\), so a given ordered site tuple has at most \((H+1)^q\) cut choices. By (3)–(4) with no bad factors each costs at most \(C_{d,q}p_k\). The number of deep tuples with some shared depth-\(J_1\) prefix is \(O_{d,q}(d^{qk-J_1})\), by counting descendants of each prefix separately. This estimate also covers nested cut subtrees: two peaks in such subtrees would share that prefix for all large \(k\).

When these prefixes are distinct and the cut heights are bounded, each non-root component is a full descendant subtree \(B_j\), disjoint from the others, and \(x\) is the sole peak in the common complement \(A\). On the path from \(x\) to \(y_j\) there is a unique valley near that cut, since the two portions lying in \(A\) and \(B_j\) are monotone. Its **canonical** cut is the edge immediately toward \(x\) from the valley. This cut can differ from the original one by one edge only, remains of bounded height, and the canonical cuts are still separated. Conversely, specifying the canonical valley at the \(i_j\)-th vertex from \(y_j\) (\(i_j\ge1\)), imposing one peak in each cut component, and imposing the \(q\) local across-edge inequalities gives exactly these peaks and these valley positions. The latter configurations for distinct vectors \((i_1,\ldots,i_q)\) are disjoint. Omitting a canonical cut of height \(>H\) costs a high-cut bound from §1, since the canonical edges themselves form a valid cut set.

For fixed \(r_j,i_j\) the local calculation in the companion now multiplies. To spell out the two possible dependencies, the hook correction in \(A\) extends along the paths from \(x\) to the \(q\) cut parents. The parts below the fixed common-prefix depth and below \(x\)'s depth are disjoint, each with the same ratios as before and only its own removed subtree. The remaining finitely many hook sizes are of order \(d^k\), and each loses only a bounded number of vertices. They contribute \(1+o(1)\) to that product. Under the independent Beta factor construction within \(A\), the shared shallow path factors have negative-log means \(O(d^{-k})\) per vertex, while the disjoint deep paths use independent exponentials. Thus the limiting across-edge inequalities and the marks from the independent \(B_j\)'s factor exactly into \(q\) copies of (2)'s summands. These statements are uniform over the \(y_j\) with distinct depth-\(J_1\) prefixes (all shared or exceptional paths are within a uniformly bounded depth). Also \(x\) dominates all the \(B_j\) maxima with probability \(1-o(1)\). We obtain the local weight \(p_k q_{|x|}\prod_j D_{r_j,i_j}C_{r_j,i_j}\) times the limiting product measures of the \(q\) boundary tests and marks.

There are asymptotically \(((d+1)/d)^q d^{qk-\sum_j r_j}\) ordered site tuples at prescribed deficits. Uniform prefixes give product uniform ray measures on cylinders in this count. First sum the fixed finite set of valley indices allowed by the height cutoff. Then let the depth, height and prefix cutoffs tend to infinity, using the preceding negligible-mass estimates (choose the prefix cutoff large after the other two); this recovers the full finite measures in (2), also for the label marks. Every labeling with \(x\) highest and the other sites unordered contributes \(q!\) ordered tuples, proving (1) and the stated joint convergence in uniformly randomized order. The normalized ranks may replace the underlying uniform labels: the empirical distribution of the sorted labels converges uniformly to that of \([0,1]\), also conditional on this event since the sorted values are independent of the rank permutation. Finally the limiting marks have no ties, so sorting the lower peaks by their labels gives the claimed ordered version.
