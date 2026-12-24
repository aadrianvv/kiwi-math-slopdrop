# Sharp finite greedy matching factors for power costs

In any metric space, match \(n\) red labels to \(n\) blue labels by successively taking a shortest residual cross edge, with arbitrary ties. Let \(\mathrm{GREEDY}_p\) denote the sum of the \(p\)-th powers of the chosen lengths, and \(\mathrm{OPT}_p\) the minimum of the *same* sum over perfect bipartite matchings. Put \(q=\log 2/\log 3\), \(\gamma=p/q\), and \(k=\lfloor\log_2 n\rfloor\). For all \(p>0\),
\[
 \mathrm{GREEDY}_p\le \mathrm{OPT}_p
 \begin{cases}
  n^{\gamma-1}+\dfrac{n^{\gamma-1}-1}{2^\gamma-2},&\gamma\ne1,\\[6pt]
  1+\dfrac12\left(k+\dfrac{n-2^k}{2^k}\right),&\gamma=1 .
 \end{cases}                                                       \tag{1}
\]
The displayed factor is sharp as a supremum already on the real line for **every** \(n\) when \(p=q\), and for \(n=2^k\) at every \(p>0\). For other \(n,p\), the displayed nonendpoint formula is an upper bound, not an asserted exact ratio. It determines the optimal uniform constant \(1/(2-3^p)\) for \(p<q\), and the sharp growth order \(n^{p/q-1}\) for \(p>q\) across all \(n\). The same results hold for uncolored perfect matching on \(2n\) labels.

At \(p=1\) this specializes to the classic [Reingold–Tarjan bound and recursive line obstruction](https://web.eecs.umich.edu/~pettie/matching/Reingold-Tarjan-greedy-metric-perfect-matching-approximation.pdf), with \(n\) counting pairs rather than labels. The companion stochastic tail theorem used just the clipped swap at \(q\). [Ottolini–Steinerberger 2025, Theorem 1](https://arxiv.org/pdf/2307.03140#page=4) compares the greedy \(p\)-cost to a power of an ordinary or snowflaked Wasserstein-1 cost, not the sharp factor against the same \(p\)-cost here. [Buklei 2026](https://arxiv.org/abs/2611.37875) studies how the optimal matching changes with \(p\), not this ratio.

## 1. An alternating path has an additive budget at the critical power

Fix any comparator matching, and superpose it with the greedy edges already chosen, keeping the two types of edges distinct even when equal. Components with unmatched greedy endpoints are alternating paths, initially individual comparator edges. Their two exposed endpoints have opposite colors, so they are always an admissible candidate greedy edge. A greedy step either merges two residual paths through exposed endpoints or closes one alternating cycle. Finished cycles are ignored thereafter.

Assign each initial edge of length \(a_i\) weight \(w_i=a_i^q\), and a path the sum \(w\) of its initial weights. Inductively its terminal distance is at most \(w^{1/q}\). In a two-path merge with terminal distances \(A,B\), greediness gives merge length \(r\le\min(A,B)\); the new terminal distance is at most \(A+B+r\). For any \(a,b\ge r\), \((a+b+r)^q\le a^q+b^q\): for fixed \(r>0\) the difference \(a^q+b^q-(a+b+r)^q\) is nondecreasing in \(a,b\) and vanishes at \(a=b=r\), since \(3^q=2\). For \(r=0\) use concavity subadditivity. This proves the claimed budget. In particular a merge of weights \(x,y\) costs at most \(\min(x,y)^\gamma\) in the \(p\)-power objective, and closing a path of weight \(w\) costs at most \(w^\gamma\). The same proof applies to uncolored labels, where admissibility of exposed endpoints is immediate.

## 2. Telescoping the merge forest

For \(\gamma\ne1\),
\[
 \big|(x+y)^\gamma-x^\gamma-y^\gamma\big|
           \ \ge\ |2^\gamma-2|\min(x,y)^\gamma .
\]
Indeed for fixed \(y>0\) and \(x\ge y\) the left side is nondecreasing in \(x\) (differentiate with the sign appropriate to \(\gamma>1\) or \(\gamma<1\)), and evaluate at \(x=y\). The same formula holds when a weight is zero. Let \(D=\sum_i w_i^\gamma=\sum_i a_i^p\), and \(Z=\sum_j W_j^\gamma\), where \(W_j\) are the weights of the paths that end by cycle closure. If \(\gamma>1\), telescoping bounds merge cost by \((Z-D)/(2^\gamma-2)\), and \(Z\le(\sum_iw_i)^\gamma\le n^{\gamma-1}D\). If \(\gamma<1\), the corresponding bound is \((D-Z)/(2-2^\gamma)\), and \(Z\ge(\sum_iw_i)^\gamma\ge n^{\gamma-1}D\); the coefficient of \(Z\) after adding closure costs is negative. In either case the resulting factor is (1), and one may take the comparator minimizing \(D\). The zero-optimum case satisfies the same inequalities.

When \(\gamma=1\), normalize each merge tree to root weight one. For a fixed binary tree whose child subtrees have optimal normalized merge charges \(v_1,v_2\), the largest possible cumulative merge charge is
\[
  \max_{0\le x\le1}\{\min(x,1-x)+xv_1+(1-x)v_2\}
       =\max\{v_1,v_2,(1+v_1+v_2)/2\}.
\]
It is enough to split either wholly into one child (contract this node, discard the other subtree), or equally into both. Thus the maximum is no greater than the largest cumulative charge of a tree with at most \(n\) leaves and equal branching at every retained internal node. Each retained internal node at depth \(j\) contributes \(2^{-j}/2\). There are at most \(2^j\) such nodes at depth \(j\), and at most \(n-1\) in total. Putting them at the shallowest levels gives the upper bound \(\tfrac12(k+(n-2^k)/2^k)\), attained by filling all depths below \(k\) and any \(n-2^k\) additional nodes at depth \(k\). Apply this bound separately to all merge trees in the forest and sum their root weights; closure costs add at most \(D\). This proves the endpoint factor in (1).

## 3. Sharp real-line configurations

Take a full rooted binary tree with \(n\) leaves. Realize a node of designated span \(S\) by two consecutive copies of its child configurations, each scaled to span \(S/(3-\epsilon)\), with a central gap \((1-\epsilon) S/(3-\epsilon)\). A leaf is a single red–blue pair. Take \(0<\epsilon<1\), with colors alternating throughout each configuration, red first and blue last. By induction the shortest cross-distance between the two child intervals is their central gap. Every within-child greedy edge except its final outer-endpoint edge is shorter than that gap (indeed every descendant gap is reduced by a factor at least \(3-\epsilon\) per depth); the final child edge is longer. Thus greedy takes all nonfinal child edges, then matches the two inner endpoints of the children across the gap, and finally the two outer endpoints of this node at distance \(S\). The comparator just matches the red–blue pair at each leaf. Ties between two independent child operations do not change this conclusion.

As \(\epsilon\downarrow0\) with root span one, a leaf at depth \(j\) has length tending to \(3^{-j}\), and an internal node at depth \(j\) emits a greedy edge of length tending to \(3^{-j-1}\), besides the final root closure of length one. At \(p=q\) the comparator cost tends to one by the binary leaf identity \(\sum_{\rm leaves}2^{-j}=1\). The greedy cost tends to one plus the internal-node sum used in §2. Choose the tree with the shallowest internal nodes to realize the endpoint factor for every \(n\). When \(n=2^k\) choose a complete depth-\(k\) tree. Its limiting cost ratio against the displayed comparator is
\[
 \frac{1+\sum_{j=0}^{k-1}2^j3^{-(j+1)p}}{2^k3^{-kp}}
    = n^{\gamma-1}+\frac{n^{\gamma-1}-1}{2^\gamma-2}\qquad(\gamma\ne1),
\]
with the endpoint by continuity. Since the optimal comparator costs no more than this specified one, these limiting ratios attain the universal upper bounds as suprema. For arbitrary \(n\) in the nonendpoint regimes, take the largest power of two at most \(n\) and pad by distant red–blue pairs of arbitrarily small internal length, which greedy removes before interpair edges and which contribute negligible cost; this gives the stated sharp growth order and limiting uniform bound without an exact nonpower-of-two claim.
