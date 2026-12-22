# Regular-graph Kemeny asymptotics: the cubic constant is sharp at even orders, with a strict odd-order gap

Research draft, 17 December 2026, combined nested-cut and bridge-repair approach. Let \(K_n^{\rm reg}\) be the maximum Kemeny constant over simple connected regular graphs on \(n\) vertices, allowing the common degree \(d\) to vary. Then
\[
 K_{2m}^{\rm reg}=(1/4+o(1))(2m)^2,\qquad
 \limsup_{m\to\infty}\frac{K_{2m+1}^{\rm reg}}{(2m+1)^2}\le\frac7{30}<\frac14.
 \tag{1}
\]
Thus the \(\tau_0\) asymptotic in [Aldous–Fill Open Problem 6.14, p.217](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=217) holds as an all-order leading upper bound and attains its conjectured constant on even orders; if the displayed \(\sim\) is read literally on *all* orders, it is false by a parity gap. The sharp odd-order constant is not claimed. Neither relaxation time \(\tau_2\) nor the other parameters in 6.14 are asserted here. The cubic companion gives its case with error \(O(n)\).

## 1. Weighted tree formula and nested cut density

Write \(S(G)=\sum_{\{u,v\}}R_{uv}\) over distinct unordered pairs. For uniform spanning trees \(T\),
\[
 K(G)=\frac{d}{n}S(G),\qquad S(G)=\mathbb E_T\sum_{e\in T}\frac{a_e(n-a_e)}{c_e},
 \tag{2}
\]
where \(a_e\) is the size of one shore of the cut formed by deleting \(e\) from \(T\) and \(c_e\) its edge count in \(G\). For the resistance identity, the number of spanning two-forests separating two given vertices divided by the spanning tree count is their resistance (add a variable edge and apply the matrix-tree and determinant lemmas). Each two-forest of cutsize \(c\) can be extended in exactly \(c\) ways to a \((T,e)\), giving (2). The same proof gives \(R_H(s,t)=\mathbb E_{T_H}\sum_{e\in P_{T_H}(s,t)}1/c^H_e\) for any connected graph \(H\).

If \(A\subset B\) are shores of sizes \(a,a+t\), then the sum of their cut sizes is at least the boundary of \(B\setminus A\), hence at least \(t(d+1-t)\) for \(1\le t\le d\), by simplicity. Also a shore of size \(a\) has cut parity \(da\bmod 2\). Along any oriented tree path its corresponding cuts have strictly increasing cardinalities in that orientation, so these conditions hold between all records along the path. Deleting any records preserves them.

The following **interval density** bound holds for every sequence of such records, with weights \(1/c_a\):
\[
 \sum_{a\in[x,y]}\frac1{c_a}\ \le\ \frac{D}{d}(y-x)+O(1).
 \tag{3}
\]
The following choices suffice:
- \(D=7/5\) for every even \(d\ge4\);
- \(D=3/2\) for every odd \(d\ge9\);
- \(D=3/2\) for \(d=5,7\) after deleting records with \(c_a=1\). (For \(d=3\) and all \(c_a\ge2\) the bound is immediate.)

To see (3), a record is low when \(c_a<d/D\). No two low records can have gap \(t\in\{2,\ldots,d-1\}\): their cut sum is less than \(2d/D\) whereas the lower bound is at least \(2(d-1)\) (including for \(d=4\)). Thus consecutive low clusters are singletons or adjacent pairs. Take an integer window of length \(d\) from a singleton or length \(d+1\) from the start of a pair; windows are disjoint by the same gap restriction. Outside the initial low records, each actual cost is at most \(D/d\); better in a window, since at offset \(t\) the cut is at least
\[
 \max(\lceil d/D\rceil,\ t(d+1-t)-q_0,\ (t-1)(d+2-t)-q_1)
\]
where \(q_0\) is the initial cut and the last bound only applies if the second low record \(q_1\) is present. Round up to parity \(q_0+dt\bmod 2\). Use zero for holes in actual cut cardinalities, so the complete integer upper envelope is still valid. Each window's reciprocal sum is at most \(D/d\) times its length, as verified below. Each interval can cut through at most two such windows; dropping their tests costs a uniform \(O(1)\). The unit slots outside windows also cost at most \(D/d\).

**Finite exact check and infinite tail.** The following Python code checks the stated windows for \(4\le d<40\) with exact rational arithmetic; for \(d=5,7\) it checks only records of cut size at least 2, as intended.
\[
\]
~~~python
from fractions import Fraction as F

def check(d, D, mincut):
    cutoff = (d*D.denominator + D.numerator - 1)//D.numerator
    lo = max(cutoff,mincut)
    parity = lambda z,p: z+((p-z)%2)
    for q0 in range(mincut,cutoff):
        if d%2==0 and q0%2: continue
        def slot(t,q1=None):
            lb=max(lo,t*(d+1-t)-q0)
            if q1 is not None:
                lb=max(lb,(t-1)*(d+2-t)-q1)
            return F(1,parity(lb,q0+d*t))
        assert F(1,q0)+sum(slot(t) for t in range(1,d)) <= D
        for q1 in range(mincut,cutoff):
            if (q1-q0-d)%2 or q0+q1<d: continue
            assert F(1,q0)+F(1,q1)+sum(slot(t,q1) for t in range(2,d+1)) <= D*F(d+1,d)

for d in range(4,40):
    check(d,F(7,5) if d%2==0 else F(3,2),
             2 if d%2==0 or d in (5,7) else 1)
~~~
For \(d\ge40\) ignore parity and use the weaker common cutoff \(q<5d/7\) (valid for both \(D\)). Write \(A_d=H_{d-1}+H_d-1\) for harmonic numbers. The reciprocal sum of \(t(d+1-t)\) for \(1\le t\le d-1\) is \(A_d/(d+1)\) by partial fractions. For a singleton the bound \(1/q+\sum_{t=1}^{d-1}1/(t(d+1-t)-q)\) is convex in \(q\) on \([1,5d/7]\); at the endpoints it is at most \(1+[d/(d-1)]A_d/(d+1)\), respectively \(7/(5d)+(7/2)A_d/(d+1)\). For a pair its initial two cut sizes sum to at least \(d\) and each is below \(5d/7\), so the first two reciprocals cost at most \(7/d\). Use the second record for all remaining positions to bound their sum by \((7/2)A_d/(d+1)\). The ratio \(A_d/(d+1)\) decreases for \(d\ge4\), since \(A_{d+1}-A_d=1/d+1/(d+1)\). At \(d=40\), \(A_{40}/41<1/5\) (exact harmonic sum, or elementary integral bound \(H_{40}\le1+\log40\) refined by summing the first ten terms and integrating the rest). This gives all three bounds strictly below \(7/5\) at \(d=40\) and thereafter. For example the ratio bound follows directly with \(H_{40}\le H_{10}+\log4 < 3+7/5=22/5\) and \(H_{39}<H_{40}\), so \(A_{40}<39/5<41/5\).

## 2. Turning interval density into a sharp tree sum

This first argument applies when the raw bound (3) holds on all relevant cuts. Take a small \(\epsilon>0\). Delete the contributions of edges whose smaller shore has fewer than \(\epsilon n\) vertices, costing at most \(\epsilon n^3\) in (2), even at cutsize 1. The remaining balanced edges form a subtree: along the path between any two balanced edges, cuts have on each side one of the corresponding outward shores. Unless empty, this subtree has \(O(1/\epsilon)\) leaves and branch vertices: the leafward shores of its end edges are disjoint and each of size at least \(\epsilon n\) (a one-edge subtree has just two shores). Contract the hanging outside components to vertices of this core, giving each core vertex its number of original vertices as mass. On each maximal degree-two chain the increasing cut cardinalities \(a_i\) differ by the weights of its internal vertices.

For the chain from first cut \(a_1\) to last cut \(a_l\), layer cake of \(f(t)=t(n-t)\) over the interval \([a_1,a_l]\) gives
\[
 \sum_i \frac{f(a_i)}{c_i}\le (D/d)\!\int_{a_1}^{a_l}\! f(t)\,dt+O(n^2).
 \tag{4}
\]
Indeed each superlevel set intersects this interval in an interval, apply (3), and integrate discrepancy up to \(n^2/4\); this also covers \(l=1\). Replace each internal mass of the chain by a real segment of that length, with uniform density one; keep junction masses as atoms. Contract the old combinatorial edges to zero length. Cut shore masses on that segment then increase across precisely \([a_1,a_l]\). All these interpolations can be made on one tree, since the internal nodes of such chains are disjoint.

For any resulting metric tree with mass measure \(\mu\) of total mass \(n\) and \(d\,\mathrm{length}\le d\mu\) on the interiors of its positive length arcs, the shared budget is
\[
 \int A(z)B(z)\,d\mathrm{length}(z)\le n^3/6. \tag{5}
\]
Here \(A(z),B(z)\) are masses on the two sides at an interior point. For a fixed \(z\) the ordered pair mass with \(z\) strictly between is \(2A(z)B(z)\). In a triple of vertices with product measure \(\mu^{\otimes3}\), at most one designated vertex is strictly between the other two. Thus the designated probability is at most \(1/3\), valid with atoms and ties. This proves (5). Summing (4) over \(O(1/\epsilon)\) chains, then setting \(\epsilon=n^{-1/2}\), gives \(S(G)\le (D/d)n^3/6+O(n^{5/2})\) whenever the full raw density applies. In particular for each fixed even degree \(d\ge4\), \(K(G)\le(7/30)n^2+O_d(n^{3/2})\). The \(d=2\) graph is a cycle of Kemeny constant \((n^2-1)/6\), from its elementary series-parallel resistance formula.

## 3. Repair the odd degrees 5 and 7 by real resistance at bridges

The following argues \(D=3/2\) for the two exceptional fixed odd degrees, using the \(c_a\ge2\) part of §1. It also works for \(d=3\) but the cubic companion has better error. Use the actual bridge tree of \(G\) (remove bridges, contract components). Keep as core bridges those with both shores of size at least \(\epsilon n\). They form a subtree with \(O(1/\epsilon)\) leaves and branching nodes, by the same disjoint-shore argument. Contract all other bridge-tree edges to define enlarged gaps at core vertices; each includes all the original vertices in its absorbed wings. A gap at a degree-two core vertex is a connected \(H\) of size \(m\), with exactly two boundary edges to the rest of the graph, both bridges. Its vertices have their regular degree \(d\) inside \(H\), except at those two ports. Choose all such gaps of size \(m\le\delta n\) and call them selected. The nonselected vertices number \(O(1/\epsilon+1/\delta)\) in the core tree (all large gaps are disjoint). Consequently selected nodes form \(O(1/\epsilon+1/\delta)\) strings: rooted at an end, degree-two selected nodes form paths, and the total degrees of all nonselected branching, end and large degree-two nodes are \(O(1/\epsilon+1/\delta)\). Assign one parent bridge to each selected node. The same bridge is never assigned twice; unassigned core bridges number \(O(1/\epsilon+1/\delta)\). If the core is empty select nothing.

For a selected \(H\), write \(L,R\) for the two exterior shore masses. For any spanning tree \(T\), its restrictions to the three connected regions \(L,H,R\) are spanning trees and both boundary bridges occur. Under UST the restriction to \(H\) is uniform by this product. For an edge of \(T_H\), its full-graph cutsize equals its cutsize in \(H\): each outside component stays with its portal across that tree cut and no other edge leaves \(H\). Thus the contribution of *pairs in opposite exterior shores* to the expected weights of edges inside \(H\) is exactly \(LR\,R_H(s,t)\), by the rooted pair version of (2) for the two ports. Every other pair contributing to edges inside \(H\) has at least one endpoint in \(H\); there are at most \(nm\) such pairs and the number of traversed edges in \(H\) is less than \(m\), so their total is \(O(nm^2)\). The assigned parent bridge has contribution \(LR+O(nm)\). The sums of these two error terms over selected gaps are \(O(\delta n^3+n^2)\). All other noncore bridges have small shores and together cost \(O(\epsilon n^3)\); the unassigned core bridges cost \(O((1/\epsilon+1/\delta)n^2)\).

For different ports \(s,t\), [Abdi–Ghorbani, arXiv:2609.26699v1, Theorem 5.3](https://arxiv.org/html/2609.26699v1#S5.SS2) proves exactly \(1+R_H(s,t)\le m/(d-1)\) under these two degree deficits of one and all other degrees at least \(d\). If the ports coincide, \(R_H(s,s)=0\), \(m\ge d+1\) (the single-vertex case would force \(d=2\); all other vertices have internal degree \(d\)), and the same bound holds. In either case
\[
 LR(1+R_H(s,t))\le \frac{3}{2d}\int_L^{L+m}t(n-t)\,dt,
 \tag{6}
\]
since \(1/(d-1)\le3/(2d)\) and both side masses inside the interval dominate \(L,R\).

Here is why (6) and the raw integrals of (4) share **one** budget (5), not two. In the original spanning tree \(T\), replace each selected subtree \(T_H\) by a real segment of length \(m\) and density one, between the same two exterior attachments. Keep every other graph vertex as a unit atom. All cuts of retained edges outside replacements have the same shore masses as before, and the special segments have cut shore masses parametrized by \([L,L+m]\). Each special segment has both shores at least \(\epsilon n\) throughout since its portals were on core bridges. Consecutive selected gaps form one string of special segments, connected by zero-length exterior bridge edges with no mass between them. The number of string ends is \(O(1/\epsilon+1/\delta)\).

In this new topological tree, keep the full balanced core (both shores at least \(\epsilon n\)), which contains all special segments. All raw ordinary edges in unbalanced portions cost another \(O(\epsilon n^3)\); contract their hanging masses to the core. Branch and end counts are \(O(1/\epsilon)\) by disjoint leafward masses even with intervals and atoms. The nonraw old bridge edges can be contracted to zero; along strings this merges adjacent special segments and introduces no junctions. At other bridges contraction preserves all remaining cuts. Split the raw degree-two chains at any string endpoint. There are \(O(1/\epsilon+1/\delta)\) such chains. Their increasing cut sizes are nested *in the original \(T\)* because tree contractions and replacements preserve betweenness of the retained edges. Adjacent cardinal differences equal intervening vertex masses. There are no \(c=1\) records left, so apply (4) from the bridgeless raw version of §1, even if some integer records are missing. Interpolate each raw chain just as in §2. It neither changes the measure on the special segments, nor their side masses, nor the masses at untouched raw cuts. Both types of interpolations are now disjoint segments of one tree with common total \(\mu\) mass \(n\). Thus (5) bounds their aggregate integral, for each fixed \(T\). The special integral was a bound on the expected selected contribution and its values are independent of \(T\); the raw integral is a bound pointwise, so one may take expectations of the sum.

The errors are \(O((\epsilon+\delta)n^3+n^2(1/\epsilon+1/\delta))\); there is no separate charge per selected gap in the layer-cake error because consecutive special gaps made one string. Set \(\epsilon=\delta=n^{-1/2}\). This proves \(S(G)\le n^3/(4d)+O(n^{5/2})\) in degrees 5 and 7, and hence the asserted fixed-degree upper bound. This uses the cited two-terminal resistance theorem, not its relaxation-time consequence.

## 4. Uniform growing degrees, via the low-cut quotient

This part is the independently developed mechanism of the Boundary scout, restated for synthesis. For \(d\to\infty\), put \(q=\lfloor\sqrt d\rfloor\), \(C=d^{1/4}\). In any spanning tree retain only edges with original cutsize \(\le q\), contract all others, and give vertices of the contracted tree their original vertex counts \(m_i\). All original cuts of retained edges have both shores at least \(d+1\): a shore \(a\le d\) has cut size \(a(d+1-a)\) or larger, at least \(d\). A degree-two quotient vertex also has mass at least \(d+1\): its two adjacent nested cuts bound the internal size by the same inequality and \(2q<d\). If any quotient vertex of mass \(m_i<d+1\) has \(b_i\) branches, summing their cuts bounds the cut of its block above by \(q b_i\), whereas its block boundary is at least \(m_i(d+1-m_i)\ge d\). Thus \(b_i\ge5\) for large \(d\).

The retained reciprocal weights are at most 1; the sum of their cuts' size products is the weighted Wiener sum of the quotient tree. As in the cubic bridge-tree argument it equals the endpoint term \(\sum_{j<k}m_jm_k\) plus the collinear triple term \(\sum_{i\text{ median of }j,k}m_jm_k\). Budget \(m_im_jm_k/(d+1)\) per distinct mass triple. At large median nodes this pays the collinear term. At each small median, each of its \(b_i\ge5\) branches has mass at least \(d+1\), and the sum of products of three distinct branch masses is at least \((d+1)(b_i-2)/3\) times the sum of products of two, by counting third branches. Its noncollinear triple reservoir therefore pays the whole collinear term there (and none is charged twice, by uniqueness of the median). The endpoint term is paid by \(\sum_i m_i^2(n-m_i)/(2(d+1))\), except for the deficit at small nodes, at most
\[
 \frac{n}{2(d+1)}\sum_{i:\,m_i<d+1}m_i(d+1-m_i)
 \le\frac{n q}{2(d+1)}\sum_i b_i = O(q n^2/d^2).
\]
Here the quotient has \(O(n/d)\) nodes: leaf and degree-two nodes each have weight at least \(d+1\), and the number of branch nodes is bounded by the leaf count. A single-node quotient has no retained edges and is harmless. Expanding \(n^3/(6(d+1))\) comprises the two positive budgets just described plus nonnegative single-mass cubes. Hence the low-cut contribution is at most \(n^3/(6(d+1))+O(qn^2/d^2)\).

For an original pair \(u,v\), along its tree path record the nested cardinalities of cuts with cutsize at most \(Cd\). Two such positions cannot differ by an integer \(t\in[\lceil4C\rceil,\lfloor d/2\rfloor]\) for large \(d\): \(t(d+1-t)>2Cd\). Partition the cardinality interval into bins of length at most \(d/2\) and with at most \(O(n/d)\) bins. Each bin contains \(O(C)\) positions, since its largest and smallest such positions must differ by less than \(\lceil4C\rceil\). Thus on this path the weighted contribution of cuts \(q<c_e\le Cd\) is \(O(Cn/(dq))\), and of cuts \(c_e>Cd\) at most \(n/(Cd)\). Sum over at most \(n^2/2\) pairs. Together with the low-cut estimate and (2) this gives
\[
 K(G)\le (1/6+O(d^{-1/4}))n^2
\]
uniformly as \(d\to\infty\).

## 5. Conclusions and priority

For any sequence of degrees, either it has a fixed-degree subsequence or the degree tends to infinity along a subsequence. Sections 2–4 give the required uniform leading bounds by this dichotomy. On odd orders every regular degree is even, giving the \(7/30\) bound in (1). On even orders the classical cubic necklace with the two vertex-subdivided caps attains \(n^2/4-O(n)\), as in the cubic companion; no other degree gives a larger leading value. This proves both asserted statements. The argument does not infer a sharp odd-order constant or eventual exact regular maximizers.

The primary Aldous–Fill book p.217 writes the \(\tau_0\) asymptotic without an even-order qualifier. The recently proved regular *relaxation-time* statements [Zhu, arXiv:2609.06818v1](https://arxiv.org/html/2609.06818v1) and [Abdi–Ghorbani, arXiv:2609.26699v1](https://arxiv.org/html/2609.26699v1) concern \(d/\lambda_2\), not the mean target time trace. Zhu explicitly gives distinct relaxation constants for even and odd orders. Our proof reuses the standard nested cut-size inequality (as also used by Zhu) and uses the exact Abdi–Ghorbani endpoint resistance theorem in §3. The global weighted spanning-tree/path integration and growing-degree trace estimates are the additional steps. Targeted searches by exact problem number, Kemeny, necklace and regular Kirchhoff index found no prior all-regular trace resolution; an independent primary-source check did not locate an earlier solution to this trace question. The [bridge-window companion](kemeny-aldous-fill-bridge-window.md) gives an independent proof for degrees five and seven without invoking the two-terminal resistance theorem.
