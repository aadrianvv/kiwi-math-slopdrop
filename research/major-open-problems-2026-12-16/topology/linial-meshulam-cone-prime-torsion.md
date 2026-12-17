# Cone amplification of private-edge torsion motifs in Linial–Meshulam complexes

**Theorem.** Let \(\ell\) be any fixed prime, \(d\) a fixed dimension, and \(c>c_d\), where \(c_d\) is the Linial–Peled real top-homology threshold. For \(Y=Y_d(n,c/n)\),
\[
 \liminf_n\Pr\big(H_{d-1}(Y;\mathbb Z)\text{ has nonzero }\ell\text{-primary torsion}\big)>0
 \quad\text{if }d\ge 2\ell-2.
\]
If \(d\ge2\ell-1\), this probability tends to one. In particular at every fixed supercritical density, nonzero 2-primary torsion holds **with high probability for every \(d\ge3\)**, upgrading the earlier all-dimensional positive-liminf result there, and every odd prime occurs with high probability in sufficiently high fixed dimension. This gives no claim for odd primes in dimension two, no moving-density or process-maximum claim, and no assertion about the exact cyclic orders or a full group law.

## 1. A three-colored disk with an integral \(\ell\)-seam

Take \(M=12\ell+10\) vertices \(v_0,\ldots,v_{M-1}\), color \(v_i\) by \(i\bmod3\), and use triangles \(F_i=[v_i,v_{i+1},v_{i+2}]\) for \(0\le i\le M-3\). Before any identification these form a triangulated disk: add each next triangle along its last existing edge and one new vertex. The boundary consists of the two parity chains along length-two edges, together with the end edges \(\{v_0,v_1\}\) and \(\{v_{M-2},v_{M-1}\}\). Orient the disk so the even chain runs in increasing index order. For each \(j=0,\ldots,\ell-1\), select the directed boundary edge \([v_{12j+6},v_{12j+8}]\). Its first endpoint has color \(0\) and its second has color \(2\). Identify all of their first endpoints to \(a\), all of their second endpoints to \(b\), leaving all other labels distinct.

Every raw edge has index difference at most two, and the index intervals within distance two of the different selected pairs are disjoint. Thus only the \(\ell\) selected boundary edges become duplicate edges, all with the same orientation \([a,b]\). Indeed an ordinary vertex can neighbor only one selected pair and hence at most one copy of each merged endpoint. There are no duplicate triangles: a triangle has at least one ordinary vertex, and its incident neighbors uniquely specify any occurrence of \(a\) or \(b\). The resulting pure triangular complex is properly colored. Declare \(ab\) and the raw disk's interior edges private and all other edges public. Every triangle has a private edge because every triangle of the raw disk meets another along an interior edge.

On the oriented raw boundary prescribe a potential modulo \(\ell\) by increment \(1\) along the selected directed edges and increment \(0\) on every other boundary edge. The total increment is \(\ell=0\) modulo \(\ell\), so this defines a potential (every raw vertex lies on the boundary). Its gradient is a cocycle on the raw disk and descends as an edge cochain \(q_0\) after identifications: all edge copies of \(ab\) have increment \(1\) and no other edge copies were identified. Each triangle retains its raw cocycle equation. Thus \(q_0\) vanishes on the public edges and \(q_0([a,b])=1\). The coherently oriented sum \(C_0\) of the raw triangles also descends and satisfies
\[
                    \partial C_0=\ell[a,b]+B_0,
\]
with \(B_0\) supported on the public edges.

There are \(f=M-2\) triangles and \(v_0=M-2(\ell-1)\) vertices. Every nonempty raw subfamily has at least its triangle count plus two vertices: assign triangle \(i\) its separate starting label \(v_i\), and use the two additional labels after the largest starting index. At most \(2(\ell-1)\) vertices disappear in the quotient, so every nonempty subfamily \(F'\) of the quotient triangles has
\[
                 |F'|-|V_0(F')|\le 2\ell-4=f-v_0.          \tag{1}
\]

## 2. Simplicial coning and a mod-\(\ell\) detector

Add one distinct new vertex of each of the \(d-2\) colors \(3,\ldots,d\), forming an oriented simplex \(\tau\); join every original triangle with the **same** \(\tau\). When \(d=2\), use the empty simplex with the usual augmented join convention. The required \(d\)-simplices are distinct and properly colored. A private \((d-1)\)-face is \(e*\tau\) for any private base edge \(e\); every required \(d\)-simplex contains at least one. All other facets are public. Put
\[
 C=C_0*\tau,\qquad G=[a,b]*\tau,\qquad
 B=B_0*\tau-C_0*\partial\tau .
\]
The join boundary identity gives \(\partial C=\ell G+B\); every face of \(B\) is public (it either comes from a public edge of the base disk or omits a cone vertex). The old vertices number \(v=v_0+d-2\) and the number of required \(d\)-simplices is still \(f\); (1) now says
\[
           |V(F')|-|F'|\ \ge\ d-2\ell+2=v-f
           \qquad(0\ne F'\subseteq\mathcal F).              \tag{2}
\]
In particular the motif is balanced for \(d=2\ell-2\) and strictly sparse for \(d>2\ell-2\).

Take one fresh anchor of every color, and let \(u\) be the anchor of the one color missing from \(G\). For the integral oriented cone operator \(u*\) put
\[
                  z=G-u*\partial G,\qquad
                  w=B+\ell u*\partial G .
\]
Both are \((d-1)\)-cycles and \(\ell z=\partial C-w\). The cochain \(q\) on the full codimension-one skeleton is \(q_0(e)\) on oriented private facets \(e*\tau\), and zero elsewhere. On any required \(d\)-simplex its coboundary equals the old \(q_0\) triangle coboundary, with compatible join signs. If all required simplices are present and no other \(d\)-simplex touches a private facet, \(q\) is consequently an \(\mathbb F_\ell\) cocycle of the entire final complex. It pairs to \(1\) with \(z\), since the correction to \(G\) always uses \(u\), never an old private facet.

For each public or cone facet in \(w\), require in the blue rational shadow every properly colored \(d\)-simplex on that facet's old vertices and the full anchor set. The largest old support in such a carrier is the \(d\)-vertex public facet itself, or at most \(d-1\) old vertices for a cone facet. Thus no requirement includes a private old \(d\)-set. These requirements rationally fill \(w\): the color-anchor map is chain-homotopic to the inclusion on its support, using on each face the complete multipartite complex on its old vertices and the anchors. This carrier is nested under subfaces and a cone, since one color has only its anchor. It gives the homotopy by coning the already corrected cycle at each step (augmentation in degree zero); the anchor image of \(w\) bounds in the anchor simplex. Only prescribed blue-shadow \(d\)-simplices are used. Hence in the successful event \(z\) vanishes rationally, giving a torsion class with finite order divisible by \(\ell\) since \(q(z)=1\).

## 3. Random counting and the high-probability gain

Use the two-stage random construction from the [all-dimensional 2-primary theorem](linial-meshulam-supercritical-all-d.md), §§1 and 4 (virgin reserve). Mark every potential \(d\)-vertex facet independently red with a sufficiently small fixed probability \(\epsilon>0\). Expose first only \(d\)-simplices with all facets blue. At any fixed \(c_0\in(c_d,c)\), Linial–Peled Theorem 1.3 and the small-\(\epsilon\) red deletion bound leave \(\Omega(n^d)\) rational top Betti dimension. In uniform blue birth order this forces a blue rational shadow of density bounded below at \(c/n\), by stopped binomial domination of dependent additions as in the companion §1.

Conditional on a good first stage, there are \(\Omega(n^v)\) embeddings of the old cone motif with the correct red private marks and some blue-shadow anchor witnesses. For completeness, the blue template is a subhypergraph of a fixed complete \((d+1)\)-partite \((d+1)\)-uniform template, so the dense shadow gives \(\Omega(n^{v+d+1})\) homomorphisms by iterated Jensen. The iid red indicator has normalized strong \(d\)-cut error \(o(1)\) whp uniformly over products of \(d\) bounded functions each omitting one coordinate. Hoeffding at excess \(n^{d-1/3}\), union over the at most \(2^{d n^{d-1}}\) binary test tuples, proves the assertion (layer cake gives bounded tests; repeats cost \(O(n^{d-1})\)). Replace each private red factor successively by its density \(\epsilon\), fixing the labels outside that private \(d\)-set and assigning each other factor to a missing coordinate. This is possible because no blue carrier contains an entire private set and the private sets are distinct. It keeps a positive limiting lower bound, even though the shadow depends on the reserve. Remove noninjective collisions and project out the anchors. Deduplicate identical required face sets (at most \(v!\) labellings per set, since all old vertices occur); choose one corresponding private pattern and anchor witness per set.

Now expose the independent remaining red-touching top faces with probability \(c/n\). A site succeeds if its \(f\) required faces are present and all other faces touching any private facet absent. Its conditional probability is \(\Theta(n^{-f})\): the number prohibited is at most \(|P|(n-d)\), with \(|P|\) fixed. Thus the conditional mean of successes \(\mu_n\) satisfies \(C_1 n^{v-f}\le\mu_n\le C_2 n^{v-f}\). Distinct sites on disjoint old vertex sets have independent success events: a top face cannot touch two disjoint private \(d\)-sets for \(d\ge2\). The blue first stage and fixed choices of witnesses do not enter these independent red events.

For two old sets sharing \(k\ge1\) vertices and \(t\) required faces, there are \(O(n^{2v-k})\) pairs for each pattern and their joint conditional success probability is at most \((c/n)^{2f-t}\). If \(t>0\) the shared vertices contain all vertices of the common-face subfamily; (2) gives \(k-t\ge v-f\). If \(t=0\) then \(k-t\ge1\). At balance \(v=f\) the resulting second-moment bound is uniform \(O(1)\) and Paley–Zygmund gives a positive conditional lower bound, uniform on good first stages. For \(v>f\), every overlapping pattern has \(k-t\ge1\), so all overlap terms are at most \(O(n^{-1}\mu_n^2)\); the diagonal contributes \(O(\mu_n)\) and disjoint terms factor exactly. Thus \(\operatorname{Var}X=O(\mu_n+n^{-1}\mu_n^2)=o(\mu_n^2)\) conditional on a good stage, and success follows whp. This proves the claimed upgrade.

## Prior and boundaries

[Linial–Peled, arXiv:1410.1281, Theorem 1.3](https://arxiv.org/abs/1410.1281), is the input only for the rational shadow, not a prime-rank result. The previous all-dimensional necklace above threshold gives positive liminf **2**-torsion. [Xu v2](https://zenodo.org/records/23644679) advertises integral **2**-torsion in dimension two for fixed \(c\ge58/5\); it is not used. [KLNP, arXiv:1710.05683](https://arxiv.org/abs/1710.05683) concern the independent LM process; results for determinantal hypertrees are a different distribution. This construction does not conflict with the separate two-dimensional obstruction to balanced odd-prime relative motifs: before coning its face excess is exactly \(2\ell-4>0\) for odd \(\ell\). Searches have not located the precise amplified result; priority remains provisional.

## Polynomial torsion rank

In the strict case let \(s=d-2\ell+2=v-f\ge1\). With high probability the \(\ell\)-rank of the integral torsion subgroup is \(\Omega(n^s)\). For this, join two successful sites by a conflict edge when they share at least \(d-1\) old vertices. If they share \(t>0\) required faces, their exponent loss is \(k-t\ge s\) by (2). If \(t=0\), a conflict still has \(k\ge d-1\ge s\). Thus the conditional expected number of conflicts is \(O(n^s)\), while the success count is \(\Omega(n^s)\) with high probability.

The conflict count has conditional variance \(O(n^{2s-1})\). Two ordered conflicting pairs with disjoint old vertex unions give independent indicators. For overlapping pairs, expose the first two sites in their order, then choose a site of the second pair that intersects the first union, then its partner. Given any bounded union of earlier old sets and required faces, a new site's enumerated contribution to the joint probability is \(O(n^{s-k+t})\) for \(k\) shared old vertices and \(t\) already required faces. If \(t>0\), (2) again gives \(k-t\ge s\). Otherwise it costs at least one exponent to intersect that union, and at least \(s\) to conflict. The four costs are respectively \(O(n^s),O(1),O(n^{s-1}),O(1)\). This includes repeated sites. Ignoring negative covariance terms establishes the bound. Chebyshev and the elementary independent-set bound \(X^2/(X+2E_{\rm conflict})\) give \(\Omega(n^s)\) pairwise compatible sites with high probability.

A private \(d\)-facet of one of these sites cannot be the old seam of another (which uses \(d\) of the other's old vertices) or one of its anchor cone corrections (which uses \(d-1\) of the other's old vertices), even if anchor labels coincide with old vertices of another site. Therefore the respective \(\mathbb F_\ell\) cocycles evaluate on the integral torsion classes by the identity matrix and give the claimed independent classes modulo \(\ell\) times the torsion subgroup.
