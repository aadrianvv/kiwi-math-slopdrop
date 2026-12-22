# Bounded-degree planar local limits with critical site percolation

**Theorem.** For every \(q\in(1/2,1)\) there is a distributional limit of uniformly vertex-rooted finite connected simple planar graphs of maximum degree six, whose underlying random graph almost surely has Bernoulli **site** threshold \(p_c=q\) and an infinite open cluster at \(q\).

This disproves the no-percolation-at-criticality clause of [Benjamini, *Random Planar Metrics*, ICM 2010 §3 introductory question (4), printed p. 2179](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=15) ([author PDF p. 3](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/benjamini_rpm.pdf#page=3)) already for the locally finite **planar limit** class in the question. The separate lower-bound clause was already proved by [Glazman–Harel–Zelesko, arXiv:2508.20917v3, Corollary 1.1 and the paragraph following it](https://arxiv.org/pdf/2508.20917v3#page=4): there is no infinite component at any \(p\le1/2\) on this class, and there is at most one at any \(p>1/2\). Accordingly the range \(q\in(1/2,1)\) of genuinely interior critical parameters with survival above is optimal, and our infinite critical cluster is unique by their result. No statement for transitive graphs is claimed. [Angel–Hutchcroft, Proposition 3.2 and Theorem 1.3](https://arxiv.org/pdf/1710.03003#page=7) already establish the corresponding general unimodular obstruction for **bond** percolation: the canopy parallel-edge example has unbounded degrees, and the bounded-degree construction uses nonplanar tori as reservoirs. We use their canopy/critical-series idea, but the planar port placement and supercritical site connections below give bounded-degree simple planar approximants and the site threshold. Targeted searches did not locate this planar site scope in prior results.

## 1. A planar reservoir with many independent port tests

Use the triangular lattice in square coordinates with edges of displacements \((1,0),(0,1),(1,-1)\) and their negatives. For site probability \(q>1/2\), the nonexistence of an open side-to-side crossing in a lattice rectangle implies a closed crossing between the other two sides, by triangular self-matching. Closed-site radius probabilities decay exponentially at \(1-q<1/2\), the classical [Kesten threshold and subcritical estimates; see Zhang, Corollaries 2 and 3](https://arxiv.org/pdf/0812.1384#page=4). In particular a horizontal crossing of a width-\(N\), height-\(w\) strip fails with probability at most \(C(N+1)e^{-c w}\), and either crossing in rectangles of fixed aspect ratios and side lengths of order \(h\) fails with probability at most \(Ch e^{-ch}\). These bounds follow by bounding over the starts of a complementary closed crossing. Crossings here include open endpoints.

Consider \(Q=[0,N]^2\) in these lattice coordinates, a dyadic width \(w\) with \(2w<N\), and a horizontal open crossing (the backbone) of \([0,N]\times[w,2w]\). Place ports \((x,0)\), with window
\[
  W_x=[x-w,x+w]\times[0,2w].
\]
The ports are at least \(2w+1\) lattice units apart, with the windows contained in \(Q\); thus the windows use disjoint sites. The port test is an open path within \(W_x\) from \((x,0)\) to height \(2w\). Every passed port test connects the port to the backbone whenever the latter exists: its path crosses the strip vertically, and a vertical and horizontal crossing in the planar lattice have a common vertex.

The port test has probability at least \(\kappa(q)>0\) uniformly over all sufficiently large dyadic \(w\). Here is an explicit gluing proof, with \(x\) translated to zero. Choose a fixed, sufficiently large dyadic \(h_0\), and assume \(w\ge2h_0\). For dyadic \(h_0\le h<w\), require vertical crossings of \([-h,h]\times[h,3h]\); for \(h=w\) use the vertical crossing of \([-w,w]\times[w,2w]\) instead. Between the rectangles for \(h\) and \(2h\), require a horizontal crossing of \([-2h,2h]\times[2h,3h]\), a strip in their common range of heights, wide enough to cross both vertical paths. The crossings glue by intersection and all lie in \(W_0\). The unconditional probability that any such crossing fails is at most \(\sum_{h=h_0,2h_0,\ldots} C h e^{-c h}\le1/2\) by choosing \(h_0\) large. Also force every site of the fixed seed \([-h_0,h_0]\times[0,3h_0]\) open, joining the initial port to the first crossing. Both the seed and the crossing intersection are increasing, so Harris's inequality gives probability at least \(\tfrac12 q^{(2h_0+1)(3h_0+1)}\). This proves the claimed \(\kappa\) without conditioning elsewhere in \(Q\).

## 2. Finite planar decorations and the uniformly rooted limit

Fix \(d=8\). Start with a complete ordered \(d\)-ary tree of height \(H\), numbering a vertex by its height \(n\) above the leaves. Replace each height-\(n\) vertex by the triangular box \(Q_n=[0,N_n]^2\) with \(N_n=N_0 2^n\). Let \(w_n\) be the least dyadic integer at least \(A(n+1)+2h_0\), with \(A\) large enough for
\[
     \sum_{n\ge0} (N_n+1)e^{-c w_n}<\infty .
\]
Choose \(N_0\) large enough that \(2w_n<N_n\) and the quantities
\[
 m_n=\left\lfloor \frac{N_n}{20d\,w_{n+1}}\right\rfloor
\]
are positive for all \(n\). Thus \(m_n\asymp 2^n/(n+1)\). In each box reserve \(m_n\) ports for the parent and \(m_{n-1}\) for each of the \(d\) child slots, omitting the latter for \(n=0\). Place them in contiguous ordered groups of ports along the bottom face with spacing \(4w_n\) and at least \(w_n\) margin at either end. Indeed \(m_n+d m_{n-1}\le N_n/(20d w_n)+N_n/(40w_n)<N_n/(8w_n)\); increasing \(N_0\) if necessary handles the endpoints. Windows of all ports are pairwise disjoint within each box. The topmost box can keep its unused parent ports.

For a height-\(n\) child and its parent, join matched ports by \(m_n\) internally vertex-disjoint unbranched paths, each having \(k_n\) **internal vertices**. The parent uses precisely the interface for that child label. Choose \(k_n\ge1\) integer with
\[
       q^{k_n}\asymp\frac{(n+1)^2}{m_n}
                   \quad\text{for all sufficiently large }n;               \tag{1}
\]
a rounded logarithm gives this and \(k_n=O(n+1)\). Connect the ends of each port group in matching boundary order across its own narrow planar corridor, reversing the port order on the opposite side if required by the embedding. These corridors are planar: each child subtree decoration can be placed in its own exterior disk attached along the parent's consecutive child port group. Inductively the parent port group of each subtree lies along a free boundary arc, and disjoint corridors along disjoint port groups do not cross. Within each corridor the paths are parallel disjoint arcs. The finite graph is simple, connected, and has maximum degree six: cable interiors have degree two, and a bottom-side port of the triangular box has at most four box neighbors and gains only one. The lattice inside the boxes has degree at most six.

Root the decorated finite graph uniformly at a vertex. There are exactly \(d^{H-n}\) boxes of height \(n\), and the same number of outgoing cable bundles if \(n<H\). The total number of vertices divided by \(d^H\) is
\[
  \sum_{n=0}^H d^{-n}(N_n+1)^2
    +\sum_{n=0}^{H-1}d^{-n}m_n k_n
   \ \longrightarrow\ 
   Z:=\sum_{n\ge0}d^{-n}\big((N_n+1)^2+m_n k_n\big)<\infty.                  \tag{2}
\]
Hence the root's base height (using the lower height for cables) is tight and each fixed limiting height category has the corresponding normalized mass in (2). Given the category, the box or lower box of the cable is uniform at that height, and its local vertex index is uniform amongst the vertices of that category. At any fixed height and radius, the finitely many ancestor child labels seen when following the root upward are uniformly distributed words in the \(d\) choices, once \(H\) is large enough; a graph ball of fixed radius can traverse at most that radius plus one base edges, hence does not see the top. The finite configuration of boxes and channels of these labels determines its law. Thus the uniform rooting has a local weak limit, the equally decorated one-ended canopy with a uniform independent sequence of labels on the observed ancestor chain, rooted according to (2). Top-box boundary effects disappear by first discarding the uniformly small high-height root mass, then taking \(H\to\infty\) for the finitely many remaining heights. Independently of those labels, each base vertex has a unique unbounded ancestral ray and each descendant subtree of a fixed vertex is finite. We prove the two percolation statements for every such underlying decoration, not just for the root law.

## 3. The exact site threshold

**Below \(q\).** An infinite connected component must use infinitely many boxes because every box and every bundle is finite. From any vertex its projection must meet the base ray toward infinity and cross every sufficiently high ancestral link: removing that single base edge separates a finite decorated descendant subtree. A crossing to the parent needs at least one of the \(m_n\) paths with all \(k_n\) internal sites open. For \(p\in(0,q)\), write \(p=q^{1+\delta}\), \(\delta>0\). By (1) the probability of such a path at an ancestral link of lower height \(n\) is at most
\[
    m_n p^{k_n}\le C(n+1)^{2+2\delta}m_n^{-\delta}\longrightarrow0.
\]
Thus any fixed site's chance of belonging to an infinite component is zero; take a countable union. The case \(p=0\) is immediate.

**At \(q\).** Fix a single base ancestral ray. For each of its adjacent box pairs, say lower height \(n\), a matched pair of ports is *qualified* if its two port tests pass and all internal sites of its cable path are open. At this link these tests for different port pairs use disjoint sites, so the qualifications are independent. Each probability is at least \(\kappa^2 q^{k_n}\). Thus the probability that no pair is qualified is \(\le \exp(-c(n+1)^2)\) for large \(n\), by (1). We did not condition on either box backbone; independence is used only for the local port windows and cable interiors. The probability a box on the ray lacks its backbone is summable by §1 and the choice of \(A\). Taking the union bound of those two types of failure and Borel–Cantelli, almost surely every sufficiently high box has its backbone and every sufficiently high link has a qualified cable. On this joint event the backbone connects all its passing ports whether they are on the child or parent interface, and the qualified cable joins the two backbones. Hence there is an infinite open component, almost surely. Monotonicity and the below-\(q\) result give \(p_c=q\).
