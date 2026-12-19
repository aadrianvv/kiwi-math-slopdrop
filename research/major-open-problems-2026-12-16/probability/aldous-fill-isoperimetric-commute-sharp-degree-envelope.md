# Sharp fixed-degree interpolation and the edge-clock threshold under raw-edge isoperimetry

## 1. Statement and priority

Let \(G\) be a connected simple \(d\)-regular graph on \(n\ge2\) vertices. Write \(\tau^*=\max_{x,y}(\mathbb E_xT_y+\mathbb E_yT_x)\) for simple random walk, counted in steps (equivalently, continuous time with total jump rate one). Fix \(\delta>0\) and \(1/2<\gamma\le1\), and assume
\[
 |\partial_E A|\ge\delta |A|^\gamma \qquad(0<|A|\le n/2). \tag{1}
\]
Uniformly in \(n,d\), define
\[
 M_{\gamma}(n,d)=
 \begin{cases}
 n\min\{n^{1-\gamma},\,d^{\,2(1-\gamma)/\gamma}\}, & 1/2<\gamma<1,\\
 n[1+\log\min\{d,n/d\}],&\gamma=1 .
 \end{cases}
\]
Then \(\tau^*\le C_{\delta,\gamma}M_\gamma(n,d)\). For every integer \(d\ge d_0(\delta,\gamma)\) and every \(n\ge2(d+1)\) with \(nd\) even, there is a graph satisfying (1) with \(\tau^*\ge c_{\delta,\gamma}M_\gamma(n,d)\). For \(n\le2d+1\) every connected simple \(d\)-regular graph instead has \(\tau^*\asymp n\), with absolute constants, so this is the exact order also whenever the profile class in that dense range is nonempty. For \(d<d_0\) the upper bound is \(O_{\delta,\gamma}(n)\) and every nonempty class has the matching lower bound. All these assertions hold for maximum one-way mean hitting time as well, since it lies between \(\tau^*/2\) and \(\tau^*\).

For comparison, the proof independently recovers the following previously obtained regular-case estimate, requiring no profile (1):
\[
 \tau^*\le C n^2/\rho \tag{2}
\]
for a connected simple regular graph of edge connectivity \(\rho\), with an absolute constant.

**Original scope and priority.** [Aldous–Fill, Chapter 6, dated 31 October 1994, §6.5](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S5.html) asks for \(\tau^*\le K_{\gamma,\delta}n\) in (1), \(1/2<\gamma<1\), with no degree bound in the printed question. [Benjamini–Kozma, Theorem 2.1 and §3.1](https://arxiv.org/pdf/math/0212322#page=3) give the bounded-degree result and explicitly identify the unbounded-degree negative answer, with a parallel-edge cycle example at \(\gamma=2/3\) and a brief suggestion of a simple-graph counterpart. They use independent rate-one clocks on edges, not total rate one; see §5 below on this distinction. Thus the raw negative answer is **not** a new claim. [Sauerwald–Zanetti, §4 and Theorem 4.2](https://arxiv.org/html/1903.01342#S4) use the bounded-degree reading and prove its dynamic extension. Their [Lemma 6.1 and Theorem 6.4](https://arxiv.org/html/1903.01342#S6) give a potential-order upper bound and an edge-connectivity bound which in the regular case is \(O(n^2(\log d/d+1/\rho))\). [Huang–Liao–Tang, Lemmas 2.1–2.2](https://arxiv.org/html/2610.25800v1#S2) give the same cut-current and two-cut counting identities used below, and a voltage-gap linear program for *unrestricted* extremal regular commute times. Earlier work in this campaign already gave the [sharp degree-worst envelope, including the linear-profile endpoint](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/aldous-fill-sharp-unnormalized-edge-expansion-commute.md): order \(n^{2-\gamma}\) for \(0<\gamma<1\) and \(n\log n\) at \(\gamma=1\), without prescribing the degree. Its [Sauerwald–Zanetti companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/probability/sauerwald-zanetti-edge-connectivity-log-free-commute.md) also proved the stronger minimum-/average-degree form \(O(n^2\bar d/(d_{\min}\rho))\) for irregular graphs, with matching regular families. The new conclusions here are the sharp **joint \((n,d)\) profile** (with matching examples at every admissible large degree and order in the stated range) and the threshold at \(\gamma=2/3\) for independent rate-one edge clocks. The block-gap proof of (2) is included as an alternative proof of the regular case, not a separate result. The fixed-degree expander input for the lower bound is classical.

There is also a short direct simple-graph obstruction for \(1/2<\gamma<1\), without expanders. Start from two copies of \(K_p\), choose the same even number \(w\) of vertices in each, delete one matching saturating the chosen vertices on each side, and add a perfect cross matching between the two chosen sets. This is simple \((p-1)\)-regular. Choose \(w=2\lceil\delta p^\gamma/2\rceil\le p\) for large \(p\). If a set of size \(\le p\) rounds by majority to one full block, its cut has at least \(w\) edges: changing \(\eta\) vertices from the rounded set loses at most \(\eta\) cross edges and gains at least \((p/2-1)\eta\) internal cut edges. If it rounds to no blocks or both blocks, the same internal bound alone is at least \((p/2-1)|A|\). The cross cut has resistance lower bound \(1/w\) for every terminal pair on opposite sides, so \(\tau^*\ge 2p(p-1)/w\asymp_{\delta,\gamma} p^{2-\gamma}\). This equal-size construction is the same illustration as the two-near-clique construction in the earlier campaign note; it is not a separate priority claim.

## 2. A voltage rank-block bound

Give every edge unit resistance. Fix distinct terminals \(x,y\), put \(V\) equal to the potential of the unit \(x\)-to-\(y\) electrical current, and order vertices \(v_1,\dots,v_n\) nonincreasingly by potential, with \(v_1=x,v_n=y\) by the maximum principle and tie breaking. Set \(g_i=V(v_i)-V(v_{i+1})\ge0\), \(S_i=\{v_1,\dots,v_i\}\), \(B_i=|\partial_E S_i|\), and let \(C_{ij}\) count edges crossing both cuts. Summing Kirchhoff's equation on \(S_i\) and expanding each edge drop in the ordered gaps gives
\[
 R(x,y)=\sum_{i=1}^{n-1}g_i,\qquad 1=\sum_{j=1}^{n-1}C_{ij}g_j. \tag{3}
\]
For \(r=|i-j|\), at most \(dr\) edges counted in \(B_i\) can be lost when requiring both cuts, and the intervening \(r\)-vertex slab has boundary at least \(r(d-r+1)\), all counted by \(B_i+B_j\). Hence
\[
 C_{ij}\ge B_i-dr,\qquad B_i+B_j\ge r(d-r+1). \tag{4}
\]
The two facts are also immediate from the exact identity \(B_i+B_j=|\partial_E(S_i\triangle S_j)|+2C_{ij}\) and the upper bound on the number of slab edges incident to one cut only.

**Rank-block estimate.** If \(J\) is a nonempty interval of cut ranks with diameter at most \(d/4\) and \(b=\min_{i\in J} B_i\), then
\[
 \sum_{i\in J}g_i\le C/b. \tag{5}
\]
Choose a minimizer \(j_0\), and let \(r_*=\max(1,\lceil 8b/d\rceil)\). The near part \(|i-j_0|<r_*\) partitions into \(O(1)\) intervals of integer diameter at most \(b/(2d)\); use singletons if that width is less than one. Indeed its length is \(O(1+b/d)\), and a subinterval may contain \(1+\lfloor b/(2d)\rfloor\) ranks. For a representative \(i\) of each subinterval, (4) gives \(C_{ih}\ge b/2\) throughout, so (3) bounds its total gap by \(2/b\). In the far shell \(r\le |i-j_0|<2r\) with \(r=2^k r_*\), the slab is still of width at most \(d/4\), so \(B_i\ge(3/4)dr-b\ge dr/2\). Split this shell into \(O(1)\) intervals of integer diameter at most \(r/4\), separately on either side. Each has \(C_{ih}\ge dr/4\) from a representative cut and hence total gap at most \(4/(dr)\). Summing the geometric series gives \(O(1/(dr_*))=O(1/b)\). This proves (5), including small \(d\) when the only allowable blocks are singletons.

Partition all cut ranks into \(O(n/d)\) blocks in (5), each with \(b\ge\rho\). Then \(R(x,y)\le Cn/(d\rho)\). The standard commute identity \(\mathbb E_xT_y+\mathbb E_yT_x=2|E(G)|R(x,y)=ndR(x,y)\) gives (2). If \(n\le2d+1\), the smaller side of any cut has size \(1\le i\le d\), so its boundary is at least \(i(d+1-i)\ge d\); then (2) is \(O(n)\). In any regular graph the energy spent on the \(d\) edges incident to \(x\) is at least \(1/d\) by Cauchy–Schwarz and unit flux, so \(\tau^*\ge n\).

## 3. Sharp upper bounds from the profile

It suffices to sum over dyadic shells \(s\le i<2s\) of cut ranks in the first half, and do the same after reversal in the second half. For \(s<d/8\), simplicity gives \(B_i\ge i(d+1-i)\ge 3ds/4\). Partition the shell into \(O(1)\) pieces of diameter at most \(s/4\); (3)–(4) give \(O(1/(ds))\) for its gap sum. All such shells contribute \(O(1/d)\).

For \(s\ge d/8\), put \(b_s=\delta s^\gamma\). Partition the shell into \(O(s/d)\) blocks of diameter at most \(d/4\) and use (5), giving \(O(s/(db_s))\). Also, partition into intervals of diameter at most \(b_s/(2d)\); \(C_{ih}\ge b_s/2\) in each interval from a representative rank. There are \(O(1+sd/b_s)=O(sd/b_s)\) intervals, since for a nonempty shell \(b_s\le B_i\le di\le 2sd\). The gap bound is therefore
\[
 O\!\left(\min\left\{s/(db_s),\,sd/b_s^2\right\}\right). \tag{6}
\]
After multiplication by \(nd\), the two terms in (6) are \(O_{\delta,\gamma}(n s^{1-\gamma})\) and \(O_{\delta,\gamma}(nd^2 s^{1-2\gamma})\). Their crossover is \(s_*=(d^2/\delta)^{1/\gamma}\). If \(\gamma<1\), the first dyadic series increases geometrically and the second decreases geometrically, so the sum is \(O_{\delta,\gamma}(n\min(n,s_*)^{1-\gamma})\). The initial \(O(n)\) fits this estimate with constants depending on \(\delta,\gamma\); for \(d\) bounded in terms of these constants the same conclusion follows from (6). If \(\gamma=1\), each dyadic scale between order \(d\) and \(\min(n,s_*)\) contributes \(O_\delta(n)\), while the tail past \(s_*\) is geometric. The number of such scales is \(O_\delta(1+\log\min(d,n/d))\). This proves the two stated upper orders.

## 4. Exact regular lower construction, without a divisibility assumption

Put \(p=d+1\) and \(m=\lfloor n/p\rfloor\ge2\). Divide the \(n\) vertices into \(m\) blocks of sizes \(p_i\in[p,3p/2+2]\) with \(dp_i\) even. For even \(d\), distribute the remainder as equally as possible in single units; for odd \(d\), \(p,n\) are even, and one distributes pairs of units. On each block start with a simple \(d\)-regular graph: a cyclic graph with steps \(1,\ldots,\lfloor d/2\rfloor\) in both directions and, for odd \(d\), the antipodal matching. These choices are possible since \(p_i\ge d+1\) and the odd-degree matching has even block size.

Fix a family of simple bounded-degree core expanders, one for each core size \(q\ge2\), with \(|\partial A|\ge h\min(|A|,q-|A|)\) for an absolute \(h>0\). For completeness [Bollobás's fixed-degree random-regular isoperimetric theorem](https://www.sciencedirect.com/science/article/pii/S0195669888800143) supplies these on all large even sizes. For any odd size subdivide one edge of the preceding even-size member: the old cut is not decreased by the subdivision and its old smaller side has at least the new smaller size minus one. For new smaller size one use connectivity. A finite number of small sizes can instead be complete graphs. A one-vertex core is allowed with no edges.

Set \(b_0=4^\gamma\delta+1\) and choose a tail length
\[
 L=\min\{\lfloor m/2\rfloor,\ \max(1,\lfloor a p^{\,2/\gamma-1}\rfloor)\},
\]
where \(a>0\) is sufficiently small depending on \(\delta,\gamma\) and the fixed core family. Take the macrograph on the \(m\) blocks to be a core expander of size \(m-L\), with one path of \(L\) new block vertices attached to one core vertex. Fix an absolute maximum macro degree \(D\) including this attachment. All core adjacencies will carry \(W_0=2\lfloor p^2/(20000D)\rfloor\) cross edges; the \(j\)-th tail interface, counting from the tip and including the attachment at \(j=L\), carries \(W_j=2\lceil b_0(pj)^\gamma/2\rceil\). For large \(p\), choose \(a\) so \(W_L\le W_0/4\), possible since \((pL)^\gamma\le a^\gamma p^2\) once \(a p^{2/\gamma-1}\ge1\).

**Realizing the weights.** Let \(r=\lfloor p/16\rfloor\). For each desired pair of cross edges between two blocks, take one still-present internal edge of the first block with both ends unsaturated (each has fewer than \(r\) internal edges previously removed). In the second block, take an analogous internal edge whose endpoints are also not already cross-neighbors of either selected endpoint of the first edge. Delete the two internal edges and add two corresponding cross edges. This preserves every vertex degree, prevents duplicate edges and keeps the removed internal degree and cross degree equal at each vertex and at most \(r\). To see the choices exist at each step, the total cross incidence of a block is at most \(DW_0\le p^2/10000\) even at completion, so at most \(p^2/(10000r)\le p/500\) vertices are saturated for large \(p\). At most another \(2r\) are excluded in the second block. The internal minimum degree is at least \(d-r\), larger than the total number excluded, so the allowed nonempty set contains an internal edge. Iterate to the prescribed even counts; no other edges are added.

**The profile after switching.** Given \(A\), round it within each block by majority to a union \(U\) of whole blocks. Let \(\eta=|A\triangle U|\). An internal cut in a block with smaller side of size \(z\le p_i/2\) originally has at least \(z(d-z+1)\) edges, of which at most \(rz\) were removed. The cross-block cut can lose at most \(r\eta\) from that for \(U\). Thus
\[
 |\partial_E A|\ge |\partial_E U|+(d+1-\max_i p_i/2-2r)\eta
                \ge |\partial_E U|+(p/12)\eta 
\]
for large \(p\). For \(0<|A|\le n/2\), if \(\eta\ge |A|/2\), this proves (1). Otherwise both \(U\) and \(U^c\) have size at least \(|A|/2\), and, writing \(s\) for the smaller of the two numbers of blocks, \(|A|\le 4ps\). It is enough to show \(|\partial_E U|\ge b_0(ps)^\gamma\).
* If \(s\le2L\) and some core edge crosses, its weight \(W_0\ge4W_L\) suffices.
* If no core edge crosses, all core blocks lie on one side. The other side is the smaller by number of blocks since \(L\le m/2\), and its furthest tail block from the tip has index \(j\ge s\). Its following interface crosses and has weight \(W_j\).
* If \(s>2L\), each side contains at least \(s-L\ge s/2\) core blocks, and the core contributes at least \(hW_0s/2\ge b_0(ps)^\gamma\) for large \(p\), uniformly in \(s\), since \(\gamma\le1\).

**Resistance.** Fix terminals in the tip and a core block. The \(L\) tail interfaces are pairwise edge-disjoint separating cutsets; unit current across each has energy at least \(1/W_j\) by Cauchy–Schwarz. Thus
\[
 R(x,y)\ge\sum_{j=1}^L 1/W_j
 \ \ge\ c_{\delta,\gamma} p^{-\gamma}\sum_{j=1}^L j^{-\gamma}.
\]
Now \(pL\asymp_{\delta,\gamma}\min(n,p^{2/\gamma})\) and \(d\asymp p\). For \(\gamma<1\) this gives \(ndR(x,y)\gtrsim_{\delta,\gamma}n(pL)^{1-\gamma}\), as claimed. At \(\gamma=1\) it gives \(ndR(x,y)\gtrsim_\delta n(1+\log L)\), which is the claimed order because \(L\asymp_\delta\min(d,n/d)\). In particular \(\gamma=1\) with raw edge boundary does not by itself give a degree-independent linear bound; the expander inference after the original question requires the *normalized* conductance to be bounded below.

## 5. A different sharp threshold for independent unit-rate edge clocks

If instead each edge carries a rate-one clock and the walk exits each vertex at rate \(d\), all the mean times above divide by \(d\). For fixed \(\delta>0\) the largest possible order over degrees, in simple regular graphs, is \(n^{2-3\gamma/2}\) if \(1/2<\gamma<2/3\), and \(n\) if \(2/3\le\gamma\le1\). For the first range, divide the upper bound by \(d\) and optimize: the increasing \(d^{(2-3\gamma)/\gamma}\) and decreasing \(n^{1-\gamma}/d\) branches balance at order \(n^{\gamma/2}\). For \(\gamma\ge2/3\) the first exponent is nonpositive (\(\gamma=1\) follows directly from \((1+\log d)/d\)). The matching examples in §4 take even \(d\asymp n^{\gamma/2}\) in the first range, or fixed sufficiently large even \(d\) in the second. In particular the Benjamini–Kozma parallel-edge example at \(\gamma=2/3\) under this clock cannot be transferred to simple regular graphs preserving that exponent and superlinear time. This does not conflict with the negative result for the step-counted question of Aldous–Fill.
