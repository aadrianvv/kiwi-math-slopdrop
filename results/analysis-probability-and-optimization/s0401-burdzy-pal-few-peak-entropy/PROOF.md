# Few-peak lattice labelings: exact entropy and extensive boundary at every bulk rank

**Historical scope.** Burdzy and Pal's *Twin peaks*, posted in 2016, treats uniform vertex permutations conditioned on a small number of local maxima. In their [available author preprint, Theorem 4.2 and (4.1), pp. 6–7](https://arxiv.org/pdf/1606.08025#page=6), a one-peak labeling of the square has boundary at least \(n^{2-o(1)}\) at most ranks in the sense that all but \(o(n^2)\) ranks meet that bound with high probability. Their proof has a lower count \(\exp(2n^2\log n+o(n^2\log n))\) for labelings with one specified peak. The [journal record](https://doi.org/10.1002/rsa.20883) is 2020, first online 2019. Here the number of admissible permutations is \(N!\exp(-I_dN+o(N))\) for *every* sublinear positive peak count, and the boundary has order \(N\) **at every macroscopic rank simultaneously**, with an exponential conditional failure bound. We also identify \(I_d\) by finite-volume bounds with an explicit error order and by stationary entropy. This does **not** solve Burdzy–Pal's distinct [two-peak separation conjecture on the torus, p. 1](https://arxiv.org/pdf/1606.08025#page=1), or [Burdzy's Problem 9 on the square](https://sites.math.washington.edu/~burdzy/open_mathjax.php).

## 1. Statements

Fix \(d\ge2\). On the nearest-neighbor box \(Q_n=\{0,\ldots,n-1\}^d\), or the nearest-neighbor discrete torus of the same side length, put independent uniform \([0,1]\) values at the \(N=n^d\) vertices. The values induce a uniform permutation. A peak is strictly larger than all its neighbors in the chosen graph, \(H_n\) is the peak count, and \(C_j\) is the set of its \(j\) largest values. Write \(\partial C_j\) for the vertices *outside* \(C_j\) with a neighbor in \(C_j\).

In an \(m\)-box let \(q_m\) be the probability that none of its interior vertices \(\{1,\ldots,m-2\}^d\) is a peak (its boundary is unrestricted), and let \(a_m=-m^{-d}\log q_m\). There is \(I_d\in(0,\infty)\) such that
\[
 I_d=\lim_{m\to\infty}a_m=\sup_m a_m,\qquad
 0\le I_d-a_m\le C_d\frac{1+\log m}{m}\quad(m\ge2).
 \tag{1}
\]
For every sequence of positive integers \(k=k(n)=o(N)\), in both graph models,
\[
 \lim_{n\to\infty}N^{-1}\log\Pr(H_n=k)=-I_d.
 \tag{2}
\]
For each \(\epsilon\in(0,1/2)\) there exist \(\delta,c>0\), depending only on \(d,\epsilon\), such that for every such sequence \(k\), for all sufficiently large \(n\),
\[
 \Pr\!\left(\min_{\epsilon N\le j\le(1-\epsilon)N}|\partial C_j|<\delta N
                  \ \middle|\ H_n=k\right)\le e^{-cN}.
 \tag{3}
\]
The same full count and boundary conclusion in particular includes one and two peaks. On the torus, prescribing *any* independent set of \(k=o(N)\) peaks, including their highest one, does not alter the exponent (2); this statement alone gives no probability comparison between near and far pairs after conditioning.

## 2. A hierarchical tree with finite hook cost

For a rooted finite tree put \(s_v\) equal to the size of the rooted subtree at \(v\). The chance iid continuous labels decrease down its edges is \(\prod_v s_v^{-1}\): the root must be highest, and after conditioning on this the relative orders in its child trees remain independent uniform permutations. So the logarithmic cost is the hook sum \(\sum_v\log s_v\).

A nearest-neighbor box of maximum side \(n\), rooted at a prescribed **boundary** vertex, has a spanning tree of hook sum \(O_d(n^d)\). In each recursive box \(R\) take as a scaffold its entire vertex boundary and one middle coordinate hyperplane in every direction. If \(s\) is its maximum side, this has at most \(3d s^{d-1}\) vertices and is connected for \(d\ge2\); a coordinate side of length at most two simply makes the whole box scaffold. The complement is at most \(2^d\) rectangular boxes of maximum side at most \(s/2\). Tree each scaffold arbitrarily, root it at the vertex by which it is entered, and attach each child through precisely one boundary vertex adjacent to its parent scaffold. The subtree at a vertex first assigned to a scaffold of scale \(s\) has at most \(s^d\) vertices; no descendants return to a parent box. At depth \(j\) there are at most \(2^{dj}\) scaffolds each with \(s\le n2^{-j}\). Summing \(3d^2 2^{dj}(n2^{-j})^{d-1}\log(n2^{-j})\) for \(0\le j\le\lfloor\log_2 n\rfloor\) is \(O_d(n^d)\), by summing \(O_d(N)(r+1)2^{-r}\) backward from the bottom. Thus this spanning tree imposes one peak at its root for probability at least \(e^{-C_dN}\). Adding torus wrap edges does not create peaks or remove a globally largest vertex.

The disjoint \(m\)-block test gives \(q_n\le q_m^{\lfloor n/m\rfloor^d}\), since every block-interior vertex is also interior to \(Q_n\). Therefore \(\lim a_n=\sup_m a_m\). The tree bound makes this finite, and \(q_3<1\) makes it positive.

## 3. Sharp pressure: glue arbitrary free blocks across a low-cost seam

Fix \(M\ge3\), take \(n'=1+\ell M\le n\) maximal, and first work in the \(n'\)-box. The seam \(S\) consists of all vertices at which at least one coordinate is divisible by \(M\). Its complement consists of \(\ell^d\) blocks of side \(M-1\). There is a rooted spanning tree of \(S\), rooted at its upper corner, with
\[
 \sum_{v\in S}\log s_v\le
 C_d(\ell+1)^d M^{d-1}(1+\log M).                     \tag{4}
\]
To see this, take the coarse grid of junctions \(M j\), \(j\in\{0,\ldots,\ell\}^d\), and its tree from §2. Subdivide every chosen coarse edge into \(M\) unit edges. These edges lie in \(S\) because at least one other coordinate is fixed at a multiple of \(M\) (the dimension hypothesis matters). The disjoint half-open corner blocks \(\prod_i [j_iM,(j_i+1)M)\) restricted to the \(n'\)-box, with a terminal singleton interval when \(j_i=\ell\), each contain one junction. Their local seam is the union of lower faces, is connected, and has at most \(d M^{d-1}\) vertices. Attach the other vertices of each local seam as a forest rooted precisely at the already-subdivided tree vertices in that corner block, for instance by assigning each vertex not yet attached a parent one step closer to the roots. This creates no cycles. Each decoration vertex has at most \(dM^{d-1}\) descendants. Each junction \(j\) has descendants lying in its coarse descendant corner blocks, and each core vertex on the edge from a coarse parent to its child \(j\) has descendants in those same corner blocks plus possibly the parent's block. Its hook is consequently at most \(d M^{d-1}(s_j^{\rm coarse}+1)\). There are at most \(M\) such core vertices per coarse vertex, including the junction itself. Section 2's bound on the coarse hook sum and the size bound for all decorations give (4).

If \(n>n'\), treat the exterior rim \(Q_n\setminus Q_{n'}\) separately. It is connected (its upper coordinate slabs intersect), has \(O_d(Mn^{d-1})\) vertices, is adjacent to the chosen upper corner of \(Q_{n'}\), and can be tree-ranked with sole peak the upper corner of \(Q_n\). Even the crude cost \(|Q_n\setminus Q_{n'}|\log N\) is \(o(N)\) for fixed \(M\).

Put all block labels in \([0,1-2/M]\), all seam labels in \([1-2/M,1-1/M]\), and all rim labels in \([1-1/M,1]\). The logarithmic band cost per site is \(O_d((1+\log M)/M)+o(1)\), as \(|S|/N=O_d(1/M)+o(1)\). Conditionally the labels in each region remain independent continuous uniforms. Enforce the free-interior condition with probability \(q_{M-1}\) in each block. Block boundary vertices get a larger seam neighbor, so no block vertex is a peak. Impose the seam tree order, and the rim tree order if applicable. The seam peak is suppressed by its rim neighbor when the rim is nonempty; when the rim is empty the seam root is highest. This leaves exactly one peak at the upper corner of \(Q_n\); the event still works when wrap edges are added. Consequently, writing \(p_{n,1,r}\) for the sole peak at that corner, for each fixed \(M\)
\[
 \limsup_n -N^{-1}\log p_{n,1,r}
 \le (1-1/M)^d a_{M-1}+C_d(1+\log M)/M .
 \tag{5}
\]
Since \(p_{n,1,r}\le q_n\), this proves (1), and the pressure for one peak at that prescribed corner. On the torus stationarity gives the same for any prescribed root.

For sublinear \(k\) the upper bound follows by disjoint \(m\)-blocks, at most \(k\) of which can fail the free-interior condition in either graph. At fixed \(m\), this is \(o(\lfloor n/m\rfloor^d)\) blocks, so a binomial union bound gives \(\limsup N^{-1}\log\Pr(H_n=k)\le -a_m\), then \(-I_d\). For the lower bound choose \(A\) of \(k-1\) pairwise nonadjacent vertices not adjacent or equal to the sole root \(r\); bounded degree makes this possible since \(k=o(N)\). For \(k>1\) force all values on \(A\) into an upper band of length \(\eta=|A|/N\), others into the lower complementary band. Its mass is \(\exp(-N[-\eta\log\eta-(1-\eta)\log(1-\eta)])=\exp(-o(N))\). In the conditional sample, first simulate fictitious independent lower-band labels also on \(A\), independent of the actual upper-band labels. With probability \(p_{n,1,r}\) the full lower-band sample has sole peak \(r\). Now overwrite \(A\) by the actual upper labels. These become peaks; increasing them cannot create outside peaks, and leaves \(r\) a peak and highest among outside vertices. This proves (2). For the prescribed-highest assertion, in the torus instead start with sole peak at any other prescribed peak for \(k\ge2\), lift all other prescribed vertices, and require the specified highest vertex to receive the largest of the \(k-1\) iid upper-band labels, at cost \(1/(k-1)=\exp(-o(N))\). For \(k=1\) use the sole prescribed root directly.

## 4. Simultaneous linear boundary throughout the bulk

Fix \(\epsilon\), and put \(l=-\log(1-\epsilon)>0\). At any deterministic threshold \(t\in[\epsilon,1-\epsilon]\) a block is called pure if all its labels lie on the same side of \(t\). If its free-interior condition also holds, independence and affine rescaling give exactly the probability
\[
 q_m\,[t^{m^d}+(1-t)^{m^d}]\le 2q_m\,e^{-lm^d}.       \tag{6}
\]
A mixed block has an internal crossing edge because it is connected; hence it contains a low vertex in the outside boundary of the high set. If that boundary has at most \(\delta N\) vertices, at most \(\delta N\) blocks are mixed. If there are also exactly \(k\) peaks, at most \(k\) disjoint blocks fail their free-interior condition. Among \(B=\lfloor n/m\rfloor^d\) disjoint \(m\)-blocks at least \(B-\delta N-k\) are therefore both pure and free-interior-good. A union bound over the exceptional block sets gives an unconditional joint probability at most \(2^B (2q_m e^{-l m^d})^{B-\delta N-k}\).

Take \(m\) fixed large enough that \(a_m\ge I_d-l/8\) and \(\log 2/m^d\le l/8\). Then \(2q_m e^{-lm^d}\le\exp[-m^d(I_d+3l/4)]\). Choose \(\delta>0\) so that \(\delta m^d(I_d+l)\le l/8\). For all large \(n\) and all these thresholds the foregoing bound is at most \(\exp[-(I_d+l/4)N]\), using \(k=o(N)\) and \(m^d B/N\to1\).

At the rank \(j\) choose \(t=1-j/N\). The count \(J=|\{U>t\}|\) is \({\rm Bin}(N,j/N)\), independent of the permutation of the ranks, and \(j\) is a mode, so \(\Pr(J=j)\ge1/(N+1)\). On \(J=j\) the threshold set is exactly \(C_j\). Therefore the joint probability of \(H_n=k\) and a bad boundary at that rank is at most \((N+1)\exp[-(I_d+l/4)N]\). Union over the \(N\) possible ranks and divide by (2). This proves (3), for example with \(c=l/8\) for all sufficiently large \(n\).

## 5. Infinite-volume entropy identification

Let \(\mu\) be a shift-stationary probability law on \([0,1]^{\mathbb Z^d}\). Write
\[
 h(\mu)=\sup_m m^{-d}D(\mu_{Q_m}\,\|\,{\rm Unif}[0,1]^{\otimes Q_m}),
\]
which equals the limit of these normalized finite-block relative entropies: superadditivity on disjoint blocks against product measure proves this by tiling, as in §2. It is lower semicontinuous in local weak convergence. For any stationary \(\mu\) with no strict peak almost surely at the origin, the \(m\)-marginal is supported on the event defining \(q_m\), so its relative entropy is at least \(-\log q_m\). Thus \(h(\mu)\ge I_d\).

Conversely, condition the \(n\)-box or torus sample on \(H_n=k\), tile independent copies on disjoint \(n\)-boxes in \(\mathbb Z^d\), and randomize the grid origin uniformly over its \(n^d\) offsets. The stationary field has specific entropy at most \(-N^{-1}\log\Pr(H_n=k)\): in a much larger test cube, conditional on the offset, sum the entropies of the independent partial or complete tiles, each no larger than the full conditional entropy; then use convexity under averaging offsets and let the large cube grow. The stationary density of strict peaks is at most \(k/N+O_d(1/n)\), since only sites adjacent to seams can gain a new peak. Any local weak limit exists along a subsequence by compactness, has no strict peaks by the open-event Portmanteau bound, and has entropy at most \(I_d\) by lower semicontinuity and (2). In particular \(I_d\) is exactly the minimum specific relative entropy among stationary peakless fields, and all such subsequential local limits are minimizers. Finite entropy also ensures these limits have no finite-coordinate ties. No ergodicity, uniqueness, closed form for \(I_d\), or peak-distance law is asserted.