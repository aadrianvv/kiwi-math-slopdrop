# Sarrabezolles's full unequal-size octahedral-system and colourful-depth conjectures

Research draft, December 18, 2026. This extends the separate [large-class proof](sarrabezolles-unequal-colorful-simplicial-depth.md) to **arbitrary colour-class sizes at least two**. The exact named targets are Conjectures 5.3.2 and 5.3.3 on printed p.107 of [Pauline Sarrabezolles's 2015 thesis](https://cermics.enpc.fr/cermics-theses/2015/2015/sarrabezolles.pdf#page=111). We retain her parity reduction and minimum-degree umbrella construction; the new steps are an additive exact-price invariant across missing-colour fibers and an intersection forest on packets with disjoint varying coordinate sets. The previously solved equal-size classical conjecture is credited to [Sarrabezolles, JCTA 130 (2015), 119–128](https://arxiv.org/abs/1402.3413).

## 1. Statement and the price

Let \(\Omega\subseteq\prod_{i=1}^N X_i\), where all \(X_i\) are finite and \(|X_i|\ge2\). Call it an *octahedral system* if its intersection with every product of two-element subsets has even cardinality. A class is *covered* if all its elements occur in \(\Omega\). If \(\Omega\ne\varnothing\), let \(J\) be its covered classes, put \(m_i=|X_i|\), and choose any integer \(r\) with \(2\le r\le \min_{i\in J}m_i\). For any \(K\subseteq J\) define
\[
 P(K)=\sum_{i\in K}(m_i-2),\qquad
 t_J(K)=\max\big(\{m_i:i\in J\setminus K\}\cup\{1\}\big),\qquad
 \beta_r(t,k)=rt-(r-2)\min(t,k).
\]
**Theorem.** Every such system satisfies
\[
 |\Omega|\ \ge\ F_r(J):=\min_{K\subseteq J}
      \{P(K)+\beta_r(t_J(K),|K|)\}.                                         \tag{1}
\]
In particular, if every class is covered and \(m_1\ge\cdots\ge m_N=r\ge2\), the exact minimum equals
\[
 \min_{\substack{0\le c\le k\le N\\c\le m_{k+1}}}
 \left[\ \sum_{i=1}^k(m_i-2)+2c+r(m_{k+1}-c)\ \right],\qquad m_{N+1}=1,       \tag{2}
\]
as conjectured; the matching upper construction is the thesis's Proposition 5.1.1. The printed Conjecture 5.3.3 has stray geometric index symbols in the minimization, so (2) follows its explicit reference to the proposition, which gives the intended combinatorial expression.

Equivalence of the right sides for full coverage is simple. If \(K\) is not all classes, let \(t=t_J(K)\). For any paid class in \(K\) of size \(\le t\), remove it from \(K\). This leaves \(t\) unchanged and loses a rebate of at most \(r-2\), while removing weight \(m_i-2\ge r-2\). The price cannot rise. Iterate, leaving precisely the classes of size \(>t\), a prefix of the sorted sizes. The option of paying all classes is already a prefix. For each prefix choose \(c=\min(k,m_{k+1})\), which minimizes (2) because \(r\ge2\). Conversely every prefix is an admissible \(K\) in (1).

The geometric consequence is Conjecture 5.3.2: for \(d+1\) labelled colour classes \(S_i\subset\mathbb R^d\) of sizes \(m_i\ge2\) and any \(p\in\bigcap_i\operatorname{conv}S_i\), at least (2) colourful selections have \(p\) in their convex hull, using \(N=d+1,r=\min_i m_i\). This is a lower bound for geometry; sharpness of (2) here is asserted for abstract octahedral systems only.

## 2. Preliminaries retained from the umbrella method

A nonempty octahedral system covers some class, since otherwise a two-point box joining the coordinates of an edge to one isolated vertex in each class would contain exactly that edge. An umbrella varies in one entire class and fixes every other coordinate, and is a system. Symmetric difference is closed on systems. If a class \(i\) is not covered, every \(i\)-slice is a system with that coordinate dropped: append to a box in the smaller product the prescribed \(i\)-value and an isolated \(i\)-value (the slice at the latter is empty). Conversely any system on fewer coordinates lifts with fixed values in the missing coordinates, since a box then either misses it or tests its lower-dimensional parity.

Prove (1) by induction on \(k=|J|\), for every permissible \(r\) and any ambient class sizes. At \(k=1\) it is just the cost of covering that class, equal to the all-paid price. For \(k\ge2\), use the largest covered class, denoted \(\star\) and of size \(M\). Take a minimum-degree vertex \(x_0\) in it, of degree \(u\ge1\). Let \(W\) be the \(u\) disjoint umbrellas through its \(u\) edges, varying in class \(\star\). They agree with \(\Omega\) in the \(x_0\)-slice. Thus each other \(\star\)-slice \(D_x\) of \(\Omega\triangle W\), with that coordinate dropped, is itself a system. Every covered colour of a \(D_x\) is in \(J\setminus\{\star\}\): a formerly isolated vertex off \(\star\) cannot occur in a root umbrella. Each actual \(\Omega\)-slice has at least \(u\) edges. If \(u\ge r\), \(|\Omega|\ge rM\), the price obtained with \(K=\varnothing\); so throughout it suffices to treat
\[
 1\le u\le r-1.                                                            \tag{3}
\]

Split every \(D_x\) recursively along uncovered coordinates, dropping the split coordinate in each fiber. Discard empty pieces, and stop in a nonempty piece when every remaining class is covered. This process is finite and cannot leave zero free coordinates in a nonempty piece: a nonempty code always covers a class. Lift each final *packet* into the full product at its original fixed coordinates (including \(\star=x\)). These packets are disjoint, and each varies on precisely its active class set \(J_D\subseteq J\setminus\{\star\}\); it covers each of these classes in the smaller product and fixes every other coordinate. Induction (with the same \(r\)) applies to each nonempty packet and every nonempty lower-dimensional fiber whose covered class count is \(<k\). For a chosen price-minimizer \(K_D\subseteq J_D\), write
\[
 k_D=|K_D|,\qquad t_D=t_{J_D}(K_D),\qquad \beta_D=\beta_r(t_D,k_D).
\]
Then \(|D|\ge P(K_D)+\beta_D\) and \(\beta_D\ge2t_D\). If \(D\) pays for all active colours, \(t_D=1\) and \(\beta_D=2\); otherwise \(t_D\ge r\).

## 3. A covered colour missing from every packet: exact fiber aggregation

Suppose some \(j\in J\setminus\{\star\}\) is active in none of the packets. Every \(j\)-slice of a packet, with that coordinate dropped, is a lifted lower-dimensional system, because the packet fixes this coordinate; every \(j\)-slice of \(W\) is a union of \(\star\)-umbrellas. Therefore the \(j\)-slices of \(\Omega\) itself are systems.

Starting with \(E=\{j\}\), adjoin any remaining globally covered class that fails to be covered in *every individual sense*, i.e. is covered in **none** of the current nonempty joint fibers over \(E\). Dropping that coordinate in every fiber preserves the parity by §2. The isolated witness for that step may differ across fibers. This stops with \(E\ne\varnothing\) and \(J\setminus E\ne\varnothing\): a nonempty remaining fiber must cover a class, and one remaining globally covered class would necessarily be covered in some such fiber. At termination every \(i\in J\setminus E\) is covered in at least one fiber. Each \(i\in E\) was globally covered, so there are at least \(m_i\) nonempty fibers over \(E\).

For each nonempty fiber \(H\) use its induction price, denoting its paid set by \(K_H\), and let \(K=\bigcup_H K_H\) and \(t=t_J(K)\). Put \(T=\sum_H t_H\) and \(\Delta=\sum_H |K_H|-|K|\). Then \(T\ge t\): a largest unpaid class in \(E\) requires at least \(t\) nonempty fibers, while a largest unpaid class outside \(E\) is covered but unpaid in at least one fiber and forces that fiber's \(t_H\ge t\). The claim is automatic for \(t=1\). Repeated paid weights cost at least \((r-2)\Delta\), and total rebate multiplicity satisfies
\(\sum_H\min(t_H,|K_H|)-\Delta\le\min(T,|K|)\). Summing the induction prices therefore gives
\[
 |\Omega|\ge P(K)+rT-(r-2)\min(T,|K|)
          \ge P(K)+\beta_r(t,|K|)\ge F_r(J).
\]
The step uses monotonicity of \(\beta_r(T,|K|)\) in \(T\), with slopes \(2,r\). This is an exact cost aggregation, not a homogeneous-size estimate.

## 4. All remaining covered colours survive: a disjoint-variable overlap forest

Now select an inclusion-minimal family \(\mathcal O\) of packets covering every class of \(J\setminus\{\star\}\). This is possible in the remaining case, and each selected packet has a private active class not active in any other selected packet. Write \(q=|\mathcal O|\) and let \(\ell\) be the number of distinct \(\star\)-slices containing them, so \(\ell\le q\) and \(\ell\le M-1\). Set
\[
 K=\bigcup_{D\in\mathcal O}K_D,\qquad k_0=|K|,\qquad
 \Delta=\sum_{D\in\mathcal O}|K_D|-k_0.
\]
Let \(b\) be the number of selected packets not paying for all their active classes. Let \(I\) count intersections of selected packets and root umbrellas: equivalently \(I=\sum_{D\in\mathcal O}|D\cap W|\), since root umbrellas are disjoint, and each root umbrella meets a packet in at most one point (the packet has a fixed \(\star\)-coordinate).

We claim
\[
                  I\le u+q-1+(u-1)(b+\Delta).                             \tag{4}
\]
In the bipartite incidence graph between the \(u\) root umbrellas and the \(q\) packets, first delete the \(b\) packets with some locally unpaid class. The remaining active class sets are their paid sets. Delete at most \(\Delta\) more packets to make those sets pairwise disjoint: whenever two sets overlap, delete one of them, reducing the excess sum of cardinalities over union-cardinality by at least one. That excess for the subfamily is at most \(\Delta\) initially. On the surviving vertices the incidence graph is a forest. Indeed, on a proposed simple cycle take one packet. The two distinct root umbrellas entering it differ at their two intersections in some coordinate other than \(\star\), necessarily a coordinate in that packet's active set. Every other packet on the cycle fixes that coordinate, by disjointness of the active sets. Agreement at intersections propagates along the path around the rest of the cycle and forces the two values to agree, a contradiction. If \(s\le b+\Delta\) packets were deleted, the forest has at most \(u+q-s-1\) edges (there is at least one root umbrella). Restore the deleted packets, each of degree at most \(u\), to obtain (4).

Each unselected \(\star\)-slice (a slice containing no selected packet) contributes at least \(u\) to \(|\Omega|\); in selected slices count the points of the selected packets outside \(W\). The points counted this way belong to \(\Omega\) and are disjoint. By (4) and induction,
\[
 \begin{aligned}
 |\Omega|
 &\ge u(M-\ell)+\sum_{D\in\mathcal O}|D|-I\\
 &\ge P(K)+u(M-\ell-1)+1
         +\sum_{D\in\mathcal O}(\beta_D-1)-(u-1)b.                          \tag{5}
 \end{aligned}
\]
Indeed duplicate paid weights cost at least \((r-2)\Delta\ge(u-1)\Delta\) by (3). Every packet's contribution to the last two terms taken together is at least one: it is \(2-1=1\) if all paid, and \(\beta_D-u\ge2r-u\) otherwise.

## 5. Closing the price from the forest bound

Let \(t=t_J(K\cup\{\star\})\). If \(t=1\), (5) gives
\[
 |\Omega|\ge P(K)+u(M-\ell-1)+q+1\ge P(K)+M,
\]
the all-paid price, since \(u\ge1\), \(\ell\le q\), and \(\ell\le M-1\).

Suppose \(t\ge r\). There exists a special packet \(D_0\) covering a globally unpaid class of size \(t\), so \(t_0:=t_{D_0}\ge t\). Let \(j_0=|K_{D_0}|\); this packet is locally unpaid. Keeping its full term \(\beta_0-u=\beta_r(t_0,j_0)-u\), and at least one unit for every other packet, (5) gives
\[
 |\Omega|\ \ge\ P(K)+M-2+\beta_0
             +(u-1)(M-\ell-2)+(q-\ell).                                 \tag{6}
\]
We compare with the price \(P(K)+M-2+\beta_r(t,k_0+1)\) paid by \(K\cup\{\star\}\). Always \(\beta_0\ge\beta_r(t,k_0+1)\), by \(t_0\ge t\), \(j_0\le k_0\), and monotonicity. If \(\ell\le M-2\), there is nothing to prove. If \(\ell=M-1\), the last two terms in (6) are at least \(-(u-1)\). If there is another locally unpaid packet, its actual term \(\beta_D-u\ge2r-u\) pays the loss beyond the one unit already counted (since \(2r-u-1\ge u-1\)). If \(j_0<t\), there is instead a gain of \(r-2\ge u-1\) in comparing \(\beta_0\) to the desired base: \(\min(t,k_0+1)\ge j_0+1\). Thus only \(\ell=M-1\), \(b=1\), \(j_0\ge t\) remains.

All other selected packets are entirely paid and each has a private covered colour outside \(J_{D_0}\). These contribute distinct paid colours not in \(K_{D_0}\). Hence
\[
 k_0\ge j_0+q-1\ge t+M-2.
\]
If some class in \(K\) has size at most \(t\), drop it from the candidate paid set \(K\cup\{\star\}\). Its weight is at least \(r-2\ge u-1\), while the threshold remains \(t\) and the base stays \(2t\), because at least \(k_0\ge t\) paid classes remain. This pays for the entire possible loss in (6). If there is no such class, \(P(K)\ge(t-1)k_0\). Since \(\beta_0\ge2t\), (6) now yields
\[
 |\Omega|\ge (t-1)(t+M-2)+M-2+2t-(u-1)
            =tM+t^2-t+1-u\ \ge\ tM\ \ge\ rM.
\]
Use the empty paid set as before. This exhausts the cases and proves (1).

## 6. Geometric transfer even with colour classes of size below \(d+1\)

Translate \(p\) to zero. For transversal general position (no affine hull of a colourful subset of at most \(d\) points contains zero, and each complete colourful selection is affinely independent), the colourful simplices containing zero form an octahedral system by the usual [octahedron parity lemma](https://doi.org/10.1007/s00454-006-1233-3). Indeed for any two points per colour, extend the vertex assignment linearly on the boundary facets of a \((d+1)\)-crosspolytope. This is a map from \(S^d\) into \(\mathbb R^d\); the preimages of zero in the interiors of facets have mod-two degree zero because the image omits infinity in the compactified target. No lower-face preimage occurs by the assumed transversal general position. Every class is covered by [Bárány's prescribed-point colourful theorem](https://www.renyi.hu/~barany/cikkek/109.pdf#page=2) (the displayed Theorem 2.1 in Bárány–Matoušek): fix any vertex and use the \(d\) other classes. Therefore (1)–(2) give the desired count.

If some class has few vertices or the input is degenerate, we cannot assume that zero is an interior point of its convex hull in ambient \(\mathbb R^d\). Instead, in each class approximate one barycentric combination giving zero by a strictly positive convex weight vector. Subtract its weighted mean from all class points to get arbitrarily close points satisfying that exact positive dependence. Now allow further small perturbations **within the affine parameter space defined by those same fixed positive weights and exact zero mean in each colour**. In this space any chosen single vertex from each of any collection of distinct colours has a surjective coordinate projection: within each class, move its selected vertex arbitrarily and compensate with another vertex, which exists since \(m_i\ge2\) and has positive weight. For each colourful subset with at most \(d\) labels the bad condition of linear dependence with origin is contained in a proper polynomial zero set in this parameter space (some minor is nonzero under the surjective coordinate projection). For each complete colourful selection, affine dependence is likewise a proper polynomial zero set. Avoid their finite union with arbitrarily small perturbations. This preserves exact positive dependence in every class; the preceding general-position result applies. Along a subsequence, a fixed set of (2) labelled selections works, by finiteness. Convex-hull membership for the corresponding finite tuples persists in the limit. This proves the lower bound for colourful selections in the original configuration, allowing degenerate colourful hulls (the general-position version counts honest \(d\)-simplices).

## 7. Exact novelty scope

The formula (2) and its proposed lower bound are precisely the broader numbered 2015 conjectures. The equal-size classical conjecture and the exact few special parameter regimes in the original sources are not claimed new. The geometric result is the stated lower bound, not an equality classification or claim that every abstract extremizer is geometrically realizable. The comparator upper for abstract systems is an explicit prior construction, not part of the claimed novelty. Targeted literature and direct default-branch code searches of the two relevant math collections did not locate a matching full general proof; this remains a priority check, not a comprehensive historical claim.