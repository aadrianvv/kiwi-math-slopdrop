# Poisson spatial extremes below the two-dimensional percolation window

Proposed proof, not externally refereed.

## 1. Statement; meaning of the normalization

Work with site percolation on the triangular lattice in integer oblique coordinates (adjacent steps \(\pm(1,0),\pm(0,1),\pm(1,-1)\)). Let \(p=p_N<1/2\) tend to \(1/2\), let \(L=L(p)\) be the standard subcritical finite-size length, and suppose \(W=N/L\longrightarrow\infty\), with no lower bound on its rate of divergence. Use the free box \(Q_N=\{0,\ldots,N-1\}^2\). For the full-lattice cluster of zero, with mass \(V=0\) when zero is closed, put
\[
 q_p(m)=\mathbb P_p(V=m),\qquad \nu_p(m)=\sum_{j\ge m}\frac{q_p(j)}{j},\quad m\ge1 .
\]
This is the actual mean number per vertex of clusters of size at least \(m\), not the tail of the size-biased cluster of zero. For each cluster \(C\) in the free box let \(x(C)\) be its lexicographically least site. Then the point process of
\[
 \left(\frac{x(C)}N,\ -\log\{N^2\nu_p(|C|)\}\right)
\]
converges vaguely in law on \([0,1]^2\times\mathbb R\) to a Poisson point process with intensity \(dx\,e^{-z}dz\). In particular, if \(M_N\) is the largest free-box cluster mass, then
\[
 \mathbb P\big(-\log\{N^2\nu_p(M_N)\}<z\big)\ \longrightarrow\ \exp(-e^{-z}) . \tag{1}
\]
On the event of an empty box take the transformed maximum as \(-\infty\). More generally, for any integer thresholds \(m_N\) with \(N^2\nu_p(m_N)\to\lambda<\infty\), the spatial process of anchors above that threshold converges to rate \(\lambda\,dx\). The latter statement does not require the mesh-vanishing argument of §4.

This is a joint near-critical result about real, unrandomized mass ranks. It does **not** substitute a fixed location and scale to obtain an affine Gumbel limit for the raw mass. [Bazant's 1999 preprint/2000 paper](https://arxiv.org/pdf/cond-mat/9905191), especially §§II–III, predicts the subcritical Gumbel behavior with a discrete effect and critical crossover. [Borgs–Chayes–Kesten–Spencer, Theorems 3.1(ii), 3.5 and 3.6](https://cs.nyu.edu/~spencer/papers/borgs1.pdf#page=15) already identify the order of the largest masses below the window in planar bond percolation. The fixed-parameter [van der Hofstad–Redig maximal-cluster approximation](https://arxiv.org/abs/math/0402169) and the [van der Hofstad–Kager pattern and ratio limit results](https://arxiv.org/pdf/0705.4534#page=8) provide the close prior mechanisms. Their fixed-parameter discrete amplitudes do not give the present simultaneous limit as \(p\uparrow p_c\), \(W\to\infty\). The proof below uses no asymptotic formula for \(q_p\) in the extreme tail. Targeted searches did not locate this joint spatial statement.

## 2. Uniform localization at the correlation scale

The standard uniform near-critical input is [Nolin, Lemma 37 and Remark 38, (7.19) and (7.23)](https://arxiv.org/pdf/0711.4948#page=58): easy-direction crossings of fixed-aspect parallelograms of scale \(r\) have probabilities at most \(C e^{-c r/L(p)}\) under \(p<1/2\), with constants allowed to depend on the fixed aspect. Hard-direction crossings imply, by restricting the crossing to a transverse square strip, a square crossing with the same bound up to constants. Coordinate interchange preserves the triangular lattice. In particular, an \(L\)-box connects to distance \(bL\) from itself with probability at most \(C e^{-c b}\) for \(b\ge4\): any such path crosses one of a bounded number of parallelograms of both dimensions of order \(bL\) in a square annulus around the box (see also Nolin's (7.38)). Throughout this proof round lengths to integers, changing these bounds only by constants.

Call a full-lattice cluster long if its oblique \(\ell^\infty\)-diameter exceeds \(R=\lceil K L\log W\rceil\). For any box \(B\) of side \(L\), each distinct long cluster meeting \(B\) witnesses an open path from \(B\) to distance at least \(R/4\) from it: from any one vertex in \(B\), at least one endpoint of a diameter has distance \(>R/2\), and subtracting the diameter of \(B\) is harmless for \(W\) large. If \(j\) distinct such clusters exist, their \(j\) witnesses are site-disjoint. The iterated BK inequality, a bound by \((Ce^{-cR/L})^j\), and summation over \(j\) give
\[
 \mathbb E_p\#\{\text{long full clusters meeting }B\}\le C e^{-cR/L}.  \tag{2}
\]
Partitioning or covering a larger square of side \(D\) by \(O((1+D/L)^2)\) boxes gives the corresponding expectation bound there. In particular the expected number of long clusters meeting \(Q_N\) is \(O(W^2 e^{-cR/L})=o(1)\); take \(K\) large enough for \(e^{-cR/L}=O(W^{-6})\). The point of this count is to avoid a microscopic union bound with an unwanted power of \(L\), which would break when \(W\) grows slowly.

For a finite cluster on the full lattice, its lexicographic anchor is translation covariant. Sending \(1/|C|\) from every vertex of a cluster \(C\) to that anchor, only when \(|C|\ge m\), gives expected anchor frequency \(\nu_p(m)\) per site by translation invariance and Tonelli. The same applies with intervals of masses or other deterministic mass weights. In what follows take a mass threshold \(m\) with \(N^2\nu_p(m)\) bounded. The expected number of above-threshold full clusters with anchor in a set of \(h\) sites is exactly \(h\nu_p(m)\).

An above-threshold cluster meeting but not contained in \(Q_N\) is long, or has its full anchor in the inner/outer boundary collar of width \(R+1\) around \(Q_N\). Indeed any short cluster intersecting both sides lies within distance \(R\) of an inside/outside crossing location. Including long clusters by (2), its probability of occurrence is \(o(1)+O((NR+R^2)\nu_p(m))=o(1)\). A box cluster above threshold is a subset of a full cluster above threshold. Thus, with probability tending to one, free-box and full-lattice anchored clusters above the threshold coincide, including their masses and anchors.

## 3. Independent superboxes give the marked law for rare clusters

Tile \(Q_N\), except a remaining band along its far edges, by disjoint integral squares \(D\) of side \(S=\lfloor L\sqrt W\rfloor\). Retain only clusters of diameter at most \(R\) whose anchor belongs to the core of one tile, at distance at least \(2R+2\) from that tile's outside. Because \(R/S\to0\) and \(S/N\to0\), omitted anchors above the mass threshold have expected number at most
\[
 O\big((R/S+S/N)N^2\nu_p(m)+W^2e^{-cR/L}\big)=o(1). \tag{3}
\]
The processes of retained clusters are independent between tiles. In fact they can be determined from configurations restricted to their own tiles: an apparent local cluster with anchor in the core and diameter at most \(R\) is globally identical, since it is disjoint from the tile boundary and no outside vertex can be adjacent to it. The converse is immediate for a retained full cluster.

Let \(Y_D\) be the number of retained clusters in tile \(D\) with mass at least \(m\). Let \(H_D\) be the increasing event that there is a connected set of \(m\) open sites containing some vertex of \(D\). It is determined by finitely many sites (distance at most \(m\) from \(D\)). A witnessing cluster that is short has its anchor in the \(R\)-enlargement of \(D\); a long one is controlled by (2). Therefore
\[
 p_D:=\mathbb P_p(H_D)\le C S^2\nu_p(m)+C(S/L)^2 e^{-cR/L}=O(W^{-1}).
\]
Here \(S/L\asymp\sqrt W\). If \(Y_D\ge j\), choose in each counted full cluster a connected \(m\)-site subset containing its anchor (successively add neighbors from that cluster). These are disjoint witnesses for \(j\) occurrences of \(H_D\). BK thus gives \(\mathbb P(Y_D\ge j)\le p_D^j\). In particular \(\sum_D\mathbb E[Y_D(Y_D-1)]=O(Wp_D^2)=o(1)\), and \(\sup_D\mathbb E Y_D=o(1)\).

This argument applies to the location and to any deterministic marks of the actual masses. For a bounded nonnegative test \(f\) supported above the threshold, the tile Laplace exponent is
\[
 1-\mathbb E\exp\{-\textstyle\sum_{C\text{ retained in }D} f(C)\}
 =\mathbb E\textstyle\sum_{C\text{ retained in }D}(1-e^{-f(C)})
         +O(\mathbb E[Y_D(Y_D-1)]) .
\]
The error is zero when \(Y_D\le1\), and is bounded by \(Y_D\) otherwise. The left-hand terms tend uniformly to zero, have bounded sum, and the sum of errors tends to zero. Independence, the expansion of the log of a product, and (3) show that the full process has the Poisson Laplace limit whenever the mean measures on the right converge. This also applies directly to the joint void probability on a mark half-line of bounded total intensity. In particular, taking unmarked masses above any given \(m_N\) immediately proves the stationary anchor Poisson assertion in §1, since the intensity is exactly the site grid Riemann sum. The same argument for one-sided mass cutoffs applies to probabilities of no points (the product of \(\mathbb P(Y_D=0)\)).

## 4. Genuine rare mass ranks: the tail has vanishing lattice jumps

We prove, jointly whenever \(p\to1/2\) from below and \(m\to\infty\), that
\[
     \frac{q_p(m)/m}{\nu_p(m)}\longrightarrow0.                    \tag{4}
\]
The argument is a uniform leaf-pattern insertion plus a conditional Bernoulli reservoir. It distinguishes (4) from any assertion about tails on scales of order \(L^{91/48}\).

First \(q_p(m)=\exp(-o(m))\) along every such sequence. For a lattice animal (finite connected site set) \(A\), let \(w_p(A)=p^{|A|}(1-p)^{|\partial A|}\). The sum of \(w_p(A)\) over translation classes with \(|A|=m\) is \(q_p(m)/m\). Translate a second animal to the column immediately to the right of the rightmost column of the first, aligning the second's least vertex in its leftmost column to a horizontal neighbor of the first's least vertex in its rightmost column. Their connected union has size equal to the sum and boundary contained in the union of their boundaries. For fixed two sizes, the union determines both translation classes: the left animal is precisely the required number of lexicographically first sites. This proves supermultiplicativity of \(q_p(m)/m\). At \(p=1/2\) the critical one-arm polynomial lower bound prevents exponential decay of the mass tail, so Fekete gives \((q_{1/2}(m)/m)^{1/m}\to1\). (The polynomial lower bound alone is enough: a radius-\(r\) arm contains at least \(r\) vertices.) Since \(|\partial A|\le6|A|\), changing \(p\) from \(1/2\) multiplies each weight by a factor between \(e^{-C|p-1/2|m}\) and \(e^{C|p-1/2|m}\) for \(p\) in a fixed interior interval. This proves the claimed subexponential exact-mass bound without using a critical local equivalent.

Here are details of the uniform insertion. Fix a square tile \(S_x=x+[-4,4]^2\) about each potential center \(x\), and its one-neighbor collar. In its prescribed closed-center pattern, the center and five of its six neighbors are closed, the remaining neighbor (portal \(x+(1,0)\)) and every other site of \(S_x\) are open. This open core is connected (it includes the square outside the inner \(3\)-by-\(3\) and the portal connects horizontally to it) and contains the whole tile boundary. Choose an integer spacing \(J\) so large that tiles and collars in any one residue class modulo \(J\mathbb Z^2\) are disjoint and nonadjacent. These \(F=J^2\) phases cover all possible centers. In each phase omit the tile containing zero, if any. If the root cluster size is \(m\), some phase has at least \(\beta m\) tiles touching it for constant \(\beta>0\): count each of the \(m\) vertices as the center in its own phase, then lose at most \(F\) omitted tiles. An occurrence in a phase means the tile has the prescribed pattern, with its portal in the root cluster.

There are constants \(a,c>0\) such that, uniformly for \(p\) in a fixed compact subinterval of \((0,1)\), the probability that the root cluster has size \(m\), touches at least \(\beta m\) tiles of a particular phase, but has at most \(am\) occurrences there, is at most \(e^{-cm}\) for large \(m\). Indeed, choose any \(h=\lfloor\delta m\rfloor\) touched nonoccurring tiles, with \(a,\delta\) to be chosen small. In each chosen tile impose the prescribed pattern, and close every collar site not in the original root cluster; retain original root-cluster collar sites. The root cluster outside changed tile interiors is unchanged as a set: old paths entering/leaving any changed tile can be reconnected through its open boundary; no exterior noncluster site can newly enter since all exterior neighbors of a changed tile not originally in the cluster were closed. All chosen portals join the root cluster (zero is outside each chosen tile). At all untouched tiles the pattern and portal membership are unchanged, so there are at most \(\lfloor am\rfloor+h\) occurrences in the output, including every chosen tile. Reconstruct the changed tiles from that occurrence set, then specify the old states in their uniformly bounded footprints and collars. Each changed bit has bounded product-measure likelihood ratio, uniformly in \(p\). Consequently the input event's probability times \(\binom{\lfloor\beta m/2\rfloor}{h}\) is at most \(\binom{\lfloor am\rfloor+h}{h}C_0^h\) times the total output probability, bounded by one. Formally one may sum over all selected tile sets and all subsets of their footprints to be flipped, using product-measure change of variables under each finite flip and the stated multiplicity for each output. For fixed \(m\) all selected tiles are at a bounded distance from zero, so these sums can be taken finite. The binomial ratio is bounded by \(((am+h)/(\lfloor\beta m/2\rfloor-h+1))^h\). Taking \(a,\delta\) sufficiently small proves the uniform exponential bound. We compare to \(q_p(m)=e^{-o(m)}\), so conditional on size \(m\) there is with probability tending to one a phase with at least \(am\) occurrences.

For any fixed phase, reveal all states except its centers (never hide zero); then reveal centers of tiles which do not match every other bit of the prescribed pattern. The remaining centers have independent Bernoulli \(p\) states given the reveal, since the decision which to hide depends only on the first-stage noncenter states. Every such hidden center, if open, is a leaf on its sole open neighbor. Taking them all closed gives a visible root cluster of size \(V_0\); opening leaves changes no other memberships or connections. Let \(s\) be the number of its hidden leaf portals. It is finite almost surely and measurable after the reveal, and \(V=V_0+B\) with \(B\) conditionally binomial \(\operatorname{Bin}(s,p)\). In particular if a phase has \(am\) prescribed occurrences and \(V=m\), then \(s\ge am\). For fixed \(\epsilon>0\), the unconditional probability that \(s\ge am\) but \(|B-ps|>\epsilon s\) in any phase is at most \(2F e^{-2\epsilon^2am}\), by the conditional Hoeffding bound. Thus, conditional on \(V=m\), with probability \(1-o(1)\) some phase satisfies both \(s\ge am\) and \(|B-ps|\le\epsilon s\).

Fix a positive integer \(j\). For small enough fixed \(\epsilon=\epsilon(j)>0\) and large \(m\), whenever \(s\ge am\) and \(|b-ps|\le\epsilon s\),
\[
 \frac{\mathbb P(\operatorname{Bin}(s,p)=b+j)}
      {\mathbb P(\operatorname{Bin}(s,p)=b)}
 =\prod_{\ell=1}^{j}\frac{p(s-b-\ell+1)}{(1-p)(b+\ell)}
 \ge \tfrac12 .
\]
The bound is uniform for \(p\) near \(1/2\) by taking each factor at least \(1-1/(4j)\), which also ensures \(b+j\le s\). In each phase integrate this inequality at \(b=m-V_0\) over the good visible states for that phase. Sum over the \(F\) phases and use the good-phase conditional probability just proved to obtain \(Fq_p(m+j)\ge\tfrac12(1-o(1))q_p(m)\). The positive lower factor \(1/(4F)\) is independent of \(j\) (the convergence need not be uniform in \(j\)). Summing any fixed number of terms \(q_p(m+j)/(m+j)\) in \(\nu_p(m)\), and then increasing that fixed number, proves (4).

## 5. Finish

For fixed \(z\) let \(m_N(z)\) be the least integer \(m\) with \(N^2\nu_p(m)\le e^{-z}\). It exists (\(\nu_p(m)\le1/m\)), and tends to infinity since every fixed mass has positive finite-energy probability uniformly in \(p\) near \(1/2\). By (4) the ratio of the two consecutive tails at this crossing tends to one, so \(N^2\nu_p(m_N(z))\to e^{-z}\). Therefore the full-anchor mean measures for the marks in §1 converge on location rectangles and on mark intervals/half-lines with finite lower endpoint to \(dx\,e^{-z}dz\). This is plain Riemann summation in the site coordinate, since the mass-specific anchor frequency is independent of the site. Apply §3 to all nonnegative continuous compactly supported tests and use the boundary comparison of §2. Absence of all points with mark at least \(z\) gives (1) directly. Neither this step nor (4) supplies an affine expansion of \(-\log\nu_p(m)\) in a moving window about \(m_N(0)\).
