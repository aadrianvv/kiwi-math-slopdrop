# Quadratic bounds for Brouwer’s nonlocal vertex cuts

Proof draft, 18 December 2026. In [“Spectrum and connectivity of graphs,” Problem (5), p. 59](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0896-08.pdf#page=2) (1993 Kyoto talk, published in 1995, repeated in [CWI Quarterly, 1996, p. 38](https://ir.cwi.nl/pub/18277/18277B.pdf#page=2)), Brouwer asks for a superlinear lower bound on the size of a disconnecting vertex set \(S\) in a strongly regular graph of degree \(k\), when \(|S\cap N(x)|\le\alpha k\) for every vertex and fixed \(\alpha<1\).

**Theorem.** No such cut exists when \(\alpha\le1/2\). For each fixed \(1/2<\alpha<1\), every such cut in a connected strongly regular graph of sufficiently large valency has size at least \(c_\alpha k^2\), and examples of size \(O(k^2)\) exist at arbitrarily large valency. The lower bound and nonexistence remain true with the neighborhood condition imposed only on \(x\notin S\). For the original all-vertices condition, if \(1/2<\alpha\le2/3\), the exact minimum over all connected strongly regular graphs of sufficiently large even valency \(k\) is
\[
 u(n-u),\qquad n=k/2+2,\qquad u=\lceil n-\alpha(n-2)\rceil,
\]
and no examples exist at sufficiently large odd valency. In particular this first interval has sharp coefficient \(\alpha(1-\alpha)/4\) in front of \(k^2\).

This is Problem (5), not the earlier and different conjecture (4) about cuts leaving no isolated vertices, which has known counterexamples. See [Cioabă–Kim–Koolen (2012)](https://arxiv.org/abs/1105.0796) and [Cioabă–Koolen–Li (2014)](https://arxiv.org/abs/1311.5634) for that other threshold, also discussed in [Brouwer–Van Maldeghem, §1.1.15](https://homepages.cwi.nl/~aeb/math/srg/rk3/srgw.pdf#page=29). The spectral starting point and cross-pair counting used below are classical; the new step is forcing quadratic size by going from the local retention condition to the fixed-least-eigenvalue structure. A focused search in that literature did not locate this argument or the quadratic conclusion for Problem (5).

## 1. A qualifying cut bounds the least eigenvalue

Write \(\beta=1-\alpha>0\), let \(A,B\) be any nonempty partition of \(V\setminus S\) with no edges between them, and write \(r>s\) for the non-principal adjacency eigenvalues. Each of \(G[A]\) and \(G[B]\) has minimum degree at least \(\beta k\). The mean-zero vector \(\mathbf1_A/|A|-\mathbf1_B/|B|\) has adjacency Rayleigh quotient at least \(\beta k\), since there is no cross term. Thus \(r\ge\beta k>0\). This is also the component interlacing observation in §5 of Brouwer's original paper.

The connected graph is not complete and its nonadjacent-pair intersection number \(\mu\) is positive. For a strongly regular graph the non-principal eigenvalues are roots of \(X^2-(\lambda-\mu)X+\mu-k\), and hence
\[
 r(-s)=k-\mu<k,\qquad -s<1/\beta. \tag{1}
\]
A connected imprimitive strongly regular graph is complete multipartite and has \(r=0\), so is already excluded. If \(r,s\) are irrational, they are conjugate and occur with the same multiplicity, so the trace gives \(\lambda-\mu=r+s=-2k/(v-1)=-1\), since \(0<k<v-1\) and this is an integer. Then \(k=(v-1)/2\), and the parameter equation \(\mu(v-k-1)=k(k-\lambda-1)\) implies \(\mu=k/2\). Thus \(r/k=1/(\sqrt v+1)<1/2\) in this case, and \(-s=(1+\sqrt v)/2\) grows with \(v\). If \(r,s\) are rational, both are integers; \(s\le-2\) because a connected noncomplete graph contains an induced two-edge path, whose least eigenvalue is \(-\sqrt2<-1\), and interlacing applies. In the integral case (1) now gives \(r/k<1/2\) as well. This proves nonexistence for \(\alpha\le1/2\) at every valency.

For fixed \(\alpha\) and sufficiently large \(k\), the irrational case is excluded by (1). Then \(m=-s\) ranges over finitely many integers \(2\le m<1/\beta\). [Neumaier (1979), “Strongly regular graphs with smallest eigenvalue \(-m\)”](https://arnold-neumaier.at/scan/06.pdf) (also [Brouwer–Haemers, Theorem 9.1.9 in the linked draft](https://homepages.cwi.nl/~aeb/math/ipm/ipm.pdf#page=121)) says that for each such \(m\), apart from finitely many graphs, primitive strongly regular graphs with least eigenvalue \(-m\) are block graphs of Steiner \(2\)-designs or of transversal designs. Thus all the graphs under consideration at large enough \(k\) have a system of cliques, called lines, as follows: every vertex lies on exactly \(m\) lines, every line has length \(d=1+k/m\), and every edge is in a unique line. Indeed the line corresponding to a design point is the set of blocks through it; a design block contains \(m\) points, distinct blocks meet in at most one, and replication of a point is constant. The design block size equals the magnitude of the least eigenvalue here: the block adjacency is the point–block incidence Gram matrix minus the block size times the identity, and in the noncomplete Steiner case the number of blocks strictly exceeds the number of points by Fisher's inequality and its equality case. For a transversal design the same eigenvalue follows from its incidence spectrum (Brouwer–Haemers, Theorem 9.1.12). In particular, distinct lines meet at most once.

## 2. Line unions make every cut quadratic

Choose a point of \(A\). Its at least \(\beta k\) neighbors within \(A\) are partitioned by the \(m\) lines through it. One line \(L\) therefore has at least \(1+\beta k/m\) points of \(A\). Choose
\[
 t=\min\bigl\{|A\cap L|,\lfloor k/(2m)\rfloor\bigr\}
\]
such points, and at each choose any incident line other than \(L\), possible since \(m\ge2\). The chosen lines are distinct (otherwise one meets \(L\) twice), and no chosen line can contain a point of \(B\) because it contains a point of \(A\). Hence their union is contained in \(A\cup S\). The lines have length \(d\) and pairwise intersection at most one, so their union has size at least \(td-\binom{t}{2}\ge td/2\). For \(k\ge4m\), one has \(t\ge\beta k/(4m)\) and \(d\ge k/m\). It follows that
\[
 |A|+|S|\ge \frac{\beta k^2}{8m^2}\ge c_0 k^2,\qquad c_0=\beta^3/8.
\]
The same bound holds for \(|B|+|S|\). If \(|S|\ge c_0 k^2/2\) we are done. Otherwise \(a=|A|\) and \(b=|B|\) are both at least \(c_0 k^2/2\). Each of their \(ab\) cross pairs has \(\mu\) common neighbors, all in \(S\). Each vertex of \(S\) accounts for at most \(k^2/4\) cross pairs, since its two degrees into \(A,B\) sum to at most \(k\). Consequently
\[
 |S|k^2/4\ \ge\ \mu ab\ \ge\ c_0^2 k^4/4.
\]
This gives \(c_\alpha=\beta^6/64\) for all sufficiently large \(k\). The cross-pair count is a cruder version of the standard estimate in [Cioabă–Kim–Koolen (2012), Lemma 2.3](https://arxiv.org/pdf/1105.0796#page=4).

## 3. Sharp order for every feasible \(\alpha\)

Use the triangular graph \(T(2n)=L(K_{2n})\), of valency \(k=4n-4\), and divide the underlying \(2n\) points into two \(n\)-sets. Keep the edges internal to each set and let \(S\) be the \(n^2\) crossing edges. This disconnects the line graph. An internal-edge vertex has precisely \(2n\) neighbors in \(S\); a crossing-edge vertex has precisely \(2n-2\). Their ratios to \(k\) are \(n/(2n-2)\) and \(1/2\), so every fixed \(\alpha>1/2\) is allowed for large \(n\). This matches the quadratic order.

## 4. Exact extremum in the first feasible interval

Assume \(1/2<\alpha\le2/3\), so (1) gives \(m<3\). For large \(k\) the only allowable families of §1 are consequently \(T(n)=L(K_n)\) and the square lattice graph \(L(K_{n,n})\) (Steiner and transversal designs of block size two). Both give even valency.

In either line graph a separation of the retained edges into nonempty sides uses disjoint sets of underlying vertices: if they shared an endpoint, there would be a cross edge in the line graph. Assign unused underlying vertices arbitrarily to the two sides and restore all edges of the underlying graph internal to either side. The new cut, consisting of all crossing underlying edges, is a subset of the old cut and still disconnects. The all-vertices neighborhood condition is monotone under reducing the cut. Thus the following underlying bipartition counts suffice.

For \(T(n)\), with sides of size \(u,n-u\), the number of crossing edges is \(u(n-u)\). The maximum number of neighbors in the cut of a retained edge on the first side is \(2(n-u)\) (indeed the same for every edge there), with the analogous count \(2u\) on the other side. A crossing edge has \(n-2=k/2\) neighbors in the cut. Since both sides retain edges, this imposes exactly the two bounds \(u,n-u\le\alpha(n-2)\) and the harmless crossing-edge bound \(1/2\le\alpha\). For large \(n\) the minimum is therefore attained at \(u=\lceil n-\alpha(n-2)\rceil\), with size \((\alpha(1-\alpha)/4)k^2+O_\alpha(k)\).

For \(L(K_{n,n})\), write \(u,v\) for the counts from the two color classes assigned to one side, and \(t=u+v\). Each side must contain an underlying edge. Its retained-edge vertices have respectively \(2n-t\) and \(t\) neighbors in the cut, so \(2n-2\alpha(n-1)\le t\le2\alpha(n-1)\), since \(k=2(n-1)\). The number of removed underlying edges is \(nt-2uv\ge nt-t^2/2\). The bound is concave and takes the same value at the endpoints of the permitted interval; it is therefore at least \(2\alpha(1-\alpha)n^2+O_\alpha(n)=(\alpha(1-\alpha)/2)k^2+O_\alpha(k)\). Any constraints on crossing-edge vertices only increase this lower bound. This is strictly above the triangular value at every sufficiently large even \(k\), proving the claimed exact minimum on the interval.
