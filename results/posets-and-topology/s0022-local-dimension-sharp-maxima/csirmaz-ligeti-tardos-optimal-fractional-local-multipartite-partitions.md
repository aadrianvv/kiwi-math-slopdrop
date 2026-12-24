# Sharp fractional Erdős–Pyber constants, and fractional local dimension

**Research draft, 19 December 2026.** A fractional edge partition gives positive weights to allowed complete multipartite subhypergraphs so that each original edge has total weight exactly one. A cover only requires weight at least one. A vertex's load is the sum of weights of pieces using the vertex. Pieces are subgraphs, not necessarily induced. For every fixed \(D\ge2\), the maximum over \(n\)-vertex \(D\)-uniform hypergraphs of the minimum maximal load of a fractional partition into complete \(D\)-partite pieces is
\[
 (1+o(1))\frac{n^{D-1}}{eD!\ln n}.
\]
It is unchanged to leading order for covers allowing arbitrary numbers of parts. The partition can use pieces with \(D-2\) singleton classes. In particular for ordinary graphs the optimal constant is \(1/(2e)\) in natural logarithms. We also obtain the sharp worst-case height-two fractional local dimension \((1+o(1))n/(4e\ln n)\); a companion gives the same sharp constant for [unrestricted posets](smith-trotter-fractional-local-dimension-sharp-all-posets.md).

**Original scope and priority.** [Csirmaz–Ligeti–Tardos, Graphs and Combinatorics (2015), Theorems 2–3 and 6–7](https://arxiv.org/abs/1311.5027) gave fractional partition upper constant \(\ln 2/D!\) and random fractional cover lower constant \(1/(eD!)\) in natural logarithms, leaving the leading factor \(e\ln 2\). Their random lower-bound and link-lifting mechanisms are credited below. Their Theorem 4 already uses sampled sources, common neighbors and target thinning for dense graphs. The new ingredient is varying the sample size with the target degree, keeping exact fractional edge weights and sharpening the worst-case constant. [Smith–Trotter, *Fractional Local Dimension*, §6](https://trotter.math.gatech.edu/papers/155-Fractional_local_dimension.pdf#page=21) explicitly conjecture the unrestricted order of growth, not a sharp constant. The conjectured order is already implicit in [Kim–Martin–Masařík–Shull–Smith–Uzzell–Wang, Proposition 13 and its proof](https://arxiv.org/pdf/1803.08641#page=4): their pointwise density bound on every reversal subgraph gives the same weighted lower bound, while the ordinary local-dimension upper implies the fractional upper of the same order. Targeted searches for later Smith–Trotter results, fractional local biclique covers/partitions, and later work citing the Csirmaz–Ligeti–Tardos constant did not locate either matching sharp upper constant. This note does not treat unweighted edge partitions.

## 1. Exact directed accounting with degree-dependent sampling

Let \(U\) be a source set of size \(N\) and provide each target \(b\in V\) with an eligible subset \(N(b)\subseteq U\) of size \(d_b\). For a bipartite graph these are the two parts. For an ordinary graph we may use \(U=V\) and ordinary neighborhoods, in which case every sampled rectangle below is a biclique with disjoint sides, because no vertex is its own neighbor.

Take \(N\) large, write \(L=\ln N,\ W=L-10\ln L,\ K=\lfloor L^2\rfloor\), and ignore targets of degree zero. Put
\[
 k(b)=\min\left(K,\ \max\left(1,\left\lfloor\frac{W}{\ln(N/d_b)}\right\rfloor\right)\right),
\]
with value \(K\) for \(d_b=N\). Group the targets by this integer. A nonempty group with value \(k\) has minimum degree \(d_k\). If \(k\ge2\), then \(d_k\ge N\exp(-W/2)\ge\sqrt N\) and \((N/d_k)^k\le e^W=N/L^{10}\), including the exact \(d_k=N\) case. In particular all degrees in the group are at least \(k\). The \(k=1\) group has degrees at least one.

For each group choose \(X\) uniformly from the \(k\)-subsets of \(U\). A target \(b\) in the group is eligible for the other side \(Y\) precisely if \(X\subseteq N(b)\), and is then included with probability
\[
 \theta_b=\binom{d_k-1}{k-1}\big/\binom{d_b-1}{k-1}
\]
(independent choices are sufficient). For a given directed eligible edge \(x\to b\), the probability \(x\in X,\ b\in Y\) is exactly
\[
 p_k=\frac{\binom{d_b-1}{k-1}}{\binom Nk}\,\theta_b
     =\frac{\binom{d_k-1}{k-1}}{\binom Nk}.
\]
Give each resulting rectangle its probability divided by \(p_k\). Empty rectangles may be dropped and coincident pieces added. This partitions each directed edge with total weight one. Its target-side load at \(b\) is at most \(\Pr(b\in Y)/p_k=d_b/k\), an exact identity before deleting empty rectangles. The source-side load of each group is at most
\[
 \frac{k/N}{p_k}=\prod_{i=1}^{k-1}\frac{N-i}{d_k-i}.
\]
For \(k=1\) this is 1. For all other groups it is at most \((N/d_k)^{k-1}\exp(O(K^2/\sqrt N))\le(1+o(1))N/L^{10}\), uniformly. Summing at most \(K\) groups gives total source-side load \(O(1+N/L^8)=o(N/L)\). Also the total rectangle weight is \(O(N+N^2/L^8)\): multiply each displayed source-side bound by \(N/k\) before summing.

Set \(q_b=d_b/N\). If \(q_b\le L^{-2}\) or \(k(b)=K\), then \(d_b/k(b)=o(N/L)\). Otherwise \(W/\ln(1/q_b)\ge W/(2\ln L)\to\infty\), so rounding changes its reciprocal by a uniform relative \(o(1)\). Hence
\[
 \frac{d_b}{k(b)}\le \frac{N}{L}\big(q_b\ln(1/q_b)+o(1)\big)
 \le (1+o(1))\frac{N}{eL}.
\]
We use the first inequality when \(q_b\) remains uniformly near a fixed \(q\in(0,1)\). These estimates are uniform in the target set and all eligible sets.

## 2. Arbitrary uniform hypergraphs and the sharp constant

In the graph application \(N=n\), the directed accounting counts each undirected edge twice, one for each orientation, and \(X\) and \(Y\) are disjoint in every piece. Multiply all weights by \(1/2\): this is a genuine fractional biclique partition with maximal load at most \((1+o(1))n/(2e\ln n)\) and total weight \(O(n+n^2/(\ln n)^8)\).

For fixed \(D\ge3\), apply this graph partition to each link graph \(G_S\) on the complement of a \((D-2)\)-set \(S\): \(xy\) is a link edge exactly when \(S\cup\{x,y\}\) is a hyperedge. Adjoin the vertices of \(S\) as individual singleton classes to each biclique and divide its weight by \(\binom D2\). Every hyperedge contributes through precisely its \(\binom D2\) choices of \(S\), each with undivided total weight one, so the resulting partition is exact. For a fixed vertex \(v\), the contribution from sets \(S\) not containing \(v\) is at most
\[
 \binom{n-1}{D-2}\binom D2^{-1}(1+o(1))\frac{n}{2e\ln n}
 =(1+o(1))\frac{n^{D-1}}{eD!\ln n}.
\]
For \(S\) containing \(v\), use the link's total partition weight, not its individual vertex bound. There are \(\binom{n-1}{D-3}\) such \(S\), and the bound above makes their contribution \(o(n^{D-1}/\ln n)\).

For completeness the matching random lower is the argument of Csirmaz–Ligeti–Tardos, Theorem 7. In the independent \(D\)-uniform random hypergraph of fixed edge probability \(q\), every complete multipartite subhypergraph satisfies \(|E|/|V|\le(1+\varepsilon_n)\ln n/\ln(1/q)\) with high probability, for \(\varepsilon_n=1/\sqrt{\ln n}\). Indeed on \(s\) selected vertices there are at most \(s!\) set partitions (encode blocks by disjoint increasing cycles), thus at most \(n^s\) candidate pieces. A candidate with the stated density exceeded has probability at most \(n^{-(1+\varepsilon_n)s}\) of occurring. Sum \(n^{-\varepsilon_n s}\) over all \(s\ge1\). If a weighted cover has maximal vertex load \(B\), summing densities multiplied by weights gives \((q+o(1))\binom nD\le (1+o(1))\ln n\,nB/\ln(1/q)\). Taking \(q=1/e\) proves the asserted lower, even for covers allowing any number of parts.

## 3. Sharp height-two fractional local dimension and the unrestricted order

Let \(P\) be a poset of height at most two with its points written as two antichain levels \(A,B\), sizes \(a,b\), all strict comparisons directed from \(A\) to \(B\). Place isolated elements arbitrarily. The eligible graph is the cross-incomparability graph. A rectangle consisting of incomparable cross pairs gives a partial linear extension with its \(B\)-vertices first and its \(A\)-vertices last. Each covered edge is thus reversed. Run §1 with source \(A\), then separately with source \(B\), using in both cases this same reversal orientation. Each run covers all cross reversals with total weight one. Add two full linear extensions with the \(A\)-level before \(B\), and opposite orders within each level, to cover every comparable pair and both remaining orientations of incomparables at additional load 2.

Let \(n=a+b\). If the smaller side has size at most \(\sqrt n\), one reversed star per point on that side gives load at most \(\sqrt n+2=o(n/\ln n)\). Otherwise put \(f=a/(e\ln a),g=b/(e\ln b)\). Mix the two rectangle coverings with weights \(\lambda=g/(f+g)\) on the \(A\)-source run and \(1-\lambda\) on the \(B\)-source run. The maximal load is at most \((1+o(1))fg/(f+g)+o(n/\ln n)\), since the respective large loads are at most \((1+o(1))f\) on \(B\) and \((1+o(1))g\) on \(A\), and the source loads are lower-order uniformly. If the smaller side is at most \(n/\ln n\), this harmonic value is \(O(n/(\ln n)^2)\) because its logarithm is at least \(\tfrac12\ln n\). Otherwise both logarithms are \((1+o(1))\ln n\), and \(fg/(f+g)=(1+o(1))ab/(en\ln n)\le(1+o(1))n/(4e\ln n)\).

For the lower bound assume \(a=b=n/2\) and declare cross incomparabilities independently with fixed probability \(q\in(0,1)\). The number of ordered lists of \(s\) distinct points is at most \(n^s\), regardless of whether a list is a valid partial linear extension. If such a list reverses \(h\) cross pairs (each has a \(B\)-point before an \(A\)-point), all \(h\) distinct pairs must be incomparable; this has probability \(q^h\). The same summable \(n^{-\varepsilon_n s}\) union bound as in §2 shows that simultaneously for every partial linear extension, the number of such reversals per vertex is at most \((1+o(1))\ln n/\ln(1/q)\). The cross reversals required to be covered number \((q+o(1))n^2/4\). Summing over the weighted partial extensions now gives, with high probability,
\[
 \operatorname{fldim}(P)\ \ge\ (1-o(1))\frac{q\ln(1/q)}{4}\,\frac{n}{\ln n}.
\]
For the matching upper at that \(q\), both groups of degrees divided by their opposite-side size are uniformly \(q+o(1)\) with high probability (Chernoff and a union bound over the vertices). Use the more precise target-degree estimate of §1 and equal mixture. Thus random balanced height-two posets have this exact asymptotic for each fixed \(q\); \(q=1/e\) attains the universal height-two constant. Odd \(n\) may be handled by adding an isolated vertex, by monotonicity.

The weighted lower bound is an immediate application of the earlier density argument cited above; the matching height-two upper here is new. The [companion](smith-trotter-fractional-local-dimension-sharp-all-posets.md) determines the unrestricted leading constant by an ordered-regularity argument.
