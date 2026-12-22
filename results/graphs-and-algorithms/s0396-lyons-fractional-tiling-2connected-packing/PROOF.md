# Fractional tiling can suppress packings of its own tile

For a fixed graph \(K\), let \(p_K(F)\) count the sets of pairwise vertex-disjoint subgraph copies of \(K\) in \(F\), including the empty packing. For every fixed 2-connected graph \(H\) on \(k\ge256\) vertices there is a connected simple graph \(G\) **fractionally tiled by \(H\)** such that
\[
                   p_H(G)^{1/|V(G)|}< p_H(H)^{1/k}=2^{1/k}.
\tag{1}
\]
The designated tiles cover each vertex exactly twice and partition the edge set, and \(k\log p_H(G)/|V(G)|\to0\) uniformly in these tile shapes as \(k\to\infty\). In particular when \(H=C_k\), the host \(G\) is 4-regular.

The literal K=H subquestion was already answered negatively by an [August 17, 2026 ProbXiv construction](https://probxiv.com/problems/comparing-graphs-of-different-sizes-8). This proof instead establishes uniform suppression for every sufficiently large 2-connected tile, with regular host witnesses; it strengthens the negative direction of the final packing question in [Russell Lyons, *Comparing Graphs of Different Sizes*, §5, author PDF p. 16](https://arxiv.org/pdf/1602.06995#page=16) ([2017 publication](https://doi.org/10.1017/S096354831700013X)). It does not answer the ordinary edge-matching question (5.3) when \(K=K_2\) is fixed separately from the tile \(H\).

## 1. A graph encoding independent sets as tile packings

Let \(B\) be a connected simple \(k\)-regular graph of girth greater than \(k\). Construct \(G\) with vertex set \(E(B)\). At each vertex \(v\) of \(B\), cyclically order its \(k\) incident edges, and join the corresponding \(k\) vertices of \(G\) in a cycle \(C(v)\). Distinct \(B\)-edges share at most one \(B\)-endpoint, so every \(G\)-edge has a unique center \(v\) and there are no parallel edges. Each vertex of \(G\) belongs to the two cycles at the endpoints of its \(B\)-edge and has two distinct neighbors in each, so \(G\) is simple and 4-regular. It is connected because the edges of a connected \(B\) can be joined by sequences of incident edges, and each incident-edge set is connected in \(G\). The \(C(v)\) themselves give the claimed fractional vertex tiling and edge decomposition.

There are **no other copies of \(C_k\)**. Indeed, label the edges around any simple \(k\)-cycle in \(G\) by their centers in \(B\). If its centers are not constant, compress consecutive equal labels in the cyclic list. At a switch of center, the shared \(G\)-vertex is the edge of \(B\) joining the two consecutive distinct labels. Since the cycle in \(G\) is simple, the switching vertices are distinct, and yield a closed trail of distinct edges in \(B\), of length at most \(k\). Such a trail contains a cycle, contradicting the girth. So the centers are all the same, and the cycle is exactly \(C(v)\) for some \(v\).

The same construction works for any 2-connected \(k\)-vertex tile \(H\): at each \(B\)-vertex use an arbitrary copy of \(H\) on its incident-edge set, in place of its cyclic ordering. Connectivity, simplicity and the twofold vertex tiling and edge decomposition are unchanged. To see that no \(H\)-copy uses more than one such center, form the graph on its used centers, placing an edge where some shared \(G\)-vertex is incident to used copy-edges at both centers. Each such shared \(G\)-vertex is precisely the corresponding \(B\)-edge. The center graph is connected, since walking along the copy's edges changes centers only at these links. It has at most \(k\) edges, one per vertex of the copy, so the girth of \(B\) makes it a tree. If it has more than one node, a leaf center meets the remaining used edges at just one shared vertex; each side has an edge and hence vertices other than that shared vertex. Its removal disconnects the copy, contrary to 2-connectivity. A copy using one center is exactly that tile, by equality of the numbers of vertices and edges. For a regular tile of degree \(d_H\), this host is \(2d_H\)-regular.

Two designated tiles intersect if and only if their centers are adjacent in \(B\). Therefore the number of \(H\)-packings of \(G\) is exactly the number \(I(B)\) of independent sets of \(B\), and \(|V(G)|=k|V(B)|/2\).

## 2. The high-girth graph can have few independent sets

Fix \(k\ge256\) and put \(\alpha=k^{-1/2}\le1/16\). In the \(k\)-regular pairing model with \(N\) vertices, set \(u=\lceil \alpha N\rceil\). For any particular \(u\)-vertex set, expose pairings from its \(ku\) half-edges one at a time until an internal pair appears. Conditional on the first \(j\) pairings all going outside, the conditional probability of an internal pair on the next step is at least \((ku-j-1)/(kN)\). Hence the probability that the set is independent is at most
\[
           \exp\left(-\frac{ku(ku-1)}{2kN}\right)
              =\exp\left(-\left(\tfrac12+o(1)\right)N\right).
\]
There are at most \(\exp((h(\alpha)+o(1))N)\) candidate sets, where \(h(x)=-x\log x-(1-x)\log(1-x)\). Since \(h(\alpha)\le h(1/16)\le(1+\log16)/16<(\log2)/2<1/2\), with probability tending to one there is no independent set of size \(u\).

The probability of having no cycle of length at most \(k\), including loops and double edges, tends to a strictly positive constant at each fixed \(k\). This is the classical short-cycle enumeration for random regular graphs (see [Wormald, 1981](https://doi.org/10.1016/S0095-8956(81)80022-6)); in the pairing model, the finite vector of counts of lengths \(j=1,\ldots,k\) converges to independent Poisson means \((k-1)^j/(2j)\). For completeness the joint factorial moments count vertex-disjoint marked stub cycles with exactly these limiting factors, since each specified half-edge pairing costs asymptotically \(1/(kN)\); any intersecting collection of distinct cycles has a component with more edges than vertices and contributes \(O(N^{-1})\). This also covers loop and double-edge counts.

Thus for large \(N\) there is a simple \(k\)-regular graph \(B_0\) of girth greater than \(k\) with all independent sets of size at most \(\lfloor\alpha N\rfloor\). In particular
\[
                    I(B_0)\le \sum_{j\le\alpha N}\binom Nj
                         \le e^{h(\alpha)N}.
\]
The last entropy bound follows by weighting the binomial sum with \(\alpha^j(1-\alpha)^{N-j}\), which is at least \(e^{-h(\alpha)N}\) for \(j\le\alpha N\). Independent-set counts multiply over connected components, so at least one component \(B\) satisfies \(I(B)\le e^{h(\alpha)|V(B)|}\); it retains the degree and girth conditions. Apply §1 to this \(B\). Then
\[
    \frac{k}{|V(G)|}\log p_H(G)=
    \frac{2}{|V(B)|}\log I(B)
       \le 2h(k^{-1/2})<\log2 .
\]
This gives (1) and the stronger large-\(k\) assertion.