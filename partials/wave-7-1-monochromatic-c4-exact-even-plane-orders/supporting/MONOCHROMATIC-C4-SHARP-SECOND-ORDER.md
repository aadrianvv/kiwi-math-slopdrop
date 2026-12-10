# The sharp second-order term for monochromatic four-cycle packing

**Wave 7 #1, proof draft.** For a graph G, let η(G) be its maximum number of edge-disjoint four-cycles. Define the worst total red/blue leave by

```math
M(n)=\max_G \Bigl[\binom{n}{2}-4\bigl(\eta(G)+\eta(\overline{G})\bigr)\Bigr].
```

Then, with an absolute implied constant,

```math
\mathrm{ex}(n,C4) \le M(n) \le \mathrm{ex}(n,C4)+O(n^{6/5}(\log n)^{3/5}).
```

In particular M(n)=(1/2+o(1))n^(3/2), and

```math
\min_G \bigl(\eta(G)+\eta(\overline{G})\bigr) = \frac{n^2}{8} - \frac{n^{3/2}}{8} + o(n^{3/2}).
```

This determines the sharp second-order asymptotic for the unrestricted question. [The question as worded](https://sites.google.com/site/sophiespirkl/open-problems/2020-open-problems-for-the-barbados-graph-theory-workshop) asks for the minimum over n-vertex graphs; the exact finite-n minimum is not determined here.

## Packing by a shared sparse graph of allowed endpoint pairs

**Lemma.** Let G have n vertices, and let X consist of vertices of degree less than d, where 200 log n ≤ d ≤ n. There is a C4 packing of G leaving at most

```math
\mathrm{ex}(|X|,C4) + O(n^2 \log n / d)
```

edges, with an absolute implied constant.

Pack maximally inside X, leaving at most ex(|X|,C4) edges there. For the other edges, direct any edge meeting X towards X; orient all edges in the complement of X independently and uniformly at random. A vertex not in X has degree at least d and its expected outdegree is at least half its degree. Its outdegree stochastically dominates a binomial variable with its full degree as the number of trials and probability 1/2 (the edges to X are forced outward, which can only help). A Chernoff bound and union bound yield an orientation with outdegree at least d/4 at every such vertex. Fix that orientation.

Take a random auxiliary graph R on the n vertices, independent of edge colors and not required to be a subgraph of G. Include each potential unordered endpoint pair with probability p=min(1,128 log n/d). At each vertex v not in X, split its outneighborhood into two equally sized sets of size k (discard one element if odd). Then k=floor(outdegree(v)/2)≥d/9 for d≥72. The edges of R across those sets form an independent-edge bipartite random graph for this fixed v. If p=1 the pair has a perfect matching. Otherwise, a Hall obstruction with a witness S of size x in one side gives a forbidden empty rectangle of size x by k−x+1. If x>(k+1)/2 the opposite side has a Hall witness of size k−x+1 instead. The probability of any obstruction is consequently at most

```math
2 \sum_{1 \le x \le (k+1)/2} \binom{k}{x} \binom{k}{x-1} \exp(-p x(k-x+1)) \\
\le 2 \sum_{x \ge 1} n^{2x} \exp(-p k x/2) \\
= O(n^{-5}).
```

The last estimate uses pk/2≥(64/9)log n. A union bound over v works without independence between different neighborhoods. Also R has O(p n²) edges with probability at least 3/4 by Markov's inequality, so fix one R achieving both conclusions.

At each v choose a perfect matching between its two sets using R. Each matched pair {u,w} gives the wedge u-v-w in G. The wedges over all v are edge-disjoint: every edge is assigned to its unique tail, and each matching uses each outward neighbor at most once. Group wedges by their unordered endpoint pair, and pair them within each group. The two middles are distinct since any tail contributes at most one wedge of a given pair. Neither middle is an endpoint, by absence of loops. Thus two wedges in a group form a genuine simple four-cycle, and all such cycles are edge-disjoint. At most one wedge per edge of R remains (two uncovered edges), plus at most one originally dropped outedge at each vertex. Together with the leave inside X this proves the lemma; the key is that every vertex uses the *same sparse list* of allowed endpoint pairs.

## Apply the lemma to a red/blue complete graph

For d<n/2, let X_R and X_B be the vertices of red and blue degree less than d. They are disjoint for 2(d−1)<n−1. Every pair across these sets is red or blue. If x=|X_R| and y=|X_B|, then xy≤d(x+y): red edges there count against the red degrees in X_R and blue edges against the blue degrees in X_B. Thus min(x,y)≤2d (including the case one set is empty). Apply the lemma in the color with the smaller low-degree set. Its maximum-packing leave is O(d^(3/2)+n² log n/d), using ex(m,C4)=O(m^(3/2)) by the ordinary common-neighbor bound. Pack the other color maximally, leaving at most ex(n,C4).

Take d=ceil(n^(4/5)(log n)^(2/5)). This satisfies the needed range and balances the errors at O(n^(6/5)(log n)^(3/5)). The lower bound M(n)≥ex(n,C4) follows by coloring the edges of an extremal C4-free graph one color, since none of those edges can be packed in that color. The classical asymptotic ex(n,C4)=(1/2+o(1))n^(3/2) now gives the claimed coefficient. The argument does not require the other color's packing to leave only O(n) edges.

## A linear gap from the bare extremal lower bound on infinitely many orders

For any C4-free H used as one color, every vertex of odd degree in the complement must retain at least one uncovered complement edge, because each packed cycle contributes an even incident degree. Hence

```math
M(n) \ge e(H) + \frac{1}{2}\bigl|\{v : \deg_H(v) \equiv n \pmod 2\}\bigr|.
```

Take q an even prime power greater than 13 and n=q²+q+1. The orthogonal polarity graph H has q+1 absolute points of degree q, and q² other points of degree q+1; in projective coordinates over characteristic 2 the absolute points satisfy x+y+z=0 for the dot-product polarity. Deleting its loops therefore gives the stated degrees. It is extremal by [Füredi's exact result](https://doi.org/10.1006/jctb.1996.0052). Here n is odd, so

```math
M(q^2+q+1) \ge \mathrm{ex}(q^2+q+1,C4) + q^2/2.
```

Thus the finite-order discrepancy from the bare extremal number cannot generally be o(n). This parity lower bound does not determine the exact gap.

## Asymptotic extremizers and prior work

An additional necessary condition follows using the earlier density-sensitive exchange bound in MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md. If a sequence attains M(n) to o(n^(3/2)), one color has leave o(n^(3/2)) by the new lemma and the other has normalized leave 2e(H)/n^(3/2)→1. The earlier inequality (2e(H)/n^(3/2))²≤1−p+o(1) thus forces the latter color's host density p→0. Moreover an optimal packing in that sparse color leaves a C4-free graph with (1/2+o(1))n^(3/2) edges. Conversely, if one color contains (as its optimal packing leave) such a nearly extremal C4-free graph, the total leave is automatically asymptotically extremal by this theorem.

The classical C4 extremal asymptotic uses the codegree upper bound and the finite-geometric lower bound (see [Füredi's C4 extremal work](https://doi.org/10.1006/jctb.1996.0052)). Random bipartite matchability and Hall/Chernoff bounds are standard and the bound used here is proved directly. A targeted search distinguished this question from [edges belonging to no monochromatic copy](https://people.math.ethz.ch/~sudakovb/nim-edges.pdf), standard decompositions of complete/uncolored graphs, and vertex-disjoint packings. No matching published statement or sparse shared-pair argument was found in that search; this is not a priority certification or an external correctness review.

**Replay.** Run `python replay_c4_shared_pairs.py`. It checked 1,184 explicit packings, including 830 that formed cycles by paired wedges and 378 with a noncomplete auxiliary graph. It verifies edge-disjointness and exact leave accounting; the proof, not the finite replay, covers simultaneous matchability and the asymptotic estimate.
