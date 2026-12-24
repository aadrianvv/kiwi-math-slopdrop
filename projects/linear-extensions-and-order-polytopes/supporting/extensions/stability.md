# Stability at every fixed interior density

Use the notation of the [entropy and volume proof](../../p6a-extremal-rates.md). For $0<p<1$ let $v(p)$ be the decreasing list of **positive** masses in its formula (1). Thus all entries are equal, except possibly one smaller entry.

**Proposed stability theorem.** Suppose $G_n$ has $n$ vertices,
$$
 p_n=1-2|E(G_n)|/n^2\le p+o(1),
 \qquad |K(G_n)|^{1/n}\ge e^{-h(p)}-o(1).
$$
Then $p_n\to p$ and $o(n^2)$ edge edits suffice to reach a complete multipartite graph with part proportions $v(p)+o(1)$. The same implication holds with $S$ in place of $K$. At the lower volume extreme with edge density tending to $\delta\in(0,1)$, attaining the rate $e^{h(\delta)}$ for the $n$th root of $n!$ times either volume forces a disjoint union of cliques with proportions $v(\delta)$ up to $o(n^2)$ edits.

In the poset problem any sequence attaining the upper rate under the prescribed inequality on comparable pairs is within $o(n^2)$ pair changes of successive antichain layers of proportions $v(1-\delta)$. At the lower rate one obtains disjoint chains of proportions $v(\delta)$. This is a necessity statement. Arbitrarily changing $o(n^2)$ pairs need not preserve an exponential rate.

## 1. Rigidity in the scalar inequalities

For iid $X,Y$ in $(0,1]$ with finite $\mathbf E h(X)$, inequality (2) of the entropy proof holds, with equality only if $X$ is constant. Indeed for general laws approximate $X$ from above by rounding up on a dyadic mesh and use monotone convergence. For a law on exactly two points the derivative test in that proof is strict on each open branch because (3) is strict for $y>x$ there. For a law supported on at least three points choose three disjoint measurable sets of positive probability on which to perturb the density relative to the given law by small constants, keeping total mass and $\mathbf E h(X)$ fixed. Two opposite nonzero perturbations give distinct probability laws having the original one as their average. The integral of one minus the squared distribution function is strictly concave under this averaging, since different distribution functions differ on an interval of positive length. Thus $\mathbf E\max(X,Y)$ is strictly larger than the smaller of the two perturbed values. Strict decrease of $h$ proves the assertion.

Also, if a sequence of finite probability vectors has collision probability tending to $p$ and entropy tending to $h(p)$, the vectors sorted in decreasing order converge in $\ell^1$ to $v(p)$ padded by zeros. Indeed bounded entropy forces mass past entry $k$ to be $O(1/\log k)$ since each such entry is at most $1/k$. Pass to any coordinatewise convergent subsequence. Its limit has mass one, collision $p$ and entropy at most $h(p)$ by lower semicontinuity. The bound by $h$ holds also for countable lists, by merging the tail into one entry and using continuity of $h$. An infinite list cannot attain equality. Otherwise every variation of any finite subset preserving its sum and sum of squares could not lower entropy. Three distinct positive entries would contradict the multiplier equation in the proof of (1). Infinitely many positive entries summing to one necessarily include three distinct values. Thus the finite equality description applies, proving convergence.

## 2. Stability for the product bound

First assume $p_n\le p+o(1)$ and that the maximizing point $x\in K(G_n)$ satisfies
$$
 -n^{-1}\sum_i\log x_i\le h(p)+o(1).
$$
Let $A,B$ be independent tight cliques sampled as in the entropy proof. Call two vertices compatible if they are equal or nonadjacent. Write $w(A,B)$ for the sum of $x_i x_j$ over compatible pairs in $A\times B$ and $H_A$ for the entropy of the vector $(x_i:i\in A)$. Recall
$$
 \mathbf E H_A\ge\mathbf E h(c_A)\ge h(\mathbf E\max(c_A,c_B))
 \ge h(p_n),\qquad \mathbf E w(A,B)=p_n.
$$
It follows that $p_n\to p$ and all the gaps tend to zero. In fact $c_A\to p$ in probability. For any subsequential distributional limit $X$ of $c_A$, lower semicontinuity with $h(0)=\infty$ gives $\mathbf E h(X)\le h(p)$. For an independent copy $Y$, bounded continuity gives $\mathbf E\max(X,Y)=p$. By §1 we must have $X=p$ almost surely.

Thus $H_A\to h(p)$ in probability by the vanishing nonnegative first gap. Put $k=|v(p)|$. With probability tending to one the $k$ largest entries of $A$ are within $o(1)$ of the entries of $v(p)$, with total remaining mass $o(1)$, by §1. Call those $k$ vertices the large entries. For a pair of cliques also $w(A,B)-c_A$ and $w(A,B)-c_B$ tend to zero in probability, since they are nonnegative with means tending to zero. All these conditions may be imposed with a common deterministic tolerance tending to zero sufficiently slowly.

We claim compatibility between the large entries of such a pair is a perfect matching of equal limiting masses. Indeed each row $i$ has compatible mass at least $x_i$ by the clique inequalities, and the sum of the excesses weighted by $x_i$ is $w(A,B)-c_A$. Each large row therefore has compatible mass $x_i+o(1)$, and likewise for columns. Pass to a subsequence with the binary compatibility matrix on the large entries fixed. In the limit each row and column has compatible mass exactly its own mass. If there is a smaller entry, it must match just the smaller entry on the other side, using up that column. The remaining equal masses must then match one to one. This proves the claim by finiteness of the matrices.

For three independent cliques the three matchings are consistent with probability tending to one. In fact suppose $i\in A$ and $j\in B$ match the same large entry $z$ in a third clique $C$. If $i,j$ were adjacent, together with all large entries of $C$ except $z$ they would form a clique of mass
$$
 x_i+x_j+1-x_z-o(1)>1.
$$
The entries used are distinct by the matching property. This contradicts feasibility of $x$, so $i,j$ match.

Choose a fixed reference clique $C$ for which the conditional probability of these good events for $A,B,C$ tends to one, by averaging. Assign each vertex to the unique large entry of $C$ with which it is compatible, using any default assignment if this is undefined. Draw a vertex of $A$ with probabilities $x_i$ and independently a vertex of $B$ in the same way. These vertices are independent uniform vertices of $G_n$, since the clique marginals are $1/(nx_i)$. With probability $1-o(1)$ they are large entries, and their compatibility is precisely equality of assigned parts. Also each part has probability its corresponding mass in $v(p)$ up to $o(1)$, by the matching with $A$. This proves the required edit and proportion estimates for the product bound.

## 3. Transfer from volume

Use the box cover in the proof of (4), taking $m\to\infty$ and $\tau\to0$ sufficiently slowly with $n$. More explicitly, for each fixed $m$ take $\tau=1/m$ and wait until the log number of boxes divided by $n$ and the uniform probability of failure of sample feasibility are each at most $1/m$, with $n\ge m^3$. For the largest box the normalized log of its volume is at least $-h(p)-o(1)$ by hypothesis. Thus on a uniform induced $m$-vertex graph $H$ the nonnegative random variable
$$
 T=-m^{-1}\sum_{i\in V(H)}\log((a_i+\tau/m)/(1+\tau))
$$
has mean at most $h(p)+o(1)$. With high probability the vector is feasible and $1-2|E(H)|/m^2\le p+o(1)$ by sampling concentration. Hence $T\ge h(p)-o(1)$ with high probability. Nonnegativity and the mean bound give $T\to h(p)$ in probability. By §2, with probability tending to one $H$ is within $o(m^2)$ edits of the stated multipartite pattern with proportions $v(p)+o(1)$. Otherwise pass to a deterministic sequence of offending samples satisfying the product hypotheses.

Here are details of passing back to $G_n$. In its complement the density of induced three-vertex paths tends to zero, since its expectation on uniform samples is unchanged and on those samples the complement is close to disjoint cliques. Also the law of the normalized degree in the complement at a uniform vertex converges to the law assigning each value $v_i(p)$ weight $v_i(p)$, adding weights for equal entries. Indeed sample a vertex first and then the rest of $H$. Its normalized sample degree differs from its full normalized degree by $o(1)$ in probability by hypergeometric variance. The sample degree law has the asserted limit since $o(m^2)$ edits change the mean absolute normalized degree by $o(1)$.

For completeness a graph with $o(n^3)$ induced three-vertex paths can be edited to a disjoint union of cliques at cost $o(n^2)$. Remove $o(n)$ vertices that occur in more than $\epsilon n^2$ such paths, choosing $\epsilon\downarrow0$ sufficiently slowly. In the remaining graph while some vertex has degree at least $\sqrt\epsilon n$, take its closed neighborhood as one clique and remove it. Filling its missing edges and deleting edges from it to the remainder costs at most $\epsilon n^2$, since each change witnesses a distinct induced path containing the chosen vertex. There are at most $1/\sqrt\epsilon$ steps. Delete the remaining edges and isolate the initially removed vertices. This proves the edit estimate. The limiting degree law now forces the claimed part sizes. Indeed vertices in cliques of size below half the smallest limiting proportion times $n$ have total mass $o(1)$, and the remaining bounded number of clique sizes and their multiplicities are determined in the limit by the degree law. Absorb the $o(n)$ exceptional vertices arbitrarily.

Finally the lower rate transfers by polarity as in (5), which forces the upper rate on the complement, also under a one-sided density hypothesis. If a poset is close in comparability graph to disjoint cliques, orient each clique according to a fixed linear extension to obtain the chain statement. For the upper rate, take two independent uniform vertices from each of two distinct parts. With probability $1-o(1)$ each within-part pair is incomparable and all cross pairs are comparable. Transitivity forces a common orientation across those pairs. Thus two independent cross pairs agree in direction with probability $1-o(1)$, so one direction occurs on all but $o(n^2)$ pairs. The majority directions between the bounded number of parts form a total order, as seen by choosing one typical representative of each part simultaneously. This proves the ordered-layer statement.

## The finite Lean proof

The checked [graph theorem](../../../../formalization/KiwiLean/P6a/PolytopeStability.lean)
and [poset theorem](../../../../formalization/KiwiLean/P6a/PosetStability.lean)
give a common density and rate tolerance and a size threshold for every
requested error $\epsilon>0$. Each part proportion is within $\epsilon$
of its target, and at most $\epsilon n^2$ **ordered** pairs disagree.
One may take any optimal mass vector with positive entries.

The formal proof avoids passing to a limit of distributions of cliques.
Let $d_i$ be the fraction of vertices compatible with $i$, and let $x$
be the positive optimal vector. For an edge $ij$, the mass in a tight
clique compatible with at least one of $i,j$ is at least $x_i+x_j$.
Indeed the other vertices of that clique extend the edge to a clique.
Averaging gives the following [bound on induced paths](../../../../formalization/KiwiLean/P6a/PathDefect.lean)
in the complement, counting both orders of the endpoints.
$$
 \frac{\#\text{paths}}{n^3}\le
 \frac2n\sum_i(d_i-x_i).
$$
The [finite mixture estimate](../../../../formalization/KiwiLean/P6a/MixtureStability.lean)
makes the right side small near equality.

Two statistics pass through the box and sample argument. These are the
path density and the regularized mean $-n^{-1}\sum_i\log(d_i+\tau)$
for fixed $\tau>0$. Removing paths gives a first partition, possibly
with many tiny parts. The [mass stability lemma](../../../../formalization/KiwiLean/P6a/MassStability.lean)
groups those parts into the required proportions. The increase in the sum
of squared proportions counts exactly the extra ordered pairs changed by
merging, as a fraction of $n^2$. Finally [transitivity](../../../../formalization/KiwiLean/P6a/Orientation.lean)
controls the orientations of the layers.
