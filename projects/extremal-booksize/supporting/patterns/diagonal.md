# Reciprocal integers in the booksize problem

In the [entropy formula](../../p7c-entropy.md) put $t_r=\tau(I_r)$ for $r\ge2$ and $a_r=2/(3-t_r)$. Thus $t_2=0$ by taking two independent symbols in opposite orders, and the $t_r$ increase weakly to $s_*$. We claim
$$
 C(s)=1/R(s),\qquad R(s)=\sup(\{1\}\cup\{r\ge2:t_r\le s\}),\quad 1/\infty=0. \tag{1}
$$
In particular the exceptional powers for a universal limit are exactly the distinct $a_r$. The only possible accumulation point is $2/(3-s_*)$. A jump larger than $\delta$ is witnessed by a matching with at most $\lceil 1/\delta\rceil$ edges.

## Extracting a diagonal

Regard $W$ as a bipartite graph and $A$ as marked edges. Pick an inclusion-minimal set $S$ of rows maximizing
$$
      |N_W(S)|-\sum_{i\in S}\big(\deg_W(i)-\deg_A(i)\big).
$$
Deleting any selected row decreases the objective strictly. Its private neighbors, those adjacent to no other selected row, therefore outnumber its unmarked neighbors. Choose one marked private edge per selected row. These edges form an induced matching in $W$.

Adding an unselected row cannot increase the objective. Hence every outside row $i$ has at most $|N_W(i)\cap N_W(S)|$ marked edges. The same holds for selected rows trivially. Summing gives
$$
              b=|A|\le d|N_W(S)|\le d^2|S|.
$$
An induced matching of marked edges of size $r$ restricts the entropy law to a feasible law for $I_r$. Thus for $R(s)$ finite every feasible pattern has $b/d^2\le R(s)$. Taking the diagonal patterns themselves gives (1), including the unbounded case. For $s<0$ use the convention in the main statement.

At $s=t_r$ the left limit is at least $1/(r-1)$ and the value at most $1/r$. Conversely a strict jump has positive left limit $1/k$ with $k$ finite, and then $s=t_{k+1}$. This proves the claims on jumps using Theorem 1 of the entropy formula. The same extraction works unchanged for linear laws. Thus the [subspace theorem](LINEAR.md) gives the entire restricted function
$$
 C_{\rm lin}(s)=\frac{1}{2k}\quad
 \left(\frac{k-1}{2k-1}\le s<\frac{k}{2k+1},\quad k\ge1\right)
$$
and zero from $1/2$ onward.

## Removing the exponent error

If a bipartite graph has $M$ missing pairs and contains a packing of edge-disjoint induced matchings of size $r$ covering $D>0$ edges, then
$$
                         M\ge D^{(1+t_r)/2}.                       \tag{2}
$$
Sample a uniform packed matching in a uniform ordering and call its successive edges $(X_i,Y_i)$. Each aligned pair has entropy $\log D$, each off-diagonal pair has entropy at most $\log M$. Take an independent copy with sides interchanged and concatenate corresponding entries. Both singleton entropies are now at least $\log D$ by subadditivity, each aligned entropy equals $2\log D$, and each off-diagonal entropy is at most $2\log M$. In particular $2\log M\ge\log D$. If $M\ge D$ the result is immediate.

All probabilities are rational. Take a uniform joint type class of length $l$ through multiples of the denominator, as in [§2](../../p7c-entropy.md#2-from-entropy-to-a-packing). Every marginal is uniform on its projected class. For each fixed finite input, its log cardinality is $l$ times the corresponding entropy up to $O(\log l)$. Hash each entry separately to $K=D^l$ bins, using independent uniform labels for each possible projected sequence in each entry.

For any aligned pair, the expected probability that two independent samples agree after hashing is at most
$$
  K^{-2}+K^{-1}\left(\frac1{L_X}+\frac1{L_Y}\right)+\frac1{L_{XY}}
       \le K^{-2}l^{O(1)},
$$
where $L_X,L_Y,L_{XY}$ are the three projected sizes. This follows by conditioning on which entries already agree. Fix the hashes so the sum over all aligned pairs is at most its expectation. Every aligned entropy is at least $2\log K-O(\log l)$ by the collision entropy bound, hence each singleton entropy is $\log K+O(\log l)$. Off-diagonal entropy cannot increase under hashing. Letting $l\to\infty$ at fixed input gives $1+t_r\le 2\log M/\log D$. The type length is internal to the proof, so (2) holds for every finite packing.

## The lower side of every transition

Fix $0<\epsilon<1$. For $f\to\infty$, $f=o(n)$ and any $r\ge2$, possibly varying, we have
$$
 \gamma(n,f)\le B:=n\sqrt{\frac{1-\epsilon}{8(r-1)f}}
 \quad\Longrightarrow\quad
 f\gg_\epsilon n^{2/(3-t_r)}(r-1)^{-(1-t_r)/(3-t_r)}.              \tag{3}
$$
In particular for fixed $r$ and $f=o(n^{a_r})$ we have $\liminf 8f\gamma(n,f)^2/n^2\ge1/(r-1)$ by letting $\epsilon$ decrease to zero. This includes approach from below by arbitrarily slowly diverging factors.

Suppose $\gamma(n,f)\le B$. Use the displayed upper estimate $B$ throughout, even if the actual booksize is much smaller. We have $1\le B=o(n)$. Use the [bipartite core and rectangle assignment](../../p7b-transitions.md#2-assigning-edges-to-rectangles), which need only $B=o(n)$ here. There are $(1+o(1))n^2/4$ distinct assigned edges in at most $(2+o(1))f$ rectangles. Each rectangle has maximum present degree at most $B$, and the core has $O(nf)$ holes.

Fix $\eta>0$ so small that $(1-\epsilon)(1+\eta)^2<1-\epsilon/2$. Sample each core vertex independently with probability $p=\min(1,L/B)$, for a sufficiently large constant $L=L(\epsilon)$. Within each rectangle discard vertices of sampled degree exceeding $(1+\eta)pB$. For $p=1$ there is no degree loss. Otherwise, conditional on sampling an assigned pair, each endpoint's degree is bounded in distribution by one plus a binomial of mean at most $L$. By Chernoff the expected number of surviving assignments is at least $(1-\epsilon/4)p^2 n^2/4$ for large $n$.

In each trimmed rectangle repeatedly extract induced matchings of size $r$ from the remaining assignments, leaving all present edges in place as constraints. The private-neighbor argument ensures that at termination at most $(r-1)(1+\eta)^2p^2B^2$ assignments remain per rectangle. The sum of these remainders is at most $(1-\epsilon/2+o(1))p^2n^2/4$. Each extracted matching is induced in the full sampled core since its endpoints lie in one rectangle. All extracted edges are distinct. Their total number $D'$ therefore satisfies $\mathbf E D'\gg_\epsilon (pn)^2$.

Put $h=(1+t_r)/2$. The total sample size has fourth moment $O((pn)^4)$ since $pn\to\infty$, so $\mathbf E[(D')^2]=O((pn)^4)$. With probability bounded below in terms of $\epsilon$ we have $D'\gg_\epsilon (pn)^2$, by the second moment inequality. Now (2) and the expected sampled hole count give
$$
                p^2nf\gg_\epsilon (pn)^{2h}.
$$
Thus $n/f\ll_\epsilon(pn)^{1-t_r}$. By the choice of sampling rate we have $pn\le Ln/B=O_\epsilon(\sqrt{(r-1)f})$. Substituting and raising to the power $2/(3-t_r)$ proves (3), uniformly since $0\le t_r\le1/2$.

## Scope and credit

The extraction fact alone carries no priority claim. For earlier work see [Faudree, Gyárfás, Schelp and Tuza (1989)](https://doi.org/10.1016/0012-365X(89)90163-5) and [Dębski (2017)](https://doi.org/10.1016/j.disc.2017.02.006) on induced matchings and fractional strong coloring. A recent [Brualdi–Quinn preprint](https://arxiv.org/abs/2611.10883) states the stronger fractional coloring bound, which immediately implies the matching fact by averaging over the marked edges. We use only the direct deletion and addition argument above. The target is the older Erdős–Rothschild problem. Our claims concern the reduction of its limiting constants to the diagonal, the finite entropy bound and the transition estimates. See also the [earlier sources](PRIOR.md) and [additional checks](NOVELTY.md). The numerical values of the unrestricted entropy optimizations in general and the transition profiles are still open here.
