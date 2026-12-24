# A diagonal Ramsey bound for wheels with even rim

Research draft. Write $W_{2n}=K_1+C_{2n}$, of order $2n+1$.

**Proposed theorem.** As $n\to\infty$,
$$
 R(W_{2n},W_{2n})\le (6+o(1))n.
$$

The diagonal wheel problem has been studied since the 1980s for small wheels. The [2019 preprint, immediately before Theorem 6](https://arxiv.org/abs/1905.12414v1), explicitly raises the general diagonal problem. It indexes a wheel by its total order, so its odd-order case corresponds to our even rim. For general even rims, [Mao, Wang, Magnant and Schiermeyer (2022)](https://doi.org/10.1007/s00373-021-02406-6) gave a linear bound. The previous upper bound located is $8n+664$ in [DeBiasio–Wimbish, Theorem 1.1](https://arxiv.org/abs/2604.11937) and [Zhang–Chen, Theorem 4](https://arxiv.org/abs/2604.13850). The former also give a lower bound of $5n-O(1)$. We make no claim of determining the leading constant. All proof ingredients are classical.

## 1. An oversized neighborhood splits

We measure sizes in units of $n$, writing $|U|=\#U/n$ and also normalizing degrees by $n$. An almost complete color between two sets means that there are $o(n^2)$ exceptions. All assertions concern sequences, passing to subsequences if necessary. A positive margin means a fixed positive amount independent of $n$.

**Splitting lemma.** Let $A$ have bounded size in these units and $|A|\ge 3+\eta$ for a fixed $\eta>0$. Suppose there is no red $C_{2n}$ and no blue $W_{2n}$ on $A$. Then $A$ splits into $X,Y$ of sizes at most $2+o(1)$ each, with almost complete blue across.

We use the following observation. Suppose disjoint sets are partitioned into parts with almost complete blue across distinct parts, meaning a total $o(n^2)$ errors. If one part, or a further hub set almost completely blue to the union, has size bounded below by a positive constant, use it for the hub. On the other parts we get a blue wheel provided their total size exceeds 2 by a positive margin and their total outside the largest exceeds 1 by a positive margin. Indeed, discard $o(n)$ vertices to make all cross errors per vertex $o(n)$, choose a hub and keep just its blue neighbors. If the second largest part exceeds 1 by a positive margin, take $n$ vertices in each of the two largest parts and apply the bipartite Hamilton theorem of Moon and Moser. Otherwise, along a subsequence where the limiting second size is at most 1, cap every part at $1-\gamma$ for sufficiently small fixed $\gamma>0$. The total remains greater than 2 by the two margin assumptions (only boundedly many parts need trimming). Choose any $2n$ vertices in the capped parts and apply Dirac's theorem. The same proof gives a blue wheel on any almost blue clique of size greater than 2 by a positive margin.

Apply the ordinary regularity lemma to red on $A$, using regularity parameter $\epsilon$, density threshold $d=\sqrt\epsilon$ and a lower bound $1/\epsilon$ on the number of clusters. Let $R$ be the graph of regular pairs of density at least $d$. Give clusters their actual normalized weights, all equal to $w$. Choose $\epsilon\to0$ sufficiently slowly by diagonalization. Then $w=o(1)$, uncovered size is $o(1)$ and across all nonedges of $R$ the total red edge count is $o(n^2)$, even including the cluster interiors.

Every component of $R$ has a matching covering at most $2+o(1)$ in normalized weight, meaning its **maximum** matching does. This is the usual connected matching argument of Łuczak. For precision, for fixed $\epsilon$ and fixed bound on the number of clusters, take an even closed walk in the component traversing every matching edge, marking one occurrence of each. One can use a walk and its reverse and pad with backtracks. Realize it as a red cycle with one fresh vertex per position, typical toward both adjacent clusters (degree at least $dL/2$, for cluster size $L=wn$). Choose the start, then greedily embed until three edges remain. The two remaining intermediate clusters have available sets of size at least $dL/2-2\epsilon L-O_\epsilon(1)$, joined by regularity. Positions in repeated clusters use distinct vertices.

Replace a marked edge $xy$ across $U,V$ by a path of length $2r+1$ for any $1\le r\le\lfloor (1-10\sqrt{\epsilon})L\rfloor$, using $r$ fresh vertices on each side. Reserve $\lfloor dL/4\rfloor$ unused neighbors of $y$ in $U$. Starting at $x$, take $2r-2$ steps avoiding the reserve and used vertices, each time choosing a neighbor typical toward the unused opposite set. This works since that set has size at least $8\sqrt\epsilon L$, so the preceding typical choice guarantees more than $\epsilon L$ available neighbors while at most $\epsilon L$ fail typicality. From the current end in $U$, regularity joins its unused neighbors in $V$ to the reserve, giving the last three steps. Different marked pairs are disjoint. Since all intermediate integer sums of the $r$'s are available, a matching covering more than $2$ by a fixed margin yields the forbidden $C_{2n}$ for sufficiently small $\epsilon$ and sufficiently large $n$. For the diagonal choice let each fixed parameter run only at orders large enough that all walk costs are negligible compared to $L$.

Suppose some component $C$ has weight $c\ge2+\xi$ for fixed $\xi>0$. By Tutte–Berge, deleting a set $S$ of clusters of weight $s$ from $C$ leaves at least
$$
 (c-2+s-o(1))/w
$$
odd components. In particular $s\le 1+o(1)$. All but $O(1/\sqrt w)$ of these have weight at most $\sqrt w$. These small components together have weight at least $c-2+s-o(1)$, hence at least $\xi/2$. Group enough of them to give a hub set of small fixed weight $\tau+o(1)$, where $0<\tau<\min(\xi,\eta)/10$. Take the remaining components of $C-S$ and the other original components as rim parts. They have total weight at least $3+\eta-s-\tau-o(1)$. After excluding any one part inside $C$ the weight left is at least
$$
 |A|-c+c-2+s-\tau-o(1)\ge1+\eta-\tau-o(1),
$$
using the small components, whose individual sizes vanish. After excluding an exterior part it is at least $c-s-\tau-o(1)>1+\xi/2$. The observation gives a blue wheel. Thus all components have size at most $2+o(1)$.

Take the largest component for $X$ and the rest for $Y$. If the largest has vanishing size, all of $A$ is almost a blue clique, impossible. If the second largest exceeds 1 by a positive margin, all other components together have vanishing size by the observation with those others as hub set. Otherwise, when the limiting second size is at most 1, $Y$ cannot exceed 2 by a positive margin, by using $X$ for the hub. Put the negligible uncovered vertices anywhere. This proves the lemma, uniformly for all eligible $A$ by taking a worst sequence.

## 2. Heavy vertices and monochromatic triangles

Suppose now that a coloring on $Nn$ vertices avoids both wheels, where $N$ tends to a fixed value strictly between 6 and 7 (enough by monotonicity). Fix $\delta>0$ with $N>6+10\delta$. Call a vertex red-large if its red degree exceeds $3+\delta$, and define blue-large symmetrically. Call it red-only if it is not blue-large, and blue-only if it is not red-large. A red-only vertex has red degree at least $N-3-\delta-o(1)$.

For every red-large vertex $v$ apply the splitting lemma in its red neighborhood, giving two red-neighborhood parts, each of size at most $2+o(1)$ and at least $1+\delta-o(1)$, almost blue across. Use analogous splits at blue-large vertices. All error estimates are uniform. In any split, call vertices with more than $o(n)$ wrong cross edges exceptional, choosing the threshold so there are uniformly $o(n)$ exceptional vertices (for example take the square root of the uniform cross-error fraction plus $1/n$ as normalized threshold).

There are $o(n^4)$ red four-cliques consisting of red-only vertices. To see this, discard tuples in which at a vertex the other three do not all lie in the same part of its red split, or one of them is exceptional there. Such failures occur on only $o(n^4)$ red cliques since a separated pair would use a wrong cross edge. At each clique vertex the opposite part has size at least $N-5-\delta-o(1)$, and all but $o(n)$ of its members are red-adjacent to just that clique vertex among the four. The four exclusive sets are disjoint. Counting the sum of red degrees at the clique gives
$$
 4(N-3-\delta)\le 4N-12(N-5-\delta)+o(1),
$$
contradicting the choice of $\delta$.

Likewise for all but $o(n^3)$ red triangles of red-only vertices, each vertex has an exclusive red set of size at least $N-5-\delta-o(1)$. If $p$ denotes the common red neighborhood size of the three, degree summation gives
$$
 3(N-3-\delta)\le 2N-3(N-5-\delta)+p+o(1).
$$
Hence $p\ge4N-24-6\delta-o(1)$ is bounded away from zero. By the four-clique bound, all but $o(n^3)$ of these triangles have just $o(n)$ red-only common neighbors, again by averaging. Their common red neighbors therefore include a positive proportion of blue-large vertices.

## 3. Crossing the two splits

For all but $o(n)$ red-only centers $v$, both sides $X,Y$ of the red split contain a positive proportion (in units of $n$) of blue-large vertices. Indeed by averaging we may take $v$ for which only $o(n^2)$ red triangles at $v$ consisting of red-only vertices fail the conclusions of §2. If almost all of $X$ were red-only, $X$ would still contain $\Omega(n^2)$ red edges, since otherwise $X$ and $Y$ give a blue wheel with hub in $X$ and rim alternating between $X$ and $Y$. Select one such edge with red-only endpoints giving a good triangle with $v$, and avoiding the exceptional vertices of $X$. All but $o(n)$ common red neighbors of this triangle must lie in $X$, contradicting §2. The same applies to $Y$. The lower bound on both proportions can be taken uniform over the chosen centers, by applying this argument to a worst sequence.

Consider any red-large center $v$ whose split has this property. Let $U\subseteq X$ and $V\subseteq Y$ be its blue-large vertices, excluding the exceptional vertices at $v$. Both have positive normalized sizes. We show that $U$ is almost completely red to $X$, and $V$ almost completely red to $Y$.

Indeed suppose a vertex $u\in U$ has a positive proportion of blue neighbors in $X$. In the blue split at $u$ almost all $Y$ is present, and almost completely blue to those neighbors in $X$. Two positive-size sets almost completely blue to each other inside a blue split must lie together in one part up to negligible exceptions, since the split has almost complete red across. Thus one part contains almost all of $Y$ and of the blue neighbors of $u$ in $X$. The other part $Q$ has size at least $1+\delta-o(1)$ and is almost completely red to $Y$. The same implication with $X,Y$ exchanged shows that for each $y\in V$,
$$
 d_{\rm blue}(y,Y)\le 2-|X|+o(1),\qquad
 d_{\rm red}(y,Y)\ge |X|+|Y|-2-o(1)>1+\delta/2.
$$
This is uniform by the same subsequence argument, including vertices with negligible internal blue degree. Choose $y\in V$ seeing almost all of $Q$ in red. Its red neighbors in $Q$ and in $Y$ now give a red $C_{2n}$ by the almost complete bipartite argument (their overlap is negligible). This gives a red wheel, a contradiction. Thus $U$ is almost completely red to $X$, and symmetrically $V$ to $Y$.

Neither $U$ nor $V$ can contain a positive proportion of red-large vertices. Otherwise these vertices induce an almost red clique, in which we may select seven constituting a red clique such that at each vertex the other six lie nonexceptionally in one part of its red split. This follows as in §2 by excluding $o(n^7)$ bad tuples. The seven exclusive sets would each have size at least $1+\delta-o(1)$, impossible since $N<7$.

Write $R,B$ for the sets of red-only and blue-only vertices, respectively, and $M$ for the rest. We have proved the following facts.

* $|R|+|B|$ is bounded below by a positive constant. Otherwise, almost all vertices belong to $M$, so any such center has both red-split sides almost entirely in $M$, contradicting the preceding paragraph.
* At all but $o(n)$ centers $v\in R$, each red-split side contains a positive proportion of $B$, and its members of $B$ are almost completely red to their own side. More precisely, apart from $o(n)$ exceptions in each side, each such member misses $o(n)$ red neighbors there. The split contains only $o(n)$ vertices of $M$ in total.
* The color-reversed assertions hold at all but $o(n)$ centers in $B$.

## 4. Incompatible incidences

There are only $o(n^3)$ red triangles within $R$. Otherwise choose a typical center $v\in R$ as above with $\Omega(n^2)$ such triangles. Its split has a side, say $X$, containing $\Omega(n^2)$ red edges $wz$ within $R$. Write $U=X\cap B$ and $V=Y\cap B$, of positive sizes. The color across $U,V$ is almost completely blue, and the color between $V$ and $X$ is almost completely blue. Choose a typical center $q\in V$ with a blue split as above, blue-adjacent to almost all of $X$. Within its blue neighborhood select a red edge $wz$ as above with both ends nonexceptional in the following senses.

* Both $w,z$ see almost all of $U$ in red. This holds for all but $o(n)$ vertices of $X$ by averaging at $v$.
* Both $w,z$ see almost all of their respective sides in the blue split at $q$ in blue. This holds for all but $o(n)$ vertices of $R$ in that neighborhood.
* They lie on different sides of the blue split at $q$. Indeed the preceding property excludes all but $o(n^2)$ possible red edges inside the sides among the indicated vertices.

Almost all of $U$ lies in the blue neighborhood of $q$. Each side of its split contains only $o(n)$ vertices of $U$, since its designated endpoint $w$ or $z$ sees almost all of that side in blue and almost all of $U$ in red. This is impossible. The same argument excludes more than $o(n^3)$ blue triangles within $B$.

Finally put $r=|R|$ and $b=|B|$. By Mantel's bound with vanishing triangle density, red edges within $R$ and blue edges within $B$ number at most $(r^2/4+o(1))n^2$ and $(b^2/4+o(1))n^2$ respectively. This form follows at once by summing $d(x)+d(y)\le \#R+c(x,y)$ over the red edges in $R$ and using Cauchy–Schwarz, where $c$ counts common red neighbors there, and similarly for $B$. Sum the red degrees of $R$ and the blue degrees of $B$. The contributions to $M$ are negligible by §3. Every edge between $R$ and $B$ contributes once. Hence
$$
 (N-3-\delta)(r+b)\le r^2/2+b^2/2+rb+o(1)=(r+b)^2/2+o(1).
$$
Since $r+b$ is bounded below and at most $N$, this contradicts $N>6+10\delta$ and proves the result.

## Scope of the search

The older exact small cases, including the 1980s and 1990s literature, are reviewed in [Li, Kashima and Mao](https://arxiv.org/abs/2605.22116). We do not attribute an asymptotic conjecture to those authors or to the earlier small-case papers. The new bound addresses the general diagonal problem. Searches covered the two comparison indexes, 2026 arXiv math.CO titles, OpenAlex including dissertation queries, DataCite, GitHub README metadata and Zenodo with variants of “diagonal Ramsey”, “Ramsey numbers for wheels”, “wheels” and “DeBiasio”. These gave no matching six-times bound. Some OpenAlex searches were rate limited and this does not certify priority.
