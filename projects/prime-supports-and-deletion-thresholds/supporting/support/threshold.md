# The exact scale of departure from the square-root order

Write
$$
 A=\pi(n^{1/3}),\qquad S=\pi(\sqrt n),\qquad t=k-\pi(n)>0.
$$
For $A\le t\le S$ we obtain the absolute bound
$$
 \boxed{\displaystyle
 f(\pi(n)+t,n)\ll S\,\frac A t\log(2+t/A).}                        \tag{1}
$$
Together with the [main construction](../../p16a-prime-supports.md) this gives, along arbitrary sequences,
$$
 f(\pi(n)+t,n)=o(S)
      \quad\Longleftrightarrow\quad t/A\longrightarrow\infty.
$$
In particular every bounded positive multiple of $A$ in excess still gives $f\asymp S$, while every arbitrarily slowly diverging multiple gives a vanishing fraction of $S$.

## A weighted graph lemma

Let a finite multigraph, allowing loops, have minimum degree at least two, excess $m=|E|-|V|$, and no pure cycle components. For integers $1\le a\le m/20$, some subgraph of excess at least $a$ uses at most
$$
                   C a\frac{|E|}{m}\log(2+m/a)
$$
edges, with an absolute constant.

Suppress degree-two vertices, assigning each resulting edge the number of original edges on its path. Split every vertex of degree $d>3$ into a trivalent tree of $d-2$ vertices with the $d$ incident half-edges attached to complete the degrees. The new internal edges have weight zero. These operations preserve excess, and the total weight is $|E|$. The resulting cubic graph has $2m$ vertices and $3m$ edges. A subgraph lifts with at least its excess and at most its weight in original edges. Indeed, merging the copies of a split vertex removes at most as many edges as vertices, since the deleted edges form a forest, and restoring each suppressed path adds equally many vertices and edges.

Consider a nonbacktracking walk of length $d=\lceil\log_2(10m/a)\rceil$ from a uniform vertex of the cubic graph. The three initial directed half-edges are equiprobable, and subsequently each of the two allowed continuations has probability $1/2$. Each step is uniform on directed edges by stationarity. Thus expected total weight is $d|E|/(3m)$. For a budget $B=100d|E|/(3m)$, Markov's inequality twice shows that at least nine tenths of vertices have conditional probability at least $9/10$ of staying within budget. Choose $s=10a$ such starting vertices.

Grow disjoint rooted trees simultaneously from these vertices, along all nonbacktracking prefixes of length at most $d$ and weight at most $B$, as follows. Begin with all roots marked. From each vertex first reached, try each allowed continuation once, stopping branches beyond the length or weight bounds. If the next vertex is unmarked, mark it and attach it as a child. If already marked, record the edge as a collision and stop that branch. Equivalently, process vertices in discovery order with each vertex's unique tree prefix, and do not process collision branches further.

Give walks from each root total probability mass one. At least $0.9s$ mass has weight within budget through step $d$. Each collision edge outside the forest stops at most two prefixes, each carrying probability at most $1/3$, since each directed edge is tried at most once. If fewer than $s+a$ collision edges are found, mass at least
$$
              0.9s-2(s+a)/3>a
$$
survives through depth $d$ in the forest. Each surviving path has mass $1/(3\cdot2^{d-1})$ and a distinct endpoint, contradicting the $2m$ vertices.

Take $s+a$ collision edges, the tree paths from both endpoints to their roots, and the roots. These give excess at least $a$, at weight at most $3B(s+a)$, as required.

## Application and the common number of primes

In an arbitrary input family include all $A$ primes at most $n^{1/3}$ in the prospective support. Each integer has at most two other distinct prime factors. Build a multigraph on the primes in $(n^{1/3},n]$, marking one fixed vertex $p_0\le\sqrt n$. An integer with two such primes gives their edge. With one such prime join it to $p_0$, and with none use a loop at $p_0$. Every edge represents a different integer, supported by its endpoints and the $A$ included primes. The total graph excess is $A+t$. Primes above $\sqrt n$ form an independent set.

It suffices to treat $t\ge 40(A+2)$, since the classical upper bound is $2S+1$. The sum of positive component excesses is at least $t$. Choose a subgraph of excess exactly $t$ using only these components. For each take a spanning tree and one extra edge, then add a total of $t$ further edges arbitrarily across components. Prune leaves and omit pure cycle components, operations preserving this excess. The resulting graph of minimum degree at least two has at most $2S+t$ vertices, since every vertex above $\sqrt n$ has degree at least two and these vertices form an independent set. Its edge count is $O(S)$ when $t\le S$.

Apply the lemma with $a=A+2$. It gives a witness of graph excess at least $A+2$ with at most $C S(A/t)\log(2+t/A)$ edges. This bounds its number of vertices as well. We explain why the prescribed size in the definition of $f$ causes no loss.

Start with these vertices and take all edges induced on them in the original multigraph. They meet some collection of connected components. Complete those components one vertex at a time along adjacent edges, so excess never decreases. Then add the untouched components with nonnegative excess in any order, each in connected order. A partially added component costs at most one unit of excess, and upon completion its contribution is nonnegative. Lastly append any tree components, also in connected order. At this stage the excess at any partial step is at least the final $A+t$, since the current tree contributes at worst minus one and every subsequent tree contributes exactly minus one upon completion. Thus at every support size from the initial witness up to $\pi(n)$, including the $A$ reserved primes, there are strictly more supported integers than primes. Taking the common integer ceiling of the upper bound plus $A$, capped at $\pi(n)$, proves (1).

## Lower bound at every bounded multiple

For each fixed $C>0$, take $t=\lceil CA\rceil$; smaller excesses follow by monotonicity. In the chain construction of the main proof use $P=c_1 n^{1/3}$ and $N=\lfloor c_2 A\rfloor$, first choosing $c_1$ large enough for the $2(N+t)$ private end primes in $(P/2,P]$ with $c_2\le1$, then $c_2>0$ sufficiently small for the pool primes below $\sqrt{n/P}$. There are $m=N+t\asymp_C A$ quadruples. The same union bound forces a positive fraction depending on $C$ of the chains in any minimal positive-excess family, since $(N^3/m)^{1/2}\asymp_C m$. With $\asymp S/m$ private internal vertices per chain, this gives $f\gg_C S$.

For $t>S$, monotonicity and (1) at $t=S$ give $o(S)$. The two implications now follow, taking a bounded-ratio subsequence if $t/A$ fails to tend to infinity.
