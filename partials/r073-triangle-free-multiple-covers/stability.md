# A further gap from bipartite approximation

The [parity bound](PROOF.md) can be strengthened. For odd $s$,
$$
       n(s,2s-1)\le \frac{135}{113}s+O(1),\qquad
       n(s,2s)\le \frac{270}{113}s+O(1).
$$
Near equality in the triple estimate would require the sum of squared degree errors to be small. In that case the cover would be close to a family of cuts, where parity forces many edge errors.

## Cost of a cut approximation

For a triangle-free graph on $t$ vertices write
$$
     D=t^2/4-|E|,\qquad T=\sum_v(t/2-d_v)^2 .
$$
We claim that for sufficiently large $t$ there is a partition into two parts with at most $22T/t$ edges internal to its parts. Consequently the graph differs from a complete bipartite graph on at most $D+44T/t$ pairs.

First the neighborhood of a uniformly random vertex and its complement give an expected internal edge count
$$
        |E|-\sum_v d_v^2/t=D-T/t\le \tfrac12\sqrt{tT}-T/t ,
$$
since the neighborhood is independent and $\sum_v(t/2-d_v)=2D$. This proves the claim if $T\ge t^3/2000$, as $\sqrt{2000}/2-1<22$.

Otherwise, as long as the graph is nonbipartite, remove a vertex of degree at most two fifths of its current order. This elementary triangle-free case of the Andrásfai–Erdős–Sós bound follows by taking a shortest odd cycle. It has length at least five and has no chord. Any outside vertex with at least three neighbors on it would cut the cycle into gaps of lengths at least two, one of them odd and at most the cycle length minus four. This gives a shorter odd cycle. Thus the sum of the cycle vertices' degrees is at most twice the current order.

For any first $a$ removals, the sum of their original degrees is at most
$$
         \tfrac25\left(at-\binom a2\right)+a^2/4
$$
because the edges inside the removed set are counted once on removal and twice in the original degree sum, and Mantel's bound applies to that set. Therefore, for $1\le a\le\lfloor t/16\rfloor$,
$$
       T\ge a(t/10-a/20-1/5)^2\ge a(0.096t)^2
$$
for large $t$, by Cauchy–Schwarz. This precludes reaching $\lfloor t/16\rfloor$ removals since $0.096^2/16>1/2000$. Take a bipartition at termination and reinsert vertices in reverse order, each time choosing the side that adds fewer internal edges, with ties arbitrary. Each insertion adds at most $t/5$ such edges. Since $1/(5\cdot0.096^2)<22$, the claim follows. For the edit bound, each internal edge costs one deletion and increases the number of missing cross edges by at most one relative to $D$.

## Two parity inequalities

Take an exact cover of $K_t$ by $2s-1$ triangle-free graphs of multiplicity $s$, and set
$$
         d=\sum_j D_j/t^2=\frac{s}{2t}-\frac14,\qquad
         p=\sum_j T_j/t^3.
$$
The number of triples with exactly one edge in graph $j$ is $tD_j-T_j$. Thus the odd triple argument gives
$$
                      d-p\ge \binom t3/t^3.
$$
On the other hand replace each graph by the complete bipartite graph from the claim. Label each vertex by the parity of the sum of its side bits across these cuts. Every pair of equally labeled vertices is now covered evenly and therefore required at least one edit. There are at least $t^2/4-t/2$ such pairs, so
$$
                     d+44p\ge 1/4-1/(2t).
$$
Adding this to 44 times the first inequality gives $45d\ge91/12-O(1/t)$. Substituting for $d$ proves the first bound, with bounded $t$ absorbed in the additive constant. The same neighborhood restriction as in the [short proof](PROOF.md) gives the second.
