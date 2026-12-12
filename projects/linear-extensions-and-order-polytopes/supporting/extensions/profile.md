# The leading constant including lattice effects, for three or more parts

Use the notation of [the polynomial bounds](../../p6b-relative-asymptotics.md). Suppose $k\ge3$, $1/k<p<1/(k-1)$, $p_n=p+(1-p)/n$, $a_n=a(p_n)$, $b_n=b(p_n)$. Let
$$
 \gamma=\log(a/b)-(a-b)/a>0,\qquad J_n=n b_n.
$$
For an integer $j$ near $J_n$ let
$$
 h_n(j)=\max\left(0,\left\lceil\frac{j^2+\sum_{i<k}m_i^2-n^2p_n}{2}\right\rceil\right)
$$
where $m_i$ split $n-j$ as evenly as possible. Put
$$
 M_n=\max_{j\in\{\lfloor J_n\rfloor,\lceil J_n\rceil,\lceil J_n\rceil+1\}}
          \frac{\exp(-\gamma(j-J_n))}{1+h_n(j)}.
$$
Then
$$
 \frac{f^+(n,1-p)}{n!}=(1+o(1))B(n,p_n)M_n,\qquad
 f^-(n,p)=\frac{1+o(1)}{B(n,p_n)M_n}.
$$
The corresponding maximum clique-body volume subject to $p_G\le p_n$ also equals $(1+o(1))B(n,p_n)M_n$. Typically $M_n=\exp(-\gamma(\lceil J_n\rceil-J_n))$. This holds in particular if $n\operatorname{dist}(J_n,\mathbb Z)\to\infty$. The formula accounts for arbitrarily close approaches to an integer, including exact equality.

## Lower constructions for volume, and both poset examples

$M_n$ stays bounded below by the last candidate. Take any subsequence, refining to make the maximizing offset $j-J_n\to t$ and $h_n(j)$ fixed and bounded. Necessarily $t\ge0$, with $h_n(j)=0$ whenever $t>0$. If $t>0$, start with the balanced split and move vertices from one large part to another until the next transfer would violate the constraint. Two large parts are available. The initial slack in sum of squared sizes is $2(a-b)nt+o(n)$ and each transfer changes the sum by $O(\sqrt n)$ until this is consumed. Thus for the resulting sizes $n_i$,
$$
 \sum_{i<k}(n_i-na_n)^2/n\to2(a-b)t.
$$
Stirling and Taylor expansion give $\prod n_i!/n!\sim B(n,p_n)\exp(-\gamma t)$.
Use successive antichain layers and, for the other extremum, disjoint chains.

If $t=0$, keep the balanced split, for which $\prod n_i!/n!\sim B(n,p_n)$. Insert $h=h_n(j)$ edges forming a star within one large part, oriented outwards, regarding this as an ordered layer with that many new comparable pairs. This costs a factor $1/(h+1)$ in the extension count. Dually, replace the same number of consecutive vertices $h+1$ of a chain in the disjoint-chain example by a chain of length $h$ and one isolated point in parallel, leaving all relations to the exterior of that block unchanged. This costs a factor $h+1$ and removes $h$ comparable pairs. Both constructions meet their thresholds. It suffices to prove the upper volume estimate by polarity.

## A bounded loss reduction

Consider any sequence with $p_G\le p_n$ and $|K(G)|/B(n,p_n)$ bounded below positively. [The sharp upper bound](../../p6b-relative-asymptotics.md) gives $p_G\to p$, and $R(G)=|K(G)|/B(n,p_G)$ is bounded below positively too. Start with the stability partition. Fix small $\delta>0$. For a vertex, the distance from an ideal type $i$ is the number of its neighbors in part $i$ plus the number of its missing neighbors outside that part, divided by $n$ (ignore its own vertex). Call a vertex bad if all these distances exceed $\delta$.

There are only boundedly many bad vertices, depending on $\delta$ and the sequence. Otherwise for any fixed $L$ remove $L$ such vertices, passing to a subsequence so their neighborhood proportions converge. For each vertex, as in §3 of the polynomial bounds, let $s$ be the sum of limiting masses of the parts with negligible adjacency, and $z$ its limiting closed nondegree proportion. Applying §1 there after deletion (the base still has the same exponential rate), the simultaneous fiber has mean volume at most $\prod s+o(1)$. The normalizer ratio is asymptotic to $\prod D(z)$. Each $s/D(z)\le1$, with equality only if there is exactly one negligible part and $z=s$. For a bad vertex in that case of one negligible part, $z\ge s+\delta$, so the bound is uniformly at most some $\rho_\delta<1$ in all cases. Thus $\limsup R(G)\le\rho_\delta^L$ by (1), a contradiction for large enough $L$.

Reassign all other vertices to their nearest type. Only $o(n)$ move since the original edit distance was $o(n^2)$. In each part a matching of internal edges has bounded size. Otherwise take a fixed large $L$ disjoint such edges, passing to subsequences to fix the types and nondegree limits. Each pair in part $i$ has a common neighborhood of linear size in every other part. As in §3 there, their simultaneous fiber is bounded on average by the product of $v_i^2/2$ over these pairs, up to $o(1)$. Each pair's two normalizers have product at least $D(v_i-\delta)^2$, so the ratio per pair is uniformly below $3/4$ if $\delta$ is sufficiently small. Again (1) gives a contradiction as $L$ grows. Delete the endpoints of maximal matchings within parts along with the bad vertices. For each fixed $\delta$ this leaves independent parts with maximum missing cross degree at most $(\delta+o(1))n$. By the geometric tail proof of (3) the upper volume bound there still holds with factor $1+O_p(\delta)+o(1)$. The implied constant is independent of the number removed.

## Accounting for exceptional vertices

Pass to a further subsequence with the number removed fixed, and write $s_u,z_u$ as above for the removed vertices, relative to the remaining parts. None has $s_u=0$ by the simultaneous fiber estimate and (1). Thus either $s_u=b$ or $s_u\ge a$. Assign those with $s_u=b$ to the small part, and all others to the first large part, for accounting only. Write $c_u$ for the assigned limiting part mass, $N_i$ for the resulting sizes summing to $n$, $j=N_k$, $d=j-J_n$, $w_i=N_i-na_n$ for $i<k$. The fiber bound, the estimate on independent parts, and factorial ratios give
$$
 |K(G)|\le (1+O_p(\delta)+o(1))\frac{\prod N_i!}{n!}
                \prod_u(s_u/c_u).
$$
Counting nonedges within the remaining parts and incident to deleted vertices gives
$$
 \frac{d^2+\sum_{i<k} w_i^2}{2n}
 \le (a_n-b_n)d-\sum_u(z_u-c_u)+o(1).                         \tag{4}
$$
In particular $d\ge-o(1)$. By Stirling and Taylor, with $d=o(n)$ and $w_i=o(n)$, the log of the factorial ratio divided by $B(n,p_n)$ is
$$
 -d\log(a_n/b_n)+\frac{1}{2na_n}\sum_{i<k}w_i^2+
 O_p(d^2/n)+o\left(1+\sum_{i<k}w_i^2/n\right).
$$
Thus $d$ is bounded, since (4) makes the coefficient for growing $d$ at most $-\gamma+o(1)$ and the exceptional list is fixed. Refine so $d\to t\ge0$. The resulting upper ratio is at most
$$
 (1+O_p(\delta))\exp\left(-\gamma t+\sum_u
             [\log(s_u/c_u)-(z_u-c_u)/a]\right)
 \le (1+O_p(\delta))e^{-\gamma t}.
$$
The last inequality uses $s_u=c_u$ for the small type and $z_u\ge s_u\ge c_u=a$ otherwise.

If $t>0$, $j$ or some candidate no larger than $j$ has positive limiting offset and $h_n=0$. Thus this suffices. If $t=0$, (4) forces $z_u=c_u=s_u$ for every removed vertex. The negligible part is then unique with mass $s_u$ (two parts would exceed $a$), so reassign each removed vertex to its true type, preserving $j$. The graph has at least $h_n(j)$ internal edges by counting pairs, and maximum missing cross degree at most $(\delta+o(1))n$. A sharper estimate for this case follows.

## Resolving an integer phase

The deletion identity used below for pair constraints is [Lee and Ju, Theorem 2.3](https://arxiv.org/pdf/1507.07623#page=2). A graph $F$ with $h$ edges has clique-body volume at most $1/(h+1)$. Even its pair inequalities alone suffice. Take independent uniform $[0,1]$ labels, and condition on the index $i$ with largest absolute deviation from $1/2$ and the size of that deviation. If $i$ is nonisolated its sign must be negative for feasibility. Then all incident pair inequalities hold, and rescaling the remaining interval about $1/2$ preserves the others. Drop isolates beforehand. Induction on $h$ now bounds the probability by
$$
 \frac1{2|V(F)|}\sum_i\frac1{h+1-d_i}\le\frac1{h+1}.
$$
Indeed $\sum_i d_i/(h+1-d_i)\le |V(F)|$, by charging each directed edge $i\to j$ at most $1/d_j$ since $d_i+d_j\le h+1$.

Take any fixed number $h$ of internal edges present on the subsequence. Delete their endpoints, a bounded set. For each chosen internal edge in part $i$, the endpoints have common linear neighborhoods in all other parts, and the same holds for each endpoint individually. Thus §1 of the polynomial bounds gives simultaneous fiber constraints that their labels are at most $v_i+o(1)$ and the two labels on each chosen edge sum to at most $v_i+o(1)$ outside a set of relative volume $o(1)$, using a diagonal choice of tolerances. The remaining graph is near multipartite in edit distance and has the same exponential rate since only finitely many vertices were deleted. Apply the preceding pair inequality bound after scaling each endpoint by its own part mass plus the tolerance. On the base use (3) with the $1+O_p(\delta)+o(1)$ factor, **ignoring** any remaining internal edges, as the proof of (3) allows. Multiplying back the endpoint factors cancels the factorial changes, yielding
$$
 \frac{|K(G)|}{B(n,p_n)}\le\frac{1+O_p(\delta)+o(1)}{h+1}
$$
since $d\to0$ and $\sum w_i^2/n\to0$ by (4), unchanged by bounded reassignments. Thus $h_n(j)$ cannot diverge. Passing to a constant subsequence and using $h=h_n(j)$ proves the required bound, since $j$ is among the candidates. Finally $\delta$ was arbitrary, with the $O_p(\delta)$ bound uniform after taking subsequential limits. This proves the claimed formula. $\square$
