# Kalai's bound for twisted prisms over every fractional stable-set polytope

Companion to kalai-domination.md; use its §§1–4 for states, the exact face-count transform (1), and the conditional deletion inequality (7). For any finite simple graph $G=(V,E)$ on $n$ vertices, put
\[
 R(G)=\{x\in[0,1]^V:\ x_j+x_k\le1 \text{ whenever }jk\in E\}.
\]
These anti-blocking polytopes project onto the corresponding induced-graph polytopes. They are **not** generally the true stable-set polytopes (the triangle shows the difference).

**Theorem.**
\[
 s(H(R(G)))\ \ge\ 3^{n+1}+12N_{K_3}(G)+16N_{P_4}(G)
                       +24(N_{C_4}(G)+N_{2K_2}(G)).
\]
Equality with $3^{n+1}$ holds exactly for a star together with isolated vertices, including the edgeless graph. In particular Kalai's bound with threshold equality holds for ordinary Hansen polytopes of all bipartite graphs and of all complements of bipartite graphs.

## 1. Lifted neighbors and counting

For any anti-blocking polytope $Q$, the nonempty active set of a state means the set of $X$ positions, and there is at least one state per nonempty active set. A nonextreme state (one with such a set) is called mixed if both its $Y$ and $Z$ sets are nonempty. Denote these sets by $P,N$ and put $W=P\cup N$. For a positive-dimensional anti-blocking polytope $B$, let $U(B)$ count its proper nonempty faces with a point positive in every coordinate; equivalently count the faces with positive relative interior. Then
\[
  \deg(w)\ \ge\ U(Q_P)+U((Q_N)^\vee) \tag{8}
\]
for every mixed state $w$ with these masks. Here the degree counts states differing everywhere. To see the first term, for each positive upper face in $Q_P$ take a relative interior point and in its fibre in $Q_W$ maximize a strictly positive linear functional on $N$. Every $N$ coordinate must be covered by a tight inequality, else it could increase. Hence the selected face is a state with the required letters, possessing a tight upper normal supported entirely on $P$. It determines the original face since a relative interior point of the selected face projects to the relative interior of the same minimal face of $Q_P$ (all projected tight constraints can be read as constraints supported on $P$). Dually do the same for $N$. The two lists are disjoint since a tight primal and a tight dual normal would have to pair to one, impossible on disjoint supports. Finally lift by the unique state indexing of §1 of the companion, since outside $W$ the partner must simply have no active positions.

Always $U(B)\ge1$, and $U(B)\ge3$ if $B$ is not a coordinate simplex. Indeed the strictly positive boundary part is connected by radial projection from the strictly positive directions (equivalently use the continuous piecewise-linear gauge). Every non-coordinate facet meets this part, since it is not contained in the union of the coordinate hyperplanes. If only one such facet exists, boundedness forces its normal strictly positive and $B$ is a simplex. Otherwise at least two facets must intersect in this positive part by connectedness of the finite closed cover, giving an additional face.

Here is the accounting used below. Give each nonextreme state one unit for each nonextreme neighbor and **two** units for each extreme neighbor. Call this its charge. The sum of all charges plus two is exactly $D(Q)$: nonextreme-to-nonextreme pairs are counted in both orders, pairs to extremes are counted twice at their nonextreme end, and the two remaining ordered pairs join the extremes. Each nonmixed nonextreme state has charge at least three: if the residual set is nonempty, a compatible extreme and the lift of an all-$X$ residual state suffice, and for empty residual both extremes contribute four. A mixed state has charge at least two, and at least four whenever its $P$-projection is not a simplex by (8). Count charges by nonempty active set $A$. Three units per $A$ suffice, since the full $A=V$ always contributes at least four and $3(2^n-1)+1+2=3\cdot2^n$. With two or more states on an active set the minimum of two units each suffices. Thus a deficit of at most one is possible only for a unique state on $A$, mixed, with $Q_P$ a coordinate simplex.

## 2. Deleting low degrees

We prove $D(R(G))\ge3\cdot2^n$ by induction, with the zero- and one-dimensional conventions of the companion. If some vertex $i$ is isolated, a $Y$ at $i$ is possible only for the exceptional all-$Y$ state; hence $p=0$ at $i$ in (7), since $n\ge2$. If $i$ is a leaf with neighbor $j$ having a second neighbor $k$, an ordinary $Y$ at $i$ requires $x_j=1$ and therefore forces $Y$ at $k$ as well. Again $p=0$. If $ij$ is a component $K_2$, a $Z$ at $i$ forces $Z$ at $j$: the edge is slack, and $x_j=1$ is impossible since $x_i>0$. Thus $q=0$. These exhaust degrees below two. In each case (7) gives the required bound by induction.

## 3. The only remaining deficit and its compensation

Assume the minimum degree is at least two. A nonempty blocked set $P$ of an ordinary state means that each $j\in P$ has $x_j=0$ and a tight edge $jv$, so $x_v=1$, $v\in A$, and the entire neighborhood of $v$ lies in $P$. In particular $|P|\ge2$. For $|P|\ge3$ the induced $R(G[P])$ is not a coordinate simplex: its axis intercepts are one and the vector $1/2$ on three coordinates is feasible. For $|P|=2$ it is a simplex only if the two positions form an edge. Thus every possible deficient active set in §1 has
\[
             P=\{a,b\},\qquad ab\in E,\qquad N_G(v)=\{a,b\}
             \quad\text{for some }v\in A .
\]
In particular the triangle-free case has no deficits.

Charge such a deficit to an extra all-$X$ face of the projection on $U=A\cup P$, i.e. by lifting to an extra state with active set $U$. Each projection on a nonempty $U$ has the canonical all-$X$ face given by the point equal to 1 on its isolated vertices and $1/2$ elsewhere. To produce the extra face set, for fixed $0<\epsilon<1/2$,
* $x_a=x_b=1/2-\epsilon$;
* every vertex outside $P$ isolated in $G[U\setminus P]$ but having a neighbor in $P$ has value $1/2+\epsilon$;
* vertices isolated in $G[U]$ have value 1;
* the other vertices have value $1/2$.

The assignment is feasible: the raised vertices are adjacent in $U$ only to lowered ones. All positions are positive and covered by tight constraints. In particular $av,bv$ are tight; all remaining vertices of value $1/2$ have a neighbor of that same value, and singleton constraints cover the isolates. This face is different from the canonical one because $ab$ is slack.

For a fixed $U$ the assigned faces are distinct for distinct deficient sets, since these have distinct deleted pairs $P=U\setminus A$. Compare $P=\{a,b\}$ to another $P'$. If disjoint, $ab$ is tight in the second construction. Otherwise write $P'=\{a,c\}$. If $c\ne v$, then $v,b$ remain adjacent outside $P'$, so $v$ has value $1/2$ and $av$ is slack in the second construction. If $c=v$, for $bv$ to stay tight $b$ would need the raised value; then $ab$ would be tight too, impossible for identical faces. This proves the injection.

At a receiving active set $U$ with $r\ge1$ assigned deficits, there are at least $r+1$ states, hence charge at least $2(r+1)\ge3+r$. For $U=V$ the charge is at least $4(r+1)\ge4+r$. Thus the charges pay every deficit while keeping the extra unit at $V$. This proves the induction.

## 4. Face bound, duality and equality

Summing (1) of the companion proves the bound without corrections. For a triangle, the three singleton supports have $Y$ on both other positions and the three pair supports have $Z$ on the remaining one. Each has charge three. There are four full-$X$ states: either all three edges tight, or any two tight and the third slack; these are the only edge covers at a positive all-active point, and all four are realized. Thus $D(R(K_3))=6\cdot3+4\cdot4+2=36$, giving a correction of 12. The other three indicated graphs are bipartite and their values were computed in §5 of the companion. This proves the stated correction. If equality holds at baseline the graph has no triangle and is threshold, hence is a star and isolates (in a threshold construction there can be no universal adjunction after an edge exists). Conversely such graphs are bipartite threshold graphs, so equality follows there from the companion.

For bipartite $G$, $Q(G)=R(G)$ by the threshold sampling with a single uniform variable on the two bipartition classes described in the companion. Its antiblocker is $Q(\bar G)$, since the defining inequalities for $R(G)$ use exactly all nonempty cliques of $G$. The state duality in §1 of the companion, applied to every projection, and the transform (1) show equal face counts under antiblocking. This transfers the bound with threshold equality to complements of bipartite graphs as well.
