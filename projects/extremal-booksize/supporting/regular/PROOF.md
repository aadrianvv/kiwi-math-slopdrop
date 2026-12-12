# The dense equality case of the edge-regular order bound

**Research draft.** In an edge-regular graph of order $n$ and degree $d$, every edge has the same number $\lambda$ of common neighbors. Assume there is an edge and $\lambda>0$. Put $p=n-2d+\lambda$, the common nonneighbor count across an edge. Then $n\ge3(d-\lambda)$, by considering a triangle. We propose a complete classification in the range of equality above half degree.

**Theorem.** Suppose $n=3(d-\lambda)$ and $d>n/2$, equivalently
$$
 n=3(\lambda+p),\qquad d=2\lambda+p,\qquad \lambda>p.
$$
For $p=0$ the graph is balanced complete tripartite. For $p>0$, necessarily $p=2t$ with $t\mid\lambda$, and the graph is the balanced $t$-blow-up of $K_3\otimes K_{2+\lambda/t}$, with adjacency exactly between cells in different rows and different columns.

The result for fixed positive even $p$ and sufficiently large $\lambda$ depending on $p$ was proved by [Roblee and Smotzer (2004)](https://doi.org/10.1016/j.ejc.2004.01.001), as described by [Coolsaet, Johnson, Roblee and Smotzer (2012), pp. 412–413](https://combinatorialpress.com/article/ars/Volume%20105/volume-105-paper-41.pdf). The latter also report parity and the $p=0,2$ cases. The proposed advance is the full range $\lambda>p$, which cannot be extended to $\lambda=p$ with the same conclusion. For counterexamples at equality see the mixed $J(a,b)$ construction in [Li, Liu and Ning, Example 3.11](https://arxiv.org/abs/2609.20225v2). No recent input is needed in the proof.

## 1. Common-neighbor partitions

On any triangle the sum of degrees minus the sum of the three edge codegrees equals the number of vertices seeing exactly one or two of the three vertices. Thus $3(d-\lambda)\le n$, and equality says every vertex sees one or two members of every triangle. In particular every neighborhood and nonneighborhood is triangle-free. For $p=0$ nonadjacency including equality is transitive, since no vertex misses both ends of an edge. Regularity and triangle existence with no four-clique then give the claimed graph. Suppose $p>0$ henceforth.

Fix any $x$, put $A=N(x)$ and $B=V\setminus A$ including $x$. The graph on $A$ is triangle-free and $\lambda$-regular of order $2\lambda+p$. For $y\in B$ write
$$
 T_y=A\setminus N(y),\quad U_y=N(y)\setminus A,\quad P_y=A\cap N(y),\qquad
 r_y=|T_y|=|U_y|=d_B(y).
$$
Both $T_y,U_y$ are independent by triangle domination. Each vertex of $A$ misses exactly $p$ vertices of $B$.

Take any $y$ with $r=r_y>0$, and abbreviate $T,U,P$. For each $s\in T\cup U$ the set $V_s=N(s)\cap P$ has size $\lambda$ and both $V_s$ and $P\setminus V_s$ are independent. Indeed for $s\in T$ its neighbors in $A$ lie in $P$ and are independent. An edge in the remainder would form with $y$ a triangle missed by $s$. Exchange $x,y$ for the other case. Thus $V_s$ selects exactly one side of each connected component of $G[P]$, permitting an empty side for an isolated vertex. For each $v\in P$,
$$
 d_T(v)=d_U(v)=\lambda-d_P(v). \tag{1}
$$
In a nontrivial component with sides $D,E$ the degrees into $T$ are constant on each side and sum across the two sides to $r$. Consequently its order is at least $2\lambda-r$, by adding the two internal degrees. Since $|P|=2\lambda+p-r$, there cannot be two nontrivial components if $r<\lambda$, and then there are also no isolated vertices by (1).

For $z\in U$, put $I=T\cap T_z$. Then
$$
 T_z=(P\setminus V_z)\cup I,\qquad
 |I|=r+r_z-\lambda-p. \tag{2}
$$
If $s\in I$, the triangle on $x,s$ and any vertex of $V_s$ would be missed by $z$ unless $V_s\subseteq V_z$, so $V_s=V_z$. Conversely if $s\in T$ has $V_s=V_z$ and $r_z>p$, then $s\in I$. Otherwise the edge $sz$ already has $\lambda$ common neighbors in $P$, so $s$ must miss all $r_z$ neighbors of $z$ in $B$, impossible.

## 2. Local bipartiteness

Suppose $G[A]$ is not bipartite. We first show $r_y\ge\lambda$ whenever $r_y>0$. For if $0<r<\lambda$, $G[P]$ is connected as noted above. Each vertex of the independent set $T$ sees exactly one side, whence $G[A]$ is bipartite, a contradiction. Let $B'$ consist of the vertices of positive degree in $B$. It is nonempty since $p>0$, has minimum internal degree at least $\lambda$, and is triangle-free. Thus $|B'|\ge 2\lambda$ while
$$
 \lambda |B'|\le\sum_{y\in B}r_y=(2\lambda+p)p.
$$
In particular $\lambda<2p$.

For any $y\in B'$, an isolated vertex $v$ of $G[P_y]$ forces $r_y=\lambda$. Indeed if $r_y>\lambda$, (1) gives a $z\in U_y$ missing $v$. Now $I=T_y\cap T_z$ has size at least $r_y-p$ by (2). All of $I$ miss $v$ since $T_z$ is independent, whereas $v$ has only $r_y-\lambda$ nonneighbors in $T_y$.

We next exclude $r_y=\lambda$. In that case $G[P]$ has at most one nontrivial component, since two would require $2\lambda>\lambda+p$ vertices. It cannot be edgeless since then all of $P$ sees all of $T$, giving more than $\lambda$ neighbors there to each member of $T$. With just one component and no isolates, $G[A]$ would be bipartite as before. Thus $P$ consists of a nontrivial component on sides $D,E$ and a nonempty isolated set. Every member of $T$ sees all isolates and chooses $D$ or $E$. Both choices occur, since otherwise $G[A]$ is bipartite. By (1) both choices occur equally often in $U$ as in $T$, respectively.

For $z\in U$ choosing $D$, the set $I$ is exactly the members of $T$ choosing $D$, by (2) and the equivalence following it. Now
$$
 P_z=V_z\cup (T\setminus I).
$$
Every vertex in $D$ is isolated in $P_z$, since $V_z$ is independent and $T\setminus I$ chose $E$. Thus $r_z=\lambda$, giving $|I|=\lambda-p$. The same holds for the other choice. This forces $\lambda=|T|=2(\lambda-p)$, a contradiction.

We are left with $r_y>\lambda$ for every $y\in B'$. Thus all the graphs $G[P_y]$ have no isolates, and each has at least two components, since otherwise $G[A]$ is bipartite. Fix $y\in B'$ and any $z\in U_y$. In each component $i$ of $G[P_y]$ write $D_i$ for the side chosen by $z$, $E_i$ for the other, and $a_i=|D_i|-|E_i|$. Then
$$
 \sum_i a_i=r_y-p>0.
$$
For each $s\in T\setminus I$ let $J_s$ be the indices where $s$ also chooses $D_i$. Its neighborhood in $V_z$ is the union of those $D_i$. Comparing the size of $V_s$ to the sum of the $|E_i|$ gives
$$
 \sum_{i\in J_s} a_i=r_y-p. \tag{3}
$$

Now $G[P_z]$ has independent sides $V_z$ and $T\setminus I$. Each $D_i$ belongs wholly to one of its components since its vertices have identical nonempty neighborhoods there. For each component let $F$ be the indices it contains and $H$ its vertices from $T\setminus I$. All $D_i$ for $i\in F$ have the same degree $h>0$ into $H$, by (1) applied to $P_z$ and the constancy of degrees within each component side proved there. Summing (3) over $H$ gives
$$
 h\sum_{i\in F} a_i=|H|(r_y-p),\qquad
 \sum_{i\in F}a_i\ge r_y-p
$$
since $h\le |H|$. Two or more components are impossible as the full sum is just $r_y-p$. This contradiction proves local bipartiteness.

## 3. Recovering the grid

Write $A=L\cup R$ for its bipartition. Regularity gives $|L|=|R|=q=\lambda+p/2$, so $p=2t$ is even. Each vertex misses $t$ from the opposite side.

If $T_y$ meets both sides then it contains at most $t$ from either side. The two sides remaining in $P_y$ have size at least $\lambda>2t$ each. Thus $G[P_y]$ is connected, since every two vertices on one side share a neighbor and there are no isolates. For $s\in T_y\cap L$ the set $V_s$ must then equal $R\cap P_y$, forcing $|R\cap T_y|=t$. The reverse also holds, so $T_y$ is a full missing $t$-by-$t$ block.

If $T_y$ is nonempty and contained in $L$, it equals $L$. Indeed suppose $a\in L\setminus T_y$. For any $s\in T_y$, the set $P_y\setminus V_s$ is independent, so $N_A(a)\subseteq N_A(s)$. They have equal degrees, forcing $a$ and $s$ to have identical neighborhoods. This holds for every such pair, impossible since then all vertices of $L$ have the same neighborhood of size $\lambda<q$ and some vertex of $R$ has degree zero. Likewise on the other side.

Call the types of nonisolated vertices in $B$ full ($T_y=L$ or $R$) or block (a missing block). For any edge $yz$ inside $B$, $|T_y\cup T_z|=\lambda+p$ by (2), so it must run between a full and a block vertex. Indeed two block sets have total size at most $2p<\lambda+p$, and two full sets have union size $q$ or $2q$. Both types exist since $p>0$.

Let $f_L,f_R$ be the two full counts and $m$ the block count. Counting missed incidences with $L,R$ yields $q(p-f_L)=mt=q(p-f_R)$. Counting edges in $B$ yields $(f_L+f_R)q=mp$. Thus $f_L=f_R=t$ and $m=q$. All full-to-block edges are present. Each vertex of $L$ or $R$ belongs to exactly $t$ of the indexed missing blocks, so every missing cross edge is covered. Distinct missing blocks are disjoint on both sides since every vertex misses exactly $t$ opposite vertices. Thus $t\mid q$ and each block occurs with multiplicity $t$. There remain $|B|-2t-q=t$ isolates in $B$.

For each missing block take its two sides and its $t$ indexing vertices as the three cells in a column, in that order. In the last column place the two full types missing $L,R$ respectively and then the isolates. This realizes exactly the stated grid. Conversely counting neighbors and common neighbors in that grid gives degree $2(q+t-t)=2q$ and codegree $q-t=\lambda$, as required.
