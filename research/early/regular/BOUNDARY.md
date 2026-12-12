# The boundary case and the complete list at half degree

Research draft. We continue the proof in [PROOF.md](PROOF.md), now taking $\lambda=p>0$. Thus $n=6\lambda$ and $d=3\lambda$. We propose that the **only** possibilities are the following $J(a,b)$ of [Li, Liu and Ning, Example 3.11](https://arxiv.org/abs/2609.20225v2), also including the case $a=0$ or $b=0$.

Put $t=\lambda/2$. Take a $3\times3$ array of cells each of size $t$, adjacent between different rows and different columns. Add three independent row classes each of size $a$, and three independent column classes each of size $b$, where $a+b=t$ and all six classes together are independent. Each row or column class sees the cells outside its own row or column respectively. Directly the degrees are $6t$, and an edge between grid cells has $t+a+b$ common neighbors while an edge to an added class has $2t$.

We use the notation and facts of §1 of the dense proof with $\lambda=p$. The parity fact $2\mid\lambda$ is classical (Coolsaet et al., Lemma 1) and also follows from the proof below.

## 1. A nonbipartite neighborhood determines the graph

Fix $x$ and suppose its neighborhood $A$ is not bipartite. As before, $r_y\ge\lambda$ for all $y\in B'$ of positive degree in $B$. Indeed $0<r_y<\lambda$ would force $P_y$ connected and hence $A$ bipartite. Call $y$ low if $r_y=\lambda$ and high if $r_y>\lambda$. There is at least one high vertex since $\sum_{B}r_y=3\lambda^2$ and $B$ has size $3\lambda$ including $x$.

If a high $y$ has an isolated vertex $v$ in $P_y$, it has a low neighbor. Indeed $v$ sees only $\lambda$ of $U_y$, and for any $z\in U_y$ missed by $v$, the set $I=T_y\cap T_z$ is missed by $v$ since $T_z$ is independent. Thus $r_y+r_z-2\lambda\le r_y-\lambda$, as required. Consequently there is at least one low vertex. Otherwise all $P_y$ for $y\in B'$ would be free of isolates, each with at least two components, and the final signed-sum argument of §2 of the dense proof would apply verbatim, using only $r_y>p$.

Fix a low vertex $z$. Now $|P_z|=2\lambda$ and every nontrivial component there has size at least $\lambda$. There must be a nontrivial component since every isolate sees all of $T_z$ by (1), and $T_z$ has degree only $\lambda$ in $A$. If there were just one nontrivial component, both its sides must occur among the choices by $T_z$, as otherwise $A$ is bipartite. All isolates are chosen by every member of $T_z$, so both sides would have size $\lambda$ minus the number of isolates. Counting vertices leaves no isolates and then $A$ is bipartite. Thus there are exactly two components of size $\lambda$, both complete bipartite by equality in the component size bound.

The possible choices for each vertex of $T_z$ are a side from each component summing to $\lambda$. If one component has unequal side sizes then there are only two complementary choices, giving a bipartition of $A$ by putting each vertex of $T_z$ opposite its choice. Hence both components are $K_{t,t}$. Label their sides $D_0,D_1$ and $E_0,E_1$, respectively. Partition $T_z$ into four classes $C_{ij}$ by the choice $D_i\cup E_j$. By (1) each side sees $t$ members of $T_z$, so opposite classes have equal sizes and neighboring classes have sizes summing to $t$. All four are positive, since otherwise only a complementary pair is used and $A$ is bipartite.

This decomposition distinguishes $T_z$ intrinsically in $A$. The four side sets are twin classes of size $t$, while the four $C_{ij}$ are twin classes of smaller positive sizes. Their neighborhoods are visibly distinct, as the latter see only side sets and the former also meet $T_z$. Thus **every low vertex has the same missing set $T_z$**. Write it as $T_0$.

Every high vertex $y$ has
$$
 T_y=C_{ij}\cup D_{1-i}\cup E_{1-j} \tag{4}
$$
for some $i,j$. Indeed $T_y$ is independent of size greater than $2t$. If it met just one of the two complete bipartite components it could use at most $t$ there and at most $t$ in $T_0$ (the vertices avoiding that side), and if it met neither it would be contained in $T_0$. Thus it is contained in the right hand side of (4). If $y$ has a low neighbor $z'$, then $|T_y\cup T_0|=2\lambda$ by (2), so both side sets are used fully. By the equivalence following (2), applied with $z'$ in the role of the fixed low vertex and $y$ its high neighbor, $T_y\cap T_0$ consists of the entire class choosing those same neighbors in $P_{z'}$ as $y$, giving (4).

For any two adjacent high vertices the candidate indices in (4) must be neighboring corners of the index square. Indeed the candidate sets cannot coincide since the union of their actual missing sets has size $2\lambda=4t$ by (2). The indices cannot be opposite since then their missing sets are disjoint and each has size greater than $2t$. Now for a high vertex $y$ of candidate index $ij$, choose $u\in C_{1-i,1-j}$. It is adjacent to $y$ and to every high neighbor of $y$, since no such neighbor misses this class. Thus $y$ has at most $2t$ high neighbors, forcing a low neighbor and proving (4). In fact now $u,y$ have no common neighbor in $A$, and $u$ misses every low vertex, so $y$ has exactly $2t$ high neighbors.

Let $h$ count the low vertices. Each $C_{ij}$ vertex misses exactly $2t$ in $B$, including all low vertices, so each high class $H_{ij}$ has size $2t-h$. Each vertex of $D_0$ misses exactly two high classes and no other vertices of $B$, hence $h=t$ and all $H_{ij}$ have size $t$. There are also $t$ isolates in $B$ including $x$. The high classes are complete across neighboring corners since every high vertex has $2t$ high neighbors. Each low vertex sees an independent set of $2t$ high vertices by triangle-freeness of $B$ and nonadjacency between lows. It thus sees two entire opposite classes. Each $H_{ij}$ vertex sees $|C_{ij}|$ lows by (4) and its high degree count.

To see $J(a,b)$ explicitly, take the following grid, where $Z$ is the isolate class in $B$:
$$
 \begin{array}{ccc}
 D_0&E_0&H_{11}\\
 E_1&D_1&H_{00}\\
 H_{10}&H_{01}&Z
 \end{array}.
$$
The extra row classes are $C_{11},C_{00}$ and the lows seeing $H_{00},H_{11}$. The extra column classes are $C_{10},C_{01}$ and the other lows. The rules above give exactly the claimed adjacencies, with $a=|C_{00}|$ and $b=|C_{01}|$.

## 2. A bipartite neighborhood also determines the graph

Suppose instead $A=L\cup R$ is bipartite. Then $|L|=|R|=3t$ by regularity, so $t$ is integral. As in §3 of the dense proof, any nonempty $T_y$ contained in one side equals that side. If it meets both, it uses at most $t$ on either side. If either usage is smaller than $t$, then one remaining side of $P_y$ has more than $2t$ vertices and both have at least $2t$. The graph on $P_y$ is connected because any two vertices on the side opposite the larger share a neighbor, and there are no isolates. As in the dense proof each remaining side must then have size $2t$, a contradiction. Thus such $T_y$ is a full missing block.

Again call the types full and block according to these alternatives. Let $f$ be the number of full vertices missing $L$, also the number missing $R$ by counting missed incidences. No full vertices can be adjacent to each other by (2). Block vertices exist, since otherwise there are no edges in $B$, impossible. Every vertex of $A$ belongs to $2t-f>0$ indexed blocks. Thus the missing blocks partition $L,R$ into three pairs $L_i,R_i$, as before, and each occurs $c=2t-f$ times. Denote the corresponding block classes by $H_i$. The number of isolates in $B$ is $6t-2f-3c=f$, positive since $x$ is one.

Each full vertex missing $L$ sees exactly $t$ members of each $H_i$. Indeed it has $3t$ neighbors in the block classes, and its edge to a vertex of $R_i$ has all $2t$ common neighbors in the other two block classes. The same holds with the sides exchanged. Thus $c\ge t$. Write $b=c-t=t-f$.

For $z\in H_i$, its edges to vertices of $L_j$ and $R_j$ with $j\ne i$ have exactly $t$ common neighbors in $A$. In $B$ the common neighbors with $L_j$ are the neighbors of $z$ among the full vertices missing $R$ and in $H_k$ for $k\ne i,j$ (there are no edges within $H_i$ by (2)). The analogous statement holds for $R_j$. Hence $z$ sees equal numbers $a_z$ from each full class and exactly $t-a_z\ge b$ members of each other block class.

If $b=0$ the full-to-block pairs are complete and there are no edges among blocks. Otherwise fix any full vertex $w$. In each $H_i$ its neighbors number $t$ and its nonneighbors $b$. Since $B$ is triangle-free, a neighbor of $w$ in $H_i$ sees none of its neighbors in the other block classes. It must therefore see all $b$ nonneighbors in each, and has $a_z=f$. Each nonneighbor then sees all $t$ neighbors in each other class and has $a_z=0$.

Use $L_i,R_i$ and the $t$ block vertices adjacent to $w$ as column $i$. The extra row classes are the two full classes and the isolates, all of size $f$. The extra column classes are the $b$ remaining vertices from each $H_i$. This gives $J(f,b)$ as claimed, also covering $b=0$.
