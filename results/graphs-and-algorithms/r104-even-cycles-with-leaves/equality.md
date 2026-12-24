# The unbalanced case, including $k=m$

This draft uses the notation of [the main proof](PROOF.md). We give the additional argument to obtain a blue cycle when $k=m$, followed by a uniform proof of the rest of the unbalanced case for $m\ge4$, $k\ge m$. It requires no finite search. In particular $k=m$ forces an unbalanced colouring by the handshake lemma. We use results and specified parts of the proofs from [Kostochka, Luo and Zirlin (KLZ), arXiv:1905.03758v1](https://arxiv.org/abs/1905.03758v1).

Recall KLZ Theorem 1.7. For $m$ rows of degrees at least $d\ge m$ on $2d-1$ columns, if there is no cycle through all rows, either

* the row neighbourhoods are two $d$-sets meeting in one column, with both types present, or
* $d=m$ and the neighbourhoods consist of a common $(m-1)$-set plus a distinct private column per row.

We also use Jackson's theorem (KLZ Theorem 1.1) that $2d-2$ columns and the same degree condition always give such a cycle.

## Obtaining a blue cycle when $k=m$

Use $v,A,B$ as in the main proof. We have $|A|=2m$, $|B|=2m-2$. Write $A'=A\setminus\{a\}$. As before the full red row $v$ precludes **both** exceptions to KLZ, so at most $m-2$ rows of $B$ have red degree at least $m$ into $A'$. Let $W$ be the remaining rows, which have blue degree at least $m$ into $A'$. Thus $|W|\ge m$.

Assume there is no blue $2m$-cycle between $B$ and $A$. Applying KLZ to each $m$-subset of $W$ with columns $A'$ gives one of the two exceptions. All subsets have the same kind of exception. Indeed, subsets differing by one row overlap in $m-1\ge3$ rows, which cannot have both at most two and at least three distinct neighbourhoods. Such single exchanges connect the subsets.

In the private-column case every pair of rows has distinct neighbourhoods and every triple has the same pairwise intersection of size $m-1$, by extending it to $m$ rows. Hence there is a global common core, with private columns forcing $|W|=m$. If two rows see $a$ in blue, put them consecutively in a circular order of $W$, using $a$ between them and the common core elsewhere, a contradiction. So at least $m-1$ rows see $a$ in red. Together with $v$ they can be alternated in red with $a$ and $m-1$ of the $m$ private columns. Indeed, use $a$ on one gap incident to $v$. Each remaining gap allows every private column except those belonging to its endpoints. At most $m-2$ gaps have both endpoints in $W$, so assign those greedily first, then the final gap incident to $v$. This gives the target at $v$.

In the two-set case write the two blue neighbourhoods throughout $W$ as $P\cup\{z\},Q\cup\{z\}$ with $P,Q$ disjoint of size $m-1$. As in the main proof a row seeing both $P,Q$ in red yields a red cycle through $v$. Use it between two nonempty red blocks with $m-2$ rows in total from $W$. Each block uses its size plus one columns, at most $m-2$. Otherwise every row in $B$ sees all of $P$ or all of $Q$ in red. Rows outside $W$ additionally see $z$ in red. Any such group of size at least $m-1$ containing a row red to $a$ or $z$ gives a red cycle through $v$. Use the extra column between that row and $v$, and the common red side in the other $m-1$ gaps. A group of size at least $m$ with no such row instead gives a blue cycle using its common blue neighbourhood of size $m$. The sole remaining distribution has both groups of size $m-1$ with every row blue to both $a,z$. Choose $m$ rows meeting both groups and use $a,z$ at the two transitions, with distinct private-to-group blue columns inside each block. This too gives a blue cycle.

## Red cycles from a blue cycle for all $k\ge m$

Let $X,U$ be the $m$ vertices in $A,B$ respectively of the blue cycle. As before put
$$
r=k-1,\qquad \alpha=A\setminus X,\quad \beta=B\setminus U,
\quad D=\alpha\cup\beta,\quad V=N_R(v)\cap D .
$$
Thus $|\alpha|=r+1$, $|\beta|=r-1$, $V\supseteq\alpha$. Write $S_w=N_R(w)\cap D$ for $w\in X\cup U$. The absence of the blue target implies each $w$ has at least $r+1$ red neighbours in $D\cup\{v\}$. In particular $|S_w|\ge r$.

Call a row of $U$ marked if red to $v$. Let $b$ count marked rows. A red $2m$-cycle through $v$ using at most $m$ vertices of $A$ suffices. We frequently use two arrangements.

* As a row, $v$ alternates together with $m-1$ rows of $U$ against $D$.
* As a column, $v$ alternates together with $m-1$ columns of $D$ against $m$ rows of $U\cup X$, at most one of them in $X$.

For $b\le1$ use the first arrangement with unmarked rows. All row degrees are at least $r+1=k$ on $2k-2$ columns, so Jackson's theorem applies.

### A common core

We record a useful observation when $k=m$. Omit one marked row $u$ from $U$, and take the other $m-1$ rows and $v$ against $D$. Suppose $b\ge2$ and some set $L\subseteq D$ of $r=m-1$ columns has the following properties.

* The total number of missing red incidences from these $m$ rows to $L$ is at most $c$, where $2c<r-1$.
* The neighbourhoods of these rows outside $L$ are pairwise disjoint.

If $u$ sees a column $y\in L$ in red, use $v$ as a column. Order all $m$ rows of $U$ in a path starting with $u$ and ending with another marked row. Choose the second row to see $y$ in red, possible since at most $c<m-2$ rows miss it, and use $y$ on the first gap. Match the other $r-1$ gaps to the remaining $r-1$ columns of $L$, then close through $v$. This matching exists because at most $2c$ possible incidences are missing in the matching problem. A complete bipartite graph with parts of size $s$ loses its perfect matching property only after at least $s$ edge deletions, by its $s$ disjoint cyclic matchings.

If $u$ misses all of $L$, it sees all of $D\setminus L$ in red. Provided there is an unmarked row, use $v$ as a row with $u$ and $m-2$ others from $U$, including an unmarked row $w$. Put $v,u,w$ consecutively and use distinct columns outside $L$ on the two gaps. Such columns exist by the degrees of $v,w$ and the disjointness assumption. For the other $r-1$ gaps take any $r-1$ columns of $L$ and use the same matching argument.

### Many marked rows

Suppose $b>m/2$. Apply KLZ Theorem 1.7 to $U$ against $D\cup\{v\}$ with minimum degree $k$. Any cycle through all rows suffices. If it avoids $v$, two consecutive rows in the cyclic order are marked, so replace the column between them by $v$.

In the private-column exception $k=m$ and $v$ is a common column. Let $L$ here denote the $m-2$ remaining common columns. The row $v$ sees at least two of the $m$ private columns in red since $|V|\ge m$. Choose $m-1$ rows of $U$ including the two owners, put those owners at the ends, use the common columns $L$ between successive rows, and close through their private columns to the row $v$.

In the two-set exception there are two cases.

1. If $v$ is the common column, all rows are marked and the two neighbourhoods in $D$ are complementary $r$-sets. Then $v$ is red to all of $X\cup U\cup\alpha$, so any red $2m$-cycle through $v$ suffices. If $m$ rows in $X\cup U$ share a whole side in red, alternate them with $v$ and $m-1$ columns of that side. Otherwise some row of $X$ sees both sides in red by pigeonhole and its degree bound. Use that row to join two nonempty blocks of $m-1$ rows in total from $U$ of the two types, closing through the column $v$. Within each block use distinct columns of its own side, reserving first a column for the join to the row of $X$.
2. Otherwise marked rows have a common neighbourhood $P$ in $D$ of size $r$, and unmarked rows have neighbourhood $Q\cup\{t\}$ where $Q=D\setminus P$ and $t\in P$. If $V$ meets $P\setminus\{t\}$, use $v$ as a row and take $m-1$ rows of $U$ including both types. Join the blocks through $t$ and close to $v$ via one column of $P\setminus\{t\}$ and one of $Q$ (which $V$ necessarily meets). Within either block of size $j\le m-2$, there are at least $r-2\ge j-1$ further columns available. Otherwise $V=Q\cup\{t\}=\alpha$, so $P=\beta\cup\{t\}$. We treat this configuration next.

### A separated block

The following argument covers the last configuration as well as a later case. Suppose $V=\alpha$ and for some $t\in\alpha$ at least two rows have neighbourhood $P=\beta\cup\{t\}$, and all others have neighbourhoods contained in $\alpha$. Write $Q=\alpha\setminus\{t\}$. The first block, of rows with neighbourhood $P$, is marked. Assume there is an unmarked row, so the second block contains a row with neighbourhood $\alpha$.

If the second block contains any marked row, order it from an unmarked row to a marked row. Use $v$ as a column with all rows of $U$. At the transitions use $t$ (at the unmarked end) and $v$ (at the marked end). Within the first block use distinct columns in $\beta$, and within the second use distinct columns in $Q$. For the latter, each pair has at least $r-2$ common choices and at most $m-3$ are required.

Otherwise the second block consists entirely of rows seeing all of $\alpha$. If every row of $X$ has neighbourhood $P$, take any $m$ rows from $X$ and the first block together including two from the first block. Alternate them with $v$ and $m-1$ columns of $P$. The number of vertices of $A$ used is at most $(m-2)+1$. Otherwise some row $x\in X$ sees a column of $Q$. Use $v$ as a column with $x$ and $m-1$ rows from $U$ retaining both blocks. Starting at $v$, traverse the first block using distinct intervening columns of $\beta$, cross via $t$ to the second block, then continue through that block to $x$ with distinct intervening columns of $Q$, reserving the column incident to $x$ first. Close by $xv$.

### Few marked rows

Now $2\le b\le m/2$. For each choice of a marked row $u$ to omit, let $F$ be the bipartite graph of red edges from the rows $(U\setminus\{u\})\cup\{v\}$ to $D$. It has no cycle through all its rows. We prove that
$$
V=\alpha,\quad
\text{some row has neighbourhood } \beta\cup\{t\}
\text{ for some }t\in\alpha,
$$
and each ordinary row of $F$ has this neighbourhood or a subset of $\alpha$.

**Two marked rows.** Adjoin a new column joined only to the one remaining marked row. All degrees on the row side are now at least $k$, and no cycle was created. KLZ Theorem 1.7 applies. In the two-set exception the new column belongs to the singleton group. Removing it leaves that row with a neighbourhood of size $r$ meeting the common neighbourhood $V$ of all other rows just in $t$, as required by the sizes. In the private-column exception $k=m$ and the new column is private to the remaining marked row. The common core observation applies with $c=0$ and $L$ the common set, giving a contradiction.

**Three or more marked rows.** Here $m\ge6$ and $r\ge m-1\ge5$. If deleting a single vertex of $F$ disconnects two other rows, it must be a column. Indeed $v$ meets every other row, and deleting $v$ cannot disconnect the others since there is an unmarked row whose neighbourhood has size at least $r+1$ and meets all others. If deleting a column $t$ separates some row from $v$, the row meets $V$ only in $t$. Sizes force $V=\alpha$ and the row's neighbourhood to be $\beta\cup\{t\}$. All rows separated from $v$ have this neighbourhood, and every row still connected to $v$ avoids $\beta$. This proves the required configuration when a separation exists.

Suppose therefore there is no such separation. The graph obtained by discarding columns of degree at most one is 2-connected. Indeed the remaining rows stay connected upon any one deletion, and every surviving column still touches a surviving row. Use the original graph $F$ for all degrees, including private columns. Choose a longest cycle $C$ of length $2\ell$ and an outside row $x$, maximizing $t=|N(x)\cap C|$ among such choices. Thus $2\le\ell\le m-1\le r$. Let $p=m-b+1$ be the number of rows known to have degree at least $r+1$ (including $v$), so $p\ge4$.

* For $t\le1$ the direct argument below rules out this case.
* For $2\le t<\ell$ we give the exchange argument below.
* If $t=\ell$, the $\ell$ rows of $C$ and $x$ have disjoint neighbourhoods outside $C$ by KLZ Claims 2.2 and 2.3. Thus there are at least $\ell+(\ell+1)(r-\ell)=r+\ell(r-\ell)$ columns. For $2\le\ell\le r-2$ this is at least $3r-4$. For $\ell=r-1$ it is $2r-1$, but at least $p-1$ of the counted rows have degree at least $r+1$, since at most one row is uncounted. This again exceeds $2r$. Finally $\ell=r$ forces $m=k=r+1$. Then all $m$ rows are counted, their outside neighbourhoods are disjoint, and the total number of missing incidences into the $r$ cycle columns is at most $r-p=b-2$. Apply the common core observation with $c=b-2$, since $2(b-2)\le m-4<r-1$.

### The case $2\le t<\ell$

Here we adapt the cycle exchanges of KLZ Lemma 2.6. Write $C=y_1x_1\cdots y_\ell x_\ell y_1$ with $y_i$ columns. Let $I$ be the indices with $y_i\in N(x)$ and $T=\{x_i:i\in I\}$. By KLZ Claims 2.2 and 2.3, the $t+1$ rows of $T\cup\{x\}$ have disjoint neighbourhoods outside $C$. Only $2r-\ell$ columns are available there.

For distinct $i,j\in I$, if $x_i$ sees $y_{j+1}$, the degree of $x_j$ into $C$ is at most $t$. Indeed, go from $y_i$ via $x$ to $y_j$, backwards around $C$ to $x_i$, then via $y_{j+1}$ forwards to $y_i$, using indices cyclically. This exchanges $x_j$ for $x$ on a longest cycle and leaves the column set unchanged. Apply maximality of $t$.

If some row of $T$ sees all cycle columns, every other row of $T$ therefore sees at most $t$. At least $(r-\ell)+t(r-t)$ outside columns are required. For $2\le t\le r-2$ this exceeds $2r-\ell$. For $t=r-1$ we have $\ell=r$, and at least $p-1$ of the counted rows have the additional degree, giving at least $r-1+p-1>r$ outside columns.

Suppose no row of $T$ sees all cycle columns. Then the required number outside is at least
$$
r-t+t(r-\ell+1)=r+t(r-\ell).
$$
This exceeds $2r-\ell$ unless $\ell=r$. In that case equality forces $x$ and all rows of $T$ to have degree exactly $r$, and each row in $T$ misses just one cycle column. Since there are at most $b-1$ such low rows, $t\le b-2<r-1$. The exchange above now implies that each $x_i$ in $T$ misses $y_{j+1}$ for every other $j\in I$. Thus $t=2$, say $I=\{i,j\}$, and the two indices cannot be consecutive cyclically (a row sees its own preceding column). The three low rows $x,x_i,x_j$ already give $b\ge4$ and $m\ge8$, so $r=m-1\ge7$.

Choose the longer arc and index so $i<j$ and $j-i\ge4$. For $i+2\le q\le j-2$, the row $x_i$ sees $y_{q+1}$ and $x_j$ sees $y_q$. Replace $x_q$ by $x$ in a longest cycle as follows. Start at $y_i$, go via $x$ to $y_j$, backwards to $y_{q+1}$, via $x_i$ to $y_{i+1}$, forwards to $y_q$, via $x_j$ to $y_{j+1}$ and forwards to $y_i$. Maximality gives $x_q$ at most two neighbours on the cycle columns. Consequently $x_q,x$ each have at least $r-2$ neighbours among the $r$ outside columns, so have a common one, $z$. Now go from $y_i$ via $x,z$ to $x_q$, backwards to $y_{i+1}$, via $x_i$ to $y_{q+1}$ and forwards to $y_i$. This strictly longer cycle is the desired contradiction.

### The case of at most one neighbour on the cycle

Here is a direct proof of the first bullet, using the strict majority of rows of degree at least $r+1$, called high rows. Write $C=y_1x_1\cdots y_\ell x_\ell y_1$ with $y_i$ columns. Every outside row has at most $t$ neighbours on $C$.

If $t=0$, no two successive rows in the cyclic order can both meet $N(x)$ in their neighbourhoods. Indeed, distinct representatives from the two intersections permit inserting $x$ and the two columns in place of the column between these rows. If there are no distinct representatives, the same column is shared by the two rows and $x$. Substituting it for the intervening column improves $t$. If any outside row is high, choose it as $x$ and every row meets its neighbourhood, impossible. Otherwise more than half the rows of the cycle are high and hence meet $N(x)$, also impossible.

Suppose $t=1$. A high outside row with no neighbours on the chosen cycle can be accommodated by changing the cycle. To see this, a high row with no cycle neighbours meets every cycle row outside $C$. On any two successive rows either distinct representatives give a longer cycle as above or both intersections are the same singleton. In the latter situation throughout the cycle, every cycle row must see all columns outside that high row's neighbourhood and the shared singleton. In particular every cycle row sees all cycle columns. Replacing the column between any two successive rows by the shared singleton gives a new longest cycle on which the outside high row has one neighbour. Thus if there is any high outside row we can take a longest cycle and such a high $x$ with its sole cycle neighbour $y_1$. If there is no longest cycle admitting an outside high row, all high rows are on $C$.

The row $x_1$ has no common column with $x$ outside $C$, by insertion on the edge $y_1x_1$. It therefore sees all but at most one cycle column, since its neighbourhood lies in the set $(D\setminus N(x))\cup\{y_1\}$ of size at most $r+1$. If either $x$ or $x_1$ is high, $x_1$ sees every cycle column.

Since deleting $y_1$ cannot disconnect $x$ from the cycle rows, there is a path starting $y_1,x$ and ending back on $C$ at a different vertex, with all internal vertices outside $C$. Choose, if possible, a path of the form $y_1,x,z,x_i$ with $z$ an outside column. Otherwise no cycle row meets $N(x)$ outside $C$. In the first case $1<i<\ell$ by immediate insertion at either end. Moreover there is at most one such $x_i$, since the edge $x_1 y_{i+1}$ would give a longer cycle
$$
y_1,x,z,x_i,y_i,x_{i-1},\ldots,y_2,x_1,y_{i+1},x_{i+1},\ldots,x_\ell,y_1
$$
and $x_1$ misses at most one column on $C$.

We may ensure $x_1$ sees every cycle column. If it does not, neither $x$ nor $x_1$ is high, and all $p\ge4$ high rows lie on $C$. Apart from the possible single $x_i$ above, every high row sees every cycle column by the neighbourhood bound. Select one of these high rows whose two incident columns on $C$ are both seen by $x_1$. At most two positions are excluded by the missing column, so this is possible. Interchange that row with $x_1$ on $C$. If the direct path to $x_i$ existed it still exists and the displayed longer cycle is now available. If there was no direct path, choose a return path anew after the interchange.

For completeness, when $x_1$ sees every cycle column such a return path always gives a longer cycle. If it ends at a row $x_i$ with $1<i<\ell$, use the displayed cycle with the return path as its initial segment. An end at $x_1$ or $x_\ell$ permits replacing the corresponding incident edge of $y_1$ directly. If it ends at a column $y_j$ then the path has at least two internal rows, since $x$ sees only $y_1$ on $C$. For $j=2$ or $j=\ell$ replace the intervening two-edge arc directly. Otherwise follow the path to $y_j$, go backwards on $C$ to $x_1$, take the chord to $y_{j+1}$ and go forwards to $y_1$. Only $x_j$ was lost. This proves the first bullet without a 2-connectivity assumption on the columns.

### Putting the omitted rows back

Each unmarked row sees all of $\alpha$, and for each omission there must be a row seeing $\beta\cup\{t\}$ for some $t\in\alpha$. Consequently at least two rows have neighbourhoods of that form. If $b\ge3$, any two marked rows occur together after some omission. Hence the same $t$ works for all such rows and all remaining rows have neighbourhoods contained in $\alpha$. This is precisely the separated block handled above. For $b=2$ the same conclusion holds unless the two marked rows see $\beta$ plus distinct columns $t_1,t_2$ of $\alpha$. In that case use $v$ as a column between the two marked rows. Link their other ends by $t_1,t_2$ to the two ends of the block of $m-2$ unmarked rows, using $m-3$ further distinct columns of $\alpha$ within that block. This gives the last required red cycle.
