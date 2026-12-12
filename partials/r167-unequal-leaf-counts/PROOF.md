# Unequal leaf counts on the same even cycle

**Research draft, 12 December 2026.** This note addresses part of the off-diagonal direction suggested after [Shah's Question 6.1](https://arxiv.org/abs/2612.03131v1). The notation $H_{m,k}$ is from [the diagonal argument](../../results/graphs-and-algorithms/r104-even-cycles-with-leaves/PROOF.md). We seek a red $H_{m,k}$ or a blue $H_{m,l}$. Only the range $m\ge3$, $1\le k<m$, $l>m+k$ is considered below.

Put $s=2m+k-1$, $a=m+l-1$ and define
$$
N=1+\max\left\{3m+l-2,\ \max_{t\ge2}\min\left(ts,\left\lfloor\frac{ta}{t-1}\right\rfloor\right)\right\}.
$$
Here $t$ is integral. It suffices to check $t=\lfloor a/s\rfloor+1$ and $t=\lfloor a/s\rfloor+2$, since the two terms in the minimum are respectively increasing and nonincreasing and cross at $1+a/s$.

**Theorem.** $R(H_{m,k},H_{m,l})=N$ under any of the following conditions.

1. $k\le m-2$ and $l\le 3m-4$. In this case $N=\max(4m+2k-1,3m+l-1)$.
2. $N\le8m-1004$.
3. With $T=\lceil N/(2m-1)\rceil$, we have $m\ge (19.1T)^9$. In particular this covers $l\le 0.05m^{10/9}$ for all sufficiently large $m$.

The proof of the third part uses the cycle-versus-star theorem of Allen, Łuczak, Polcyn and Zhang. Its size condition is conservative. The general formula allows the number of red cliques in an extremal example to grow. For instance, for fixed $k$ and $l=3m+2k-1$, the three-clique term gives $N=6m+3k-2$ for large $m$, exceeding $3m+l-1$ by $k$.

**Why a size restriction matters.** For fixed $m,k$ the formula eventually fails. Indeed
$$
R(H_{m,k},H_{m,l})\ge R(C_{2m},K_{1,l+2})
\ge l+2+(l+2)^{(2+o(1))/(3m)}
$$
by [Allen et al., equation (1)](https://arxiv.org/abs/2003.03310v2), whereas $N\le l+3m+k-1$ as shown below. This leaves an intervening range in which the extremal constructions may change.

## Lower bounds

Two blue cliques of sizes $2m+l-1$ and $m-1$ with red cross edges give the first lower bound. For $t\ge2$ split
$$
q=\min(ts,\lfloor ta/(t-1)\rfloor)
$$
vertices as equally as possible among $t$ red cliques with blue cross edges. It suffices to use the two candidate values of $t$ above, for which $q\ge t$. Each clique has size at most $s$, so there is no red target. Each vertex has blue degree at most $q-\lfloor q/t\rfloor\le a$, and at least $m$ blue neighbours on any blue $2m$-cycle containing it, since the cycle uses at most $m$ vertices of its clique.

The term $t=2$ gives $N\ge 4m+2k-1$ since $a\ge s$. Also $N\le s+a+1$, since $ts\le s+a$ when $t\le 1+a/s$, and $ta/(t-1)\le s+a$ otherwise. This implies the asserted asymptotic range in part 3. In part 1, every term for $t\ge3$ is at most $3a/2\le3m+l-2$, so the stated simplification holds and $N\le6m-5$.

## A cycle criterion

Under each condition, every nonempty graph of order $q\le N$ with minimum degree at least $2m-1$ has a $2m$-cycle.

For part 1, if the graph is nonbipartite, the [Brandt–Faudree–Goddard theorem, quoted in Gupta, Lemma 2.7](https://arxiv.org/abs/2504.15693), applies since $2m-1\ge(q+2)/3$. There are cycles of every length from the girth (at most four) to the circumference (at least $2m$ by taking a longest path and the furthest neighbour of its first vertex along that path). In the bipartite case take any $m$ vertices of the larger side against the smaller side, which has size at most $3m-3\le2(2m-1)-2$. Apply Jackson's theorem as quoted in [Kostochka, Luo and Zirlin (KLZ), Theorem 1.1](https://arxiv.org/abs/1905.03758v1).

For part 2 assume $q>6m-5$ since smaller orders are covered above. Thus $m\ge500$. In the bipartite case the smaller side has at most $4m-502$ vertices and Jackson's theorem still applies. In the 2-connected nonbipartite case we have $2m-1\ge q/4+250$. By [the other Brandt–Faudree–Goddard theorem in the form of Lemma 2.10 here](https://arxiv.org/abs/2604.02086), every length between four and the circumference occurs with the possible exception of five. If the graph is disconnected or has a cut vertex, delete a set of at most one vertex leaving a disconnected graph and take a smallest component. Its order is at most $4m-502$ and its minimum degree is at least $2m-2$. If the order is at least $2m$, it is pancyclic by Bondy's theorem since the minimum degree exceeds half its order. Otherwise it is a clique of order $2m-1$, and the original degree bound forces a deleted vertex adjacent to the whole clique.

For part 3 put $n=q-(2m-1)$. For $q\le4m-2$ use the same argument as for part 1. Otherwise let $t=\lceil n/(2m-1)\rceil$, so $2\le t\le T$. By [Allen et al., Theorem 1](https://arxiv.org/abs/2003.03310v2),
$$
R(C_{2m},K_{1,n})=1+\max\{t(2m-1), n+\lfloor(n-1)/t\rfloor\}\le q.
$$
Both terms are strictly below $q$ because $(t-1)(2m-1)<n\le t(2m-1)$. The complement has maximum degree at most $n-1$, proving the criterion.

## Finding a red cycle

Suppose a colouring on $N$ vertices avoids both targets. If there is no red $2m$-cycle, the criterion gives a vertex $v$ with at most $2m-2$ red neighbours. Choose $A$ of size $N-2m+1$ among its blue neighbours, leaving $2m-2$ vertices $B$ besides $v$. We need only find a blue cycle alternating $m$ rows of $B\cup\{v\}$ including $v$ with $m$ columns of $A$, since $|A|-m\ge l$.

Here is the bipartite argument explicitly. Take the largest odd subset $A'$ of $A$, of size $2d-1$, so $d>m$. If at least $m-1$ rows of $B$ have blue degree at least $d$ into $A'$, take them with $v$. KLZ Theorem 1.7 gives the desired cycle since the full row excludes its exceptional configurations. Otherwise at least $m$ rows have red degree at least $d$. In the absence of a red cycle, KLZ gives exactly two red neighbourhoods $P\cup\{z\}$ and $Q\cup\{z\}$ among these rows, with $P,Q$ disjoint of size $d-1\ge m$. This holds globally since every three such rows extend to an $m$-subset.

If some row of $B$ sees both $P,Q$ in blue, put it between two nonempty blocks of rows seeing respectively all of $P,Q$ in blue, taking $m-2$ rows altogether in the blocks from the two red types. Close through $v$. Use distinct columns of the appropriate side for the gaps incident with each block, assigning first the column next to the joining row. For $m=3$ this construction is unnecessary since at least two of the three high red rows already have the same type. Finally if no row sees both sides in blue, each of the other rows has blue degree at least $d$ and hence sees one side entirely in blue. Thus $m-1$ of the $2m-2$ rows share a whole blue side and we can use them with $v$. This proves that a red cycle exists.

## The sets generated by red cycles

For any red $2m$-cycle with vertex set $X$, put $Y=V\setminus X$. Every $x\in X$ has at least $b_0=|Y|-k+1$ blue neighbours in $Y$. Every $m$-subset of $X$ therefore lies on an alternating blue cycle to $Y$ by Jackson's theorem ($b_0\ge m$ and $|Y|\le2b_0-2$). For a specified $x$ with $b$ blue neighbours in $X$, omit $\min(b,m)$ of those neighbours when selecting the subset containing $x$. Then
$$
b_0-m+\min(b,m)\le l-1.
$$
Since $N\ge3m+l-1$, this implies $b\le k-1$. Thus every such $X$ has induced red minimum degree at least $2m-k\ge m+1$.

Let $C$ consist of $X$ and every vertex with at least two red neighbours in $X$. Every $2m$-subset of $C$ is the vertex set of a red cycle. To see this, first observe that for any cycle set $Z$ as above and any outside vertex $u$ with two red neighbours in it, we can replace a vertex other than those two by $u$. Indeed after deletion the minimum degree on $2m-1$ vertices is at least $m$, so the graph is Hamilton-connected by Ore's Hamilton-connectedness theorem. Use a spanning path between the two neighbours. The new cycle implies $u$ has at least $2m-k$ red neighbours in $Z$, so we can actually replace any vertex of $Z$ by $u$. In particular every added vertex of $C$ has at least $2m-k$ red neighbours in $X$.

Induct now on the number of added vertices in the proposed subset. For at least two such vertices $u,w$, replace either one by the same omitted vertex of $X$ to get two sets known to have cycles. The set missing $u$ contains at least $2m-k-1$ red neighbours of $u$ by comparison with the set missing $w$. The replacement argument gives the claim.

We have $|C|\le s$. Otherwise we could reserve $k$ red neighbours of any member as leaves and take a cycle through it on $2m$ of the remaining vertices. Every vertex of $C$ has at most $k-1$ red neighbours outside $C$ by using a cycle inside $C$. Every vertex outside $C$ has at most one red neighbour in $C$. Indeed two would give at least $2m-k$ in a $2m$-subset containing the two, and hence at least $2m-k-(k-1)\ge 2$ in $X$.

Repeat with a red cycle entirely outside all sets already found, generating its set by the same rule in the full graph. The sets are disjoint because each old member has at most $k-1$ red neighbours outside its set, whereas a newly added member needs at least $2m-k$ in the new cycle. Stop when the remainder $D$ has no red $2m$-cycle. Write $C_1,\ldots,C_r$ for the sets obtained, $r\ge1$.

## Exhausting the vertices

First, every $y$ outside $C_1$ has at least $2m-1$ red neighbours outside $C_1$. Otherwise take $y$ and $m-1$ further rows outside $C_1$, including as many of those red neighbours as possible. There are enough rows since $N-|C_1|\ge 2m+k$. We can form an alternating blue cycle to $C_1$ using the unique red neighbour of $y$ there as a column if it exists. Indeed this column is blue to at least two of the other rows since at most $k-2$ of them could be red to it. Put two such rows consecutively and assign the column between them. In any other gap at least $|C_1|-2\ge m$ columns are available, so assign the rest greedily. At most $m-1$ red neighbours of $y$ remain off the cycle, leaving at least $N-2m-(m-1)\ge l$ blue neighbours off it, a contradiction.

If $D$ is nonempty, every $y\in D$ therefore has at least $2m-r$ red neighbours in $D$. In part 1, $r\le2$. For $r=2$, $|D|\le2m-5$, already impossible, and for $r=1$ the cycle criterion contradicts the choice of $D$.

In parts 2 and 3 we have $3r\le m-1$. Indeed part 2 implies $r\le3$ and $m\ge252$, while in part 3 we have $r\le T$. Suppose $y\in D$ has at most $2m-2$ red neighbours in $D$. We will use $y$ and $m-1$ of its red neighbours in $D$ as rows. Prescribe as columns all its red neighbours outside $D$, at most one per set $C_i$. Each prescribed column sees at least $2m-r-(k-2)\ge 2r$ of the candidate rows in blue, since it has at most $k-1$ red neighbours outside its own set, including $y$. Choose disjoint pairs of such rows greedily for the prescribed columns, complete the row selection and order each pair consecutively. Fill all remaining gaps greedily with columns from $C_1$ as before. This again leaves at most $m-1$ red neighbours off the cycle, a contradiction. Thus the red minimum degree in $D$ is at least $2m-1$, contradicting the cycle criterion. In all cases $D$ is empty.

Finally fix any $C_i$ and $x\in C_i$. Use $x$ and $m-1$ other rows of $C_i$ against columns outside $C_i$. All red neighbours of $x$ outside $C_i$ can be included as columns since there are at most $k-1\le m-2$ and each is blue to every other row. Place them in distinct gaps not incident to $x$. The other gaps each have at least $N-|C_i|-2(k-1)\ge m$ available columns before assignments, so complete greedily. The cycle leaves $N-|C_i|-m$ blue neighbours of $x$ outside $C_i$ and off the cycle. This forces $|C_i|\ge N-a$. Summing gives $r(N-a)\le N\le rs$. Since $r\ge2$ this contradicts the definition of $N$, as required.
