# Large holes by counting deletions

**Theorem.** Fix $d\ge3$ and nonnegative integers $k,n$. Let $P$ be a sufficiently large finite set in $\mathbb R^d$ in general position. If the convex hull of each $d+1$ points of $P$ contains at most $k$ further points of $P$, then $P$ contains an $n$-hole.

This is the argument checked in [Lean](../../../formalization/KiwiLean/R052.lean). It gives a common proof for the even dimensions of [R052](PROOF.md) and the odd dimensions already proved by Valtr. The key is to make the *number* of points lost by deleting one generator independent of which generator we delete. We can then count losses without triangulating the hull or tracking individual interior points across simplices.

Put $q=d+1$ and write $H(S)=P\cap\operatorname{conv} S$. Keep $P$ fixed throughout, even when passing to subsets. A set $S\subseteq P$ is a hole precisely when $H(T)=T$ for every $T\subseteq S$. Indeed, taking $T=S$ gives emptiness and taking $T=S\setminus\{x\}$ gives extremality of each $x\in S$. Conversely these two conditions imply the stated equalities.

## Counting deletions

Suppose that on a set $U\subseteq P$ the value of $|H(S)|$ depends only on $|S|$ up to some size $\ell$. Take $S\subseteq U$ of size $1\le s\le\ell$. For $x\in S$ let

$$
D_x=H(S)\setminus H(S\setminus\{x\}).
$$

All $D_x$ have the same size. Each $y\in H(S)$ has a support of at most $q$ points in $S$ by Carathéodory's theorem. Deleting any point outside that support leaves $y$ in the hull. Thus

$$
s|D_x|=\sum_{z\in S}|D_z|\le q|H(S)|.
$$

In particular, if $|H(S)|\le C s^{r+1}$ for every such $S$, deleting one point costs at most $qC s^r$. Deleting at most $q$ points one at a time gives

$$
|H(F\cup B)\setminus H(B)|\le q^2 C (|F|+|B|)^r
\qquad (F\cup B\subseteq U,\ |F|\le q,\ |F\cup B|\le\ell).
$$

## Finding points that disappear together

Suppose each $q$-subset of $U$ contains a further point of $P$ in its hull. For any prescribed $m$, provided $U$ is sufficiently large, we claim there are $F,A\subseteq U$ with $|F|\le q$ and an $m$-set $Y\subseteq P$ such that

* $H(Y)$ and $H(A)$ are disjoint, and
* for every $y\in Y$ there is $T_y\subseteq A$ of size at most two with $y\in H(F\cup T_y)$.

Here is the geometric observation. For $|F|=q-2$ and $y\in P\setminus F$, the hyperplane spanned by $F\cup\{y\}$ divides the remaining points into two open sides by general position. If $a,b$ lie on the same side, then $y\notin H(F\cup\{a,b\})$. Indeed the hull meets the hyperplane only in $\operatorname{conv} F$, which excludes $y$.

Reserve $q-4$ points $E$ in $U$. Order $P$ by a linear functional taking distinct values. Cut between values to split $P$ into two parts $L,R$ containing respectively blocks $A,B$ of $U\setminus E$ of sizes

$$
b=|B|=2^m+1,\qquad |A|=2^{2^b m}+1.
$$

Each part contains the hull, relative to $P$, of every subset of that part.

Suppose the claim fails. For each pair $V\subseteq B$ fix $F=E\cup V$. Collect all points $y\in R\setminus F$ belonging to $H(F\cup D)$ for **some** pair $D\subseteq A$. There are at most $m$ such points for each $V$, since $m$ of them would already give the claim. Color each point of $A$ by its side of the hyperplane through $F\cup\{y\}$ for every such choice of $V,y$. There are at most $2^b m$ bits. Two points of $A$ have the same color. By the observation, this pair $D$ ensures that for **every** pair $V\subseteq B$ the hull of $E\cup D\cup V$ has no extra point in $R$.

Reverse the sides, now with just one fixed set $F=E\cup D$. At most $m$ bits suffice to find a pair $V\subseteq B$ excluding extra points in $L$ as well. This contradicts the hypothesis on the $q$-set $E\cup D\cup V$. The two pairs are the reason we need $q\ge4$.

## Induction on the growth exponent

We show for each $r\ge0$ and constant $C$ that if a sufficiently large $X\subseteq P$ satisfies

$$
|H(S)|\le C |S|^r\qquad(\varnothing\ne S\subseteq X),
$$

then $P$ contains an $n$-hole. For $r=0$ the premise is impossible once $|X|>C$.

For the step from $r$ to $r+1$, take $m$ to be the threshold for exponent $r$ and constant $C'=q^2 C(q+2)^r$. Set $\ell=q+2m$. Apply finite Ramsey successively to subsets of each size up to $\ell$, coloring by the hull count, which is at most $C\ell^{r+1}$. This gives a set $U\subseteq X$ with the uniformity needed for counting deletions. We can prescribe its size in advance to exceed $q$, reach $n$, and accommodate the two blocks above.

If some $q$-subset has no extra point, all $q$-subsets of $U$ have no extra point. Then $U$ is a hole. Otherwise an extra point $y\in H(T)\setminus T$ for some $T\subseteq U$ would have a support in $T$ of size at most $q$, which we can pad to a $q$-subset of $U$ avoiding $y$. Any $n$ points of $U$ now suffice.

In the remaining case take $F,A,Y$ as above. For $\varnothing\ne S\subseteq Y$ put $B=\bigcup_{y\in S}T_y$. Then $|B|\le2|S|$, and

$$
H(S)\subseteq H(F\cup B)\setminus H(B)
$$

by convexity and the separation of $H(Y)$ from $H(A)$. The deletion bound applies since $|F\cup B|\le q+2m$. Hence

$$
|H(S)|\le q^2 C(q+2|S|)^r\le C' |S|^r.
$$

This proves the step by applying the induction hypothesis to $Y$.

Finally take $X=P$, $r=q$ and $C=k+q$, with $|P|\ge q$. For $|S|\ge q$, Carathéodory covers $H(S)$ by the hulls of the $q$-subsets of $S$, each containing at most $C$ ambient points. For smaller nonempty $S$, pad to $q$ points in $P$. This supplies the initial growth bound and proves the theorem. $\square$
