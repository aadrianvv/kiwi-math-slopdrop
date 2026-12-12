# A boundary exchange for cross-intersecting words

Let $1\le r\le n$, and let $p_i\ge2$ be integers. Two families of words
in $\prod_i[p_i]$ are cross-intersecting at level $r$ if any word from
one and any word from the other agree in at least $r$ positions. A ball
requires at most a specified number of deviations from a fixed word on a
specified set of coordinates, leaving all other coordinates free.

**Theorem.** Let $3\le q_1\le\cdots\le q_n$ be the alphabet sizes in
increasing order. If
$$
      s\le 2q_{r+s}-3 \qquad(1\le s\le n-r),
$$
every pair maximizing the product of cardinalities consists of balls.
In particular it suffices to have $n-r\le 2\min_i p_i-3$.

The boundary lemma below applies also when $n-r$ exceeds this threshold.
This is a partial result on [Pach and Tardos,
Conjecture 3](https://arxiv.org/abs/1405.2805). Their Theorem 4 gives
the maximum in this range by testing each number $m\ge r$ of restricted
coordinates, taking the $m$ smallest alphabets and the two radii nearest
to $(m-r)/2$ whose sum is $m-r$.

## Reduction

Suppose a maximizing pair fails to be balls and use Pach and Tardos,
Lemma 10, to obtain a monotone maximizing pair still failing to be
balls. Its two sides are described by
down-sets $A,B$ of supports of deviations from the all-ones vector.
Put $w_i=p_i-1$ and denote by $W(C)$ the sum of $\prod_{i\in S}w_i$
over $S\in C$. These are exactly the cardinalities in the product to
be maximized. The condition becomes
$$
     |S\cup T|\le t=n-r \quad(S\in A,T\in B).
$$
Indeed, a violation allows taking the two words to disagree on the whole
union by deleting overlapping deviations on one side. Conversely, even
families of supports which are not down-sets yield feasible word
families whenever the union condition holds.

Delete unrestricted coordinates, i.e. those where adjoining the
coordinate always preserves membership. Unrestrictedness on one side
forces it on the other by maximality, since adjoining it there is then
harmless. A deletion preserves maximality and whether both sides are
balls. Renumber with $w_1\ge\dots\ge w_n$, resetting $n,t$.

Shift both families simultaneously toward earlier coordinates. For
$i<j$, replace $j$ by $i$ in any set containing $j$ but missing $i$
if its replacement is absent from the family. This preserves down-sets
and the union bound. Indeed a union can increase only if one set moves
and the other contains $j$ but misses $i$ and stays. The latter's
replacement was already present and would give the larger union with
the former's original set. Weights cannot decrease, so only shifts of
equal weights ever change the families. Repeated shifting terminates,
since any change decreases the sum of all indices over both families.

No unrestricted coordinate can appear. To check this, before
the first such change, each coordinate $i$ has inclusion probability at
most $1/p_i$ on either side under the weight law, by Pach and Tardos,
Lemma 9. Indeed by monotonicity no noncentral symbol can have frequency
greater than $1/p_i$, so the high-frequency symbol there is the central
one. After shifting $j$ to $i$ with $p_i=p_j=p$, only $i$ can newly
become unrestricted on either side. Its frequency is at most $2/p$,
whereas unrestrictedness requires $(p-1)/p$. Equality would require
$p=3$ and zero remaining frequency of $j$. But then the fiber of the
empty set outside $i,j$ would contain exactly the empty set and $\{i\}$
after shifting. Before shifting both $i$ and $j$ had positive frequency,
so this fiber originally contained at least three sets by downward
closure, impossible. Finally, no shift can produce a ball on all
remaining coordinates from a nonball, since the number of supports of
each size is preserved.

## Boundary exchange

Take the **first** coordinate, of largest weight $w=w_1\ge2$.
Write $A_0,A_1$ for the sections omitting and containing $1$ respectively,
with $1$ erased, and similarly for $B$. Set
$$
 D=A_0\setminus A_1,\qquad E=B_0\setminus B_1.
$$
Both are nonempty. Use subscripts on $D,E$ for layers of fixed size.

**Lemma.** There are integers $a,b\ge0$, with $a+b=t$, such that
$D=D_a$, $E=E_b$, and
$$
 W(D)\ge (w^2-1)W(A_1),\qquad W(E)\ge (w^2-1)W(B_1).
$$

If $S\in A_0,T\in B_0$ have $|S\cup T|=t$, then $S\in D,T\in E$
and $S,T$ are disjoint. Indeed, any overlapping element could be
shifted to $1$ on one side, strictly increasing the union size.

Thus one may add all $D_i$ to $A_1$ and delete $E_{t-i}$ from $B_0$.
The new pair still obeys the union bound, since $A_0$ already satisfies
the stronger bound $t-1$ against $B_1$. The reverse operation, adding
$E_{t-i}$ to $B_1$ and deleting $D_i$ from $A_0$, is equally valid.
With $x=W(D_i)/W(A)$ and $y=W(E_{t-i})/W(B)$, maximality gives
$$
 (1+wx)(1-y)\le1,\qquad (1+wy)(1-x)\le1.
$$
Consequently $x\ge wy/(1+wy)$ and $y\ge wx/(1+wx)$. Substitution
gives either $x=y=0$ or $x,y\ge1-1/w$. Two nonempty layers would force
$w=2$, $A_1=B_1=\varnothing$, and each layer to have half the mass.
But then $D=A_0$ is a down-set with two layers, containing the empty set
and at least one singleton of weight at least two, a contradiction.
This proves the single-layer conclusion. The stated bounds follow from
$W(A)=W(D)+(w+1)W(A_1)$ and its analogue for $B$.

## Comparing the radii

If $A_1$ contains a set $U$ of size $a$, every $T\in E$ intersects
$U$, since otherwise $(U\cup\{1\})\cup T$ has size $t+1$.
Delete one element in $T\cap U$ for each such $T$. The resulting
$(b-1)$-set belongs to $B_1$ since $E$ has only layer $b$.
Each image has at most $a$ preimages of weight at most $w$ times its
own weight. Thus $b>0$, $W(B_1)>0$ and
$$
 (w^2-1)W(B_1)\le W(E)\le awW(B_1).
$$
Hence $a\ge w$. When $a<w$, downward closure and the lemma now imply
$A$ contains only sets of size at most $a$. The same holds for $B$ if
$b<w$.

Exchange sides to arrange $a\le b$. If the remaining length is $r+t$, the largest
remaining alphabet has size $w+1\ge q_{r+t}$. Thus $a+b=t\le 2w-1$
by the hypothesis, or trivially if $t=0$. Thus $a<w$. If $b<w$ as well, maximality gives the
full balls on all remaining coordinates, a contradiction.

Suppose $b\ge w$. Write $e_i$ for the elementary
symmetric function of all remaining weights and $F_i=\sum_{j\le i}e_j$.
The lemma gives
$$
 W(A)W(B)\le F_a\frac{w}{w-1} e_b.
$$
If $a\le w-2$, Newton's inequalities imply
$$
 \frac{F_{a+1}}{F_a}\frac{F_{b-1}}{e_b}
 \ \ge\ \frac{e_{a+1}}{e_a}\frac{e_{b-1}}{e_b}
 \ \ge\ \frac{b(n-a)}{(a+1)(n-b+1)}
 \ >\ \frac{w}{w-1}.
$$
Indeed $F_{a+1}/F_a\ge e_{a+1}/e_a$ follows by summing
$e_{j+1}\ge(e_{a+1}/e_a)e_j$ over $0\le j\le a$. The two full balls
of radii $a+1,b-1$ therefore improve the product, a contradiction.

It remains to consider $a=w-1$, $b=w$. For $w=2$ this follows from
Pach and Tardos, Theorem 8, since $t=3$. Take $w\ge3$. If $B_1$ has
no $b$-set, again both sides are balls by maximality. Otherwise fix a
$b$-set $U\in B_1$, so every set in $D$ meets $U$. Let $H$ consist
of sets in $A_1$ meeting $U$, and write $L=\sum_{j>1}w_j$.

Distribute the weight of each $S\in D$ equally among the sets obtained
by deleting one element of $S\cap U$. Each image lies in $A_1$ and
receives at most $w^2$ times its weight. An image in $H$ receives at
most $w(w-1)/2$ times its weight since there are at most $w-1$ possible
deleted elements and each preimage distributes to at least two images.
Thus the lemma gives
$$
 W(H)\le \frac{2W(A_1)}{w(w+1)}.
$$
On the other hand each $S\in D$ admits at least $a-1$ deletions
retaining a hit on $U$. Each such image receives at most $L$ times
its own weight if charged the full weight of every preimage. Thus
$$
 L\ge (a-1)W(D)/W(H)\ge (a-1)(w^2-1)w(w+1)/2.
$$
Since $D$ meets $U$, $W(D)\le w^2 e_{a-1}$. Counting extensions
gives $a e_a\ge (L-aw)e_{a-1}$. Consequently
$$
 \frac{W(D)}{e_a}\le \frac{aw^2}{L-aw}
 \le \frac{1}{(w^2-1)(w+1)/(4w)-1/w}
 \le \frac{3}{7}<\frac49,
$$
where $(a-1)/a\ge1/2$ and the middle denominator increases for
$w\ge3$. Yet testing full balls gives
$e_a e_b\le W(A)W(B)\le (w/(w-1))^2 W(D)e_b$,
a contradiction. $\square$
