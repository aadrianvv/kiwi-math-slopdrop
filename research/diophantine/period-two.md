# Counting fixed points of the double fundamental bijection by involutions

**Research draft, 12 December 2026.** [Archer and Laudone, Question 6.1](https://arxiv.org/pdf/2407.06338#page=20) ask how many permutations are fixed by two applications of the fundamental bijection. [Wave 12.2](../../partials/wave-12-2-fundamental-period-two-counterexample/PROOF.md) disproves equality in their proposed recurrence. [He](https://doi.org/10.5281/zenodo.25033302) already gives an exact recurrence via coefficient extraction for all iterates, including two. We focus on the explicit bit complexity and cardinality estimates for two. Here is an exact counting recurrence with an auxiliary partial injection as state, together with a bound on the number of states. A simple recurrence solely in the previous counts, an asymptotic equivalent and a description of all possible indecomposable sizes remain open.

Write $\theta(A)$ for the word obtained by writing every cycle of $A$ starting at its largest element, ordering the cycles by increasing maximum, and removing the parentheses. Put $f_n=\#\{A\in S_n:\theta^2(A)=A\}$. Write $I_j$ for the number of involutions on $j$ letters, including the identity, so $I_0=I_1=1$ and $I_j=I_{j-1}+(j-1)I_{j-2}$ for $j\ge 2$.

**Theorem.** The recurrence below computes $f_n$ exactly, with
$$
f_n\le 2\sum_{1\le a\le b\le n}
\binom{n-1}{a-1}\binom{n-1}{b-1}^{\!2} I_{n-b}
\ \le\ \sqrt{n!}\exp(O(n^{5/6})).
\tag{1}
$$
The bit complexity has the same upper bound, absorbing polynomial factors in the exponential. The essential feature is that each genuine choice of an image pairs two free positions or fixes one of them.

## Two record decompositions and one map

Composition acts right to left. A record is a left-to-right maximum, including the first element. For a set $R\subseteq[n]$ containing 1, start a block at each element of $R$ and let $U_R$ cycle the positions in each block in increasing order. If a word $A$ has precisely record positions $R$, then $\theta^{-1}(A)=A U_R A^{-1}$.

Take a pair $A,B$ satisfying $\theta(A)=B$ and $\theta(B)=A$. Let $R,S$ be their record sets, $U=U_R$, $V=U_S$. Then
$$
B=AUA^{-1},\qquad A=BVB^{-1}.
$$
Put $X=A^{-1}B$. The first equation gives $X=UA^{-1}$ and the second gives $B=XV$. Consequently
$$
A=X^{-1}U,\qquad B=XV,\qquad X^2=UXV^{-1}.
\tag{2}
$$
Conversely the three relations (2), together with the record conditions, suffice. Indeed $X^2V=UX$ implies $A^{-1}B=U^{-1}X^2V=X$, and substitution recovers both conjugations. This test provides a cycle description as well. The cycle lengths of $A$ in standard order are precisely the lengths of the blocks of $S$, and those of $B$ are the lengths from $R$.

## Exact recurrence

Sum over $R,S$ containing 1 with $a=|R|\le b=|S|$, and over strictly increasing choices $c_s\in[n]$ for $s\in S$, with $c_{\max S}=n$. For these parameters initialize the partial injection $P$ by
$$
P(V(s))=c_s\quad(s\in S).
$$
These are exactly the assignments imposed by the prescribed record values of $B$. Each cycle of $V$ now contains an assigned position.

Let $T(P)$ be determined by the following recursion, keeping the parameters fixed. Any assignment conflicting with an earlier one or violating injectivity has value zero.

* If the map is total, count one precisely when (2) holds with $X=P$ and the resulting $A,B$ have record sets $R,S$. Otherwise count zero.
* If the map is partial, choose any unassigned $i$ with $V^{-1}(i)$ assigned. Such a position exists by the initialization. Set $z=U(P(V^{-1}(i)))$. If $z$ is already an image, put $j=P^{-1}(z)$ and return $T(P\cup\{i\mapsto j\})$.
* Otherwise return
$$
\mathbf{1}_{z=i}\,T(P\cup\{i\mapsto i\})
+
\sum_{\substack{j\notin\operatorname{dom}P\\j\ne i}}
T(P\cup\{i\mapsto j,\ j\mapsto z\}).
$$

The answer is the sum of the initial $T(P)$ values with weight two if $a<b$ and weight one if $a=b$. In fact (2) requires $X(X(i))=z$. When $z$ is unused, $j=X(i)$ must be unassigned. If $j=i$, necessarily $z=i$. If $j\ne i$, both assignments in that summand are necessary. This partitions the completions exactly, regardless of the choice of eligible $i$. The weight accounts for exchanging $A,B$, which bijects the cases $a<b$ and $a>b$.

With $d$ unassigned positions, a search has at most $I_d$ terminal branches by the involution recurrence, counting also failed assignments as branches. This proves the first inequality of (1). The depth is at most $n$, hence the number of nodes is at most $(n+1)I_d$. Each node uses polynomial work and counts of polynomial bit length.

## Estimating the number of states

By choosing the fixed points of an involution and pairing up the rest,
$$
I_j\le\sum_{t=0}^j\binom jt\sqrt{(j-t)!}
\le \sqrt{j!}\,e^{\sqrt j}.
$$
Here the number of pairings of $2h$ points is at most $\sqrt{(2h)!}$ by comparing the odd and even factors. Also $n!/(n-b)!\ge(n/e)^b$, since the largest $b$ factors have geometric mean at least $(n!)^{1/n}$.

For $b\le n/2$ each binomial in (1) is bounded by $n^b/b!$. After dividing by $\sqrt{n!}$, the sum in this range is at most
$$
2n e^{\sqrt n}\sum_{b\ge0}\left(\frac{(e^{1/6}n^{5/6})^b}{b!}\right)^3
\le 2n\exp(\sqrt n+3e^{1/6}n^{5/6}).
$$
For $b>n/2$ bound each binomial by $2^n$. The factor $(e/n)^{b/2}$ then makes the normalized contribution $o(1)$. This proves (1).

## Replay and indecomposables

The [C++ implementation](period_two.cpp) counts only pairs with $A$ indecomposable, obtaining counts $d_n$. Indeed $\theta$ preserves direct sums and so does its inverse, by the cycle ordering and record rules. Consequently the two words have identical direct-sum cuts, and $f_0=1$, $f_n=\sum_{i=1}^n d_i f_{n-i}$. For a permutation word a cut after $i<n$ is equivalent to prefix maximum $i$. This gives the extra test in the implementation.

Three early rejection rules reduce the computation.

* In a nontrivial indecomposable word the last position cannot be a record. If the last records of $A,B$ are at $s,t$ respectively, then $X(n)=U(s)$, $X(V(t))=n$ and $X(t)=s$. These follow from (2) at the two maxima and $X^2(V(t))=UX(t)$.
* Each record value must exceed all other entries in its block. In an indecomposable word it must also exceed the ending position of its block unless the block ends at $n$, when the record is $n$. The routine `possible` propagates these lower bounds for the records of $A$ as well as strict increase. The array `top` enforces the record bounds on $B$.
* A choice whose required image $z$ is already attained can be made before any branching choice.

Compile and run from this directory. The code uses zero-based labels, checks all total maps against (2), and independently counts the fixed points by direct iteration on all permutations up to size 10.

```sh
g++ -std=c++17 -O3 -Wall -Wextra period_two.cpp -o /tmp/period_two
/tmp/period_two 15
```

The run gave the following counts. The first eleven totals match Archer–Laudone, and the next two match Wave 12.2.

| $n$ | $d_n$ | $f_n$ |
|---:|---:|---:|
|1|1|1|
|2|1|2|
|3|0|3|
|4|2|7|
|5|0|12|
|6|0|23|
|7|0|41|
|8|0|78|
|9|2|145|
|10|0|271|
|11|0|502|
|12|2|937|
|13|2|1747|
|14|0|3256|
|15|0|6063|

The finite calculation illustrates the recurrence. The bound and its correctness are independent of these values.
