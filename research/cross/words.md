# A lower bound of two ninths for de Bruijn–Erdős words

**Proposed partial result.** Let $p\ge3$ letters be covered by $m$ words
of length at most $p$, with every ordered pair of letters, including equal
letters, a subsequence in exactly one word. Then
$$
m\ge 2p/9.
$$
This strengthens [Wave 35.6](../../partials/wave-35-6-de-bruijn-erdos-for-words-linear/PROOF.md)
from $p/500$. The exact minimum in [MO 511038](https://mathoverflow.net/q/511038)
remains open here. The [construction with $p-1$ words](https://mathoverflow.net/a/511112)
works for $p\ge5$. [Huynh's answer](https://mathoverflow.net/a/511059)
also gives the distinct-support observation and a lower bound of order
$p^{2/3}$ in its edit. This draft uses the interval argument from Wave 35.6.
The new steps bound the nullity after one interval cut and restrict the
number of words needing a cut to two when all supports are large.

## Supports

Write $A_x$ for the words containing letter $x$ and $r_x=|A_x|$.
The unique word repeating $x$ is its home. In each word containing $x$,
take its closed interval from first to last occurrence. This is a point
away from home. Two letters meet in one or two words. They meet in just
one precisely when their intervals overlap there, in which case both
orders occur there. All endpoints belonging to different letters are distinct.

Every $r_x\ge2$, since a single word containing $x$ would need every
letter as well as a repeat. Supports are distinct. Indeed, repeated
supports would have to be the same pair of words, with the intervals of
the corresponding two letters disjoint in each. Every other letter would
need at least two occurrences across those words, since a single occurrence
would need to lie in both disjoint intervals. The two original letters
require at least three occurrences apiece, exceeding total capacity $2p$.

## Cutting one word

Take any subset $S$ of letters in a word $w$, all with $r_x\ge r\ge3$.
Put $D=\operatorname{diag}(r_x-2)$ and let $G$ be the Gram matrix of
the incidence vectors of $A_x\setminus\{w\}$. Then
$$
G-J=D-H,
$$
where $J$ is all ones and $H$ is the adjacency matrix for overlapping
intervals. Each pair of residual supports intersects in at most one
coordinate. The matrix $G-J$ has at most one negative eigenvalue.

We can delete a clique of at most $(m-1)/(r-1)$ letters to leave
$D-H$ positive semidefinite. If needed, sweep right endpoints to the
first endpoint $a$ where intervals ending at or before $a$ give a
negative direction. Intervals ending strictly before $a$ give a positive
semidefinite block. So do those starting strictly after $a$, since they
are orthogonal in $D-H$ to the block with a negative direction.
These two positive semidefinite blocks are mutually orthogonal.
Delete the intervals through $a$. Their residual supports are disjoint,
which gives the claimed cost.

Call the remaining set $T$. On $T$, $D-H$ has rank at most $m-1$, since
$0\preceq D-H\preceq G$. Each connected component of the overlap graph
has nullity at most one by Perron–Frobenius applied to
$D^{-1/2}HD^{-1/2}$. Every singular component has at least $r-1$ vertices.
Indeed at a maximum entry of a positive kernel vector of $D-H$ the degree
is at least $r-2$. In particular
$$
|T|\le \frac{r-1}{r-2}(m-1),\qquad
|S|\le \left(\frac{r-1}{r-2}+\frac1{r-1}\right)(m-1). \tag{1}
$$

There is a useful extra restriction. Given two adjacent vertices of a
singular component with disjoint residual supports $E,F$, every vertex
of any other component meets both $E$ and $F$ in one coordinate each.
The resulting ordered pairs are distinct by the residual intersection
bound. Hence all other components together have at most $|E||F|$ vertices.

* For $r=3$, either every singular component has size at least three,
  or there is a singular edge on two vertices. In the latter case the
  two diagonal entries of $D$ are both one, so $|E|=|F|=2$. There are at
  most three singular components altogether. Thus
  $|T|\le\max\{3(m-1)/2,m-1+3\}$.
* For $r=4$, either every singular component has size at least five,
  or some singular component has size at most four. In this component
  choose the vertex with largest entry $u$ in a positive kernel vector,
  and let $v$ be the second largest entry. The first vertex has diagonal
  entry in $D$ at most three. It is adjacent to a vertex attaining $v$,
  since if it misses that vertex, at most two neighbors remain and both
  would need entries equal to $u$. Also $2u\le3v$. The chosen neighbor's
  diagonal entry is at most $(u+2v)/v\le7/2$, hence at most three.
  Both residual supports therefore have size at most four.
  At most $1+\lfloor16/3\rfloor=6$ components are singular. Thus
  $|T|\le\max\{5(m-1)/4,m-1+6\}$.

## Small minimum support

First suppose some $r_y=2$. Letters of support size two form a
pairwise intersecting family of distinct pairs, so form a star or a
triangle and number at most $m$. Of the remaining letters, those in
the home of $y$ number at most $5(m-1)/2$ by (1). All others meet
the non-home point of $y$ and have disjoint residual supports of size
at least two, so number at most $(m-1)/2$. This gives $p\le4m$.

Now let $y$ minimize $r_y=r\in\{3,4\}$. Call its words anchors.
Let $C$ bound the number of letters in any one anchor. Count the letters
other than $y$ with weight one at the home anchor and half at every
other anchor they use. Only letters using just one non-home anchor
are undercounted. For each such anchor they have pairwise disjoint
supports outside the anchors, each of size at least $r-1$. There are
at most $m-r$ such letters in total. Hence
$$
p\le 1+\frac{r+1}{2}(C-1)+\frac{m-r}{2}. \tag{2}
$$

For $r=3$ we have $C\le 2(m-1)$ when $m\ge7$ by the improved bound on
$T$ plus the clique cost. For $m\le6$ use $C\le5(m-1)/2$ from (1).
Both give $p\le9m/2$ by (2).

For $r=4$ and $m\le13$ use $C\le11(m-1)/6$ from (1), giving
$p\le(61m-97)/12\le9m/2$. For $m\ge14$ the improved bound gives
$C\le\max\{19(m-1)/12,4(m-1)/3+6\}$. Substitution in (2) gives
$p\le\max\{(107m-179)/24,(23m+49)/6\}\le9m/2$.

## Large minimum support

Suppose now that all supports have size at least five. Choose letters
$y,z$ of smallest and second smallest support, with $s=r_z\ge5$.
Discard $y$. Only the at most two words in $A_y\cap A_z$ are exceptional.
Apply the cut above to each exceptional word among the remaining letters,
discarding at most $2(m-1)/(s-1)$ letters altogether. Positive
semidefiniteness survives further restrictions.

Let $q$ letters survive and let $B$ be the incidence matrix of their full
supports, with words indexing rows. Put $W=\operatorname{diag}((r_x-2)^{-1/2})$
and
$$
K=W(B^\top B-2J)W.
$$
Its diagonal is one. Its off-diagonal entries vanish except for overlapping
intervals, where they are $-1/\sqrt{(r_x-2)(r_u-2)}$ for the pair $x,u$.
Every overlap belongs to a unique word. The number of positive eigenvalues
is at most $m$, so Cauchy–Schwarz on the positive eigenvalues gives
$q^2\le m\|K\|_F^2$.

At each exceptional word, on the surviving letters there, the normalized
overlap matrix $M=D^{-1/2}HD^{-1/2}$ satisfies $I-M\succeq0$.
As $M$ is symmetric and nonnegative, all eigenvalues have absolute value
at most one. Thus its squared Frobenius norm is at most its order,
at most $(s-1)(m-1)/(s-2)$ by the bound on $T$.

In any other word $w$ choose an absent letter from $y,z$. Its support
has size at most $s$. Charge each overlap in $w$ to its later left
endpoint, say that of $x$. At this point all $k$ earlier active
intervals are home intervals, and the $k+1$ letters including $x$
have disjoint supports outside $w$. They all have to meet the absent
letter. Each earlier active letter must do so twice unless it uses
the absent letter's home, since its own home is $w$. At most one can
use that home. Counting also at least one meeting for $x$ gives
$2k\le s$. Consequently the total squared off-diagonal contribution
from ordinary words, counting both orders, is at most
$$
\sum_x \frac{2\lfloor s/2\rfloor r_x}{(s-2)(r_x-2)}
\le \frac{2\lfloor s/2\rfloor s}{(s-2)^2}q\le\frac94q.
$$
The last inequality follows directly for $s=5$ and from
$s/(s-2)\le3/2$ for $s\ge6$.

Combining the diagonal and the two types of words gives
$$
q^2\le m\left(\frac{13}4q+\frac83m\right).
$$
Thus $q<4m$, and integrality gives
$p\le q+1+2(m-1)/(s-1)\le4m+(m-1)/2$.
This completes the proof.
