# Quadratic failure at the symmetric rendezvous threshold

Two players independently draw words of length $T$ on $[n]$ from the same
law. An independent uniform permutation identifies their alphabets. They
meet if their letters match under this identification at some time.
Write $F_n(T)$ for the minimum probability of no meeting.

**Claim.** For $0\le T\le 4n$ put $\delta=4-T/n$. There are absolute
positive constants $c,C$ such that, for all sufficiently large $n$,

$$
 c(\delta-C/n)_+^2\le F_n(T)
 \le (\delta/4+O(n^{-1/2}))^2+O(1/\log n).
$$

In particular the limiting failure probability at $\lfloor(4-\delta)n\rfloor$
is $\Theta(\delta^2)$ as $\delta\downarrow0$. This order holds also for
varying $\delta\gg 1/\sqrt{\log n}$. The leading constant and the
optimal strategy throughout the interval remain open.

[Dani, Hayes, Moore and Russell, §5, first question](https://arxiv.org/abs/1609.01582)
ask what happens between $n$ and $4n$. Their Theorem 2 gives a quartic
lower bound in the gap. [Long, D1](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/deadline-attempts.md)
gives lower and upper orders $\delta^{5/2}$ and $\delta$ respectively.
[Long's dilation](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/asymptotic-limit.md)
already gives existence of the limiting curve. Our argument works directly
at finite sizes. It uses the frequent-letter decomposition of Dani et al.
and the distinct mixed tests of [Du, Lemma 2.2](https://arxiv.org/abs/2612.11388).
The key is rigidity of the number of occurrences of each rare letter,
obtained by conditioning on a substantial set of opponents.

## Construction

In the binary construction of Dani et al. take $s=\lfloor(\log_2 n)/2\rfloor$
rows indexed by coordinates, and one column for each binary vector of
length $s$. In row $i$ wait at its home at zero bits. Pair the columns
with bit $i$ set by complementing all other bits. Assign one distinct
nonhome letter to each pair. Use $\lfloor T/2^s\rfloor$ copies with fresh
letters, omitting a copy if necessary to leave room for home. Thus each
row uses $r\ge T/4-O(\sqrt n)$ nonhome letters.

For two different rows, each such letter is played against the opposite
home once. To fail, neither home can match a tested nonhome letter.
The two tests of home partners are independent conditional on distinct
homes, with both partners then uniform on the opposite nonhome letters.
Thus failure is at most $1/n+(1-r/(n-1))^2$ for distinct rows.
Choose rows independently and uniformly, adding $1/s$ for equal rows,
and pad with arbitrary visits.

## A finite survival inequality

A letter is frequent in its own word if it occurs more than $n/10$ times.
There are at most 40 such letters. A visit to one is a wait, and any
other visit is a move. For ordered words $x,y$ let $B(x,y)$ be the
number of times $x$ moves and $y$ waits, divided by $n$. For each
frequent letter $j$ of $y$, let $b_j$ count the distinct moving letters
of $x$ seen opposite $j$, and put

$$
 P(x,y)=\prod_j(1-b_j/n),\qquad Q(x,y)=(P(x,y)-3000/n)_+ .
$$

Conditional on the words, failure is at least
$c_0 Q(x,y)Q(y,x)$ for an absolute $c_0>0$.
Indeed with probability at least $1-1600/n$ there is no match between
frequent letters. Given this event the two lists of frequent partners
are independent uniform injections into the respective rare alphabets,
by counting completions. In either direction independent sampling on all
$n$ letters gives avoidance probability $P$ and violates the injection
or rarity requirement with probability at most $(1600+780)/n$.
Conditioning therefore gives at least $Q$.

The remaining uniform bijection has size $m\ge n-80$ and at most $4n$
forbidden cells of maximum row or column degree $n/10$. Forbid them
one at a time. Among permutations avoiding the previous cells, each
one using the next cell can swap that row with at least
$m-1-2n/10$ others and still avoid all previous cells. The resulting
permutation determines the original by locating the displaced column.
Thus the conditional chance of the new cell is at most $2/n$ for
large $n$. The factor $(1-2/n)^{4n}$ suffices.

## Rigidity on a narrow interval

For a word $x$ let $k_a(x)$ count moves using letter $a$, zero for
frequent or unused letters. Set
$$
 L(x)=n^{-1}\sum_a k_a(x),\qquad D(x)=n^{-1}\sum_a|k_a(x)-2|.
$$
In particular $|L-2|\le D$.

Take **any** word law supported on an interval of $L$ of width $w$.
For independent draws $X,Y$ put
$h=(\mathbb E[P(X,Y)P(Y,X)])^{1/2}$ and $u=w+h$.
We claim that
$$
 \delta\le4u,\qquad \text{some word in the support has }D\le 10^4 u. \tag{1}
$$

Write $B=B(X,Y)$ and $B'=B(Y,X)$. Then $B-B'=L(X)-L(Y)$.
As $P\ge(1-B)_+$ we have
$\mathbb E(1-B)_+\le w+h$. If $p_t$ is the probability of waiting
at time $t$,
$$
 1-\mathbb E B=\delta/4+n^{-1}\sum_t(p_t-1/2)^2.
$$
This proves the first assertion and implies $\mathbb E|1-B|\le2u$.
Crucially, for any conditioning set of words of probability $q>0$,
the same reasoning with two independent conditional draws gives
$$
 n^{-1}\sum_t(p_t^{\rm cond}-1/2)^2\le w+h/q. \tag{2}
$$

We may assume $u\le 1/1000$, since $D\le6$. By symmetry
$\Pr(P(X,Y)\le 8u)\ge 7/16$ (the probability that both exceed $8u$
is at most $1/8$ by the geometric mean bound). Also
$\Pr(|1-B|>16u)\le1/8$. The same statements hold at $u=0$ by
zero expectation. Hence we can fix $x$ and a set of opponents $A$ of
mass at least $1/4$ on which
$$
 P(x,y)\le8u,\qquad |1-B(x,y)|\le16u.
$$

Put $v_j=b_j/n$. Some $v_j>1/2$, since otherwise
$P\ge\exp(-2\sum v_j)\ge\exp(-2(1+16u))>8u$.
All the other factors together are at least
$1-\sum_{i\ne j}v_i\ge1/2-16u$. Thus $v_j\ge1-20u$.
If $N_a(y)$ counts occurrences of moving letter $a$ of $x$ against
**any** wait of $y$, at most $20un$ of these counts vanish, and their
sum is $nB$. Consequently
$$
 n^{-1}\sum_a |N_a(y)-1|\le56u.
$$

Let $S$ consist of times when $x$ moves using a letter with
$k_a(x)\ne2$. By integrality $|S|\le3nD(x)$, since $k\le3|k-2|$
for such $k$. Average over $A$. For each exceptional letter compare
the expected count with $k_a/2$ by summing the bias of the wait
probabilities on its occurrences. The triangle inequality, (2) and
Cauchy–Schwarz give
$$
 D(x)/2\le56u+n^{-1}\sum_{t\in S}|p_t^A-1/2|
 \le56u+\sqrt{12D(x)u}.
$$
This proves (1).

## Summing the intervals

Assume $\delta>0$. Use the central interval $|L-2|\le\delta$, then
the two sides of each annulus
$2^j\delta<|L-2|\le2^{j+1}\delta$, $j\ge0$.
Give the central interval scale $r=\delta$ and each annulus scale
$r=2^j\delta$. Subdivide each region into at most $10^5$ intervals
of width at most $r/40000$, assigning endpoints uniquely.
In each positive-mass interval (1) applied to the conditional law
implies $h\ge r/20000$, using $D\ge|L-2|$ outside the center.

The same lower bound up to a constant holds for
$g=(\mathbb E[Q(X,Y)Q(Y,X)])^{1/2}$ under this law if
$r\ge C/n$. To see this without losing a square root, apply the
whole proof of (1) with $u=w+g+3000/n$. Indeed
$\mathbb E(1-B)_+\le w+g+3000/n$ follows from
$P\le Q+3000/n$ by taking the smaller of the two directional
factors. In (2) the right side becomes $w+g/q+3000/n$.
The probability that both $P$ factors exceed $8u$ is still at most
$1/8$, since both $Q$ factors would exceed $7u$. All later estimates
are unchanged. Hence $g\ge r/40000$ for $C$ sufficiently large.

If $\delta\ge C/n$, summing only same-interval pairs in the survival
inequality gives, with $p_I$ the interval masses,
$$
 F_n(T)\ge c_1\sum_I p_I^2 r_I^2
 \ge c_1/\sum_I r_I^{-2}\ge c_2\delta^2.
$$
Here the argument applies to every common law, and the final sum is
geometric. For smaller gaps the asserted lower bound is zero.
