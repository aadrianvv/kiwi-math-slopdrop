# Strict monotonicity of symmetric rendezvous on complete graphs

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r487.md). This is not peer review or formal verification.

This addresses [Anderson and Weber (1990), §5 conjecture (1), p. 851](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=13). The argument includes two finite calculations. Standalone exact replays: [tested-pair boards](check_boards.cpp) and [rational inequalities](check_margins.py).

## 1. Statement and comparison with earlier work

On $n$ locations both players independently follow the same randomized strategy, with no common labelling or communication before meeting. Each may stay or visit any other location at each step. Equivalently they sample independent private words from one law on $[n]^{\mathbb N}$, with an independent uniform bijection identifying the two alphabets. Indeed the players can sample their moves in advance along the history of no meeting. See Anderson–Weber, pp. 840–841.

Let $M_n$ be the infimum of the expected first meeting day, counting the first visits as day one, and $R_n$ the optimal mean **additional** time given distinct first locations. The first pair matches with probability $1/n$ for every law, so
$$
 M_n=1+(1-1/n)R_n \qquad(n\ge2).
$$
The latter game is equivalently played from distinct homes: one can canonically name the first private label home, and the relative labelling is uniform subject to distinct homes. [Weber's three-location paper, pp. 1, 12](https://www.statslab.cam.ac.uk/~rrw1/research/K3%20revised.pdf#page=12) uses this convention and also poses the monotonicity question.

**Theorem.** For every $n\ge3$,
$$
 M_n>M_{n-1},\qquad R_n>R_{n-1}.
$$
Also $M_2>M_1$. Both consecutive differences have limit inferior at least $1/6$; more precisely each is at least $1/6-O((\log n)/n)$. We do not claim optimality of this lower bound.

[Du, §7, Theorems 7.1–7.2](https://arxiv.org/pdf/2612.11388#page=26) gives a divisibility comparison and a short-horizon one. [Long's source register](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/PROBLEMS.md) and [finite checks](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/ordinary-attempts.md) record strict meeting-day comparisons through six locations. [Long, Theorem 1](https://hexagonmath.org/pdf/2612.01001v1#page=1) establishes convergence of $M_n/n$. Neither convergence nor [nearby-size continuity bounds](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/size-continuity.md) imply the sign of individual successive differences. We use no numerical lower bound on the limiting coefficient or finite optimal values. [Cembrano–Fischer–Klimm, *Faster Symmetric Rendezvous I*, v4, p. 2](https://arxiv.org/pdf/2604.02058v4#page=2) still identify the consecutive-size question as open. Their [finite-size strategy improvement](https://arxiv.org/abs/2604.02058v4) and [asymptotic strategy improvement](https://arxiv.org/abs/2612.13935) address different Anderson–Weber conjectures.

The transfer here independently **merges a uniform pair of labels** on each side. This is not the pathwise balanced-map coupling for divisibility: a merger can increase survival for some boards, e.g. a tested $2\times(n-1)$ rectangle. We bound the loss when it occurs and pay for it by the unavoidable improvement at earlier prefixes.

## 2. Two kinds of merged matching

Fix two words and a prefix. Its board $E\subseteq[n]\times[n]$ consists of the distinct pairs tested on the successive days in that prefix. Write $m=|E|$. For a uniform bijection $\pi$ from rows to columns, let $N$ be the number of edges of $E$ in the matching, and $S=\Pr(N=0)$.

To transfer the word law from $n$ to $n-1$, each player independently samples the original private word, identifies a uniformly chosen unordered pair in its alphabet, and labels the resulting $n-1$ symbols uniformly on the new locations. Use the **same** identification throughout the word. Let $S'$ be the new survival probability for our fixed pair of words, averaging the mergers and relative labelling. Put
$$
 K=n(n-1)^2,\qquad D=K(S-S').
$$

Here is a coupling for computing $S'$. Independently of $\pi$, pick a uniform row $i$; independently choose $k,p$ uniformly among the other rows, allowing $k=p$. Merge rows $i,k$ and columns $\pi(i),\pi(p)$. When $k=p$, match these two doubletons. When $k\ne p$, match the row doubleton to column $\pi(k)$ and row $p$ to the column doubleton. Keep the matching at all other rows. This indeed gives the desired law: the independent row and column permutation symmetries act transitively on the outcomes of each kind, and the probability that the two doubletons are matched is $1/(n-1)$, just as under independent private mergers and uniform relative labelling. In particular no common randomness is required by the two players.

Call $k\ne p$ the triple case and $k=p$ the double case. With the corresponding conditional survivals $S'_3,S'_2$, write
$$
 A=n(n-1)(n-2)(S-S'_3),\qquad
 B=n(n-1)(S-S'_2),\qquad D=A+B .                                  \tag{1}
$$
These quantities depend on the board. We will work at $n\ge4$ except where otherwise specified.

For a fixed $\pi$ write $x_{uv}=\mathbf1_{\{(u,\pi(v))\in E\}}$, and let $d_i=\sum_v x_{iv}$, $e_i=\sum_u x_{ui}$ and $h_i=\sum_v x_{iv}x_{vi}$. Only the match at row $i$ can disappear, and then only in the triple case. The newly tested cross pairs are $x_{ik}$ and $x_{pi}$ (both must be zero for survival). For $N=0$ the numbers of choices with given $i$ that spoil survival in the triple and double cases respectively are
$$
 (n-2)(d_i+e_i)-d_i e_i+h_i,\qquad d_i+e_i-h_i .                    \tag{2}
$$
In particular $B\ge m S$. If $N=1$ with unique match at $i$, let
$$
 C=\#\{u:x_{iu}=x_{ui}=0\}.
$$
The triple choices that restore survival number $(n-d_i)(n-e_i)-C$, excluding the $k=p$ choices. When $N>1$ there is no change. Formulae (1)–(2) thus give integer counts after multiplication by $n!$.

## 3. Controlling three-letter losses on sparse boards

Write $\mathbb E_0 Z=\mathbb E[\mathbf1_{\{N=0\}} Z]$ and similarly $\mathbb E_1$. On $N=1$ call a restoring triple **blocked** if $x_{kp}=1$. Write $T$ for the number of blocked triples (the unique matched row $i$ is fixed). We claim
$$
 A\ \ge\ (n-2)mS-\mathbb E_1 T,\qquad
 \mathbb E_1 C\le mS .                                               \tag{3}
$$

For an unblocked restoring triple replace the images of $i,k,p$ by $\pi(k),\pi(p),\pi(i)$ respectively. This gives a no-match permutation $\sigma$. In the notation $x,d,e,h$ now computed at $\sigma$, the original hit requires $x_{ip}=1$, and the old nonhit at $k$ requires $x_{ki}=0$. Given $i,p$ there are at most $n-2-e_i+x_{pi}$ possible $k$, since $k\ne i,p$. The three indices determine the original permutation. Thus at each $\sigma$ the charge is at most
$$
 \sum_i\big((n-2)d_i-d_i e_i+h_i\big).
$$
Subtracting this from the triple expression of (2) proves the first bound. For the second, each of the $C$ swaps of images at $i,u$ gives a no-match permutation. The original hit edge identifies both $i$ and $u$ in the new permutation, proving the bound by counting preimages.

Two observations control $T$. First, distinct blocked triples for one permutation give distinct edges $(k,\pi(p))$ outside the hit row and column. Since $C\ge n+1-d_i-e_i$,
$$
 T\le m-d_i-e_i+1\le m-n+C.                                       \tag{4}
$$
Second, if either $x_{ki}$ or $x_{ip}$ is zero in a blocked triple then $C\ge1$, by using $k$ or $p$ respectively. Otherwise the rows $i,k$ and columns $\pi(i),\pi(p)$ form a fully tested rectangle.

**Rectangle charge.** Suppose $m\le 2n-4$. We have
$$
 \mathbb E_1 T\ \le\ \mathbb E_1[T\min(C,2)].                        \tag{5}
$$
Nonrectangular triples already receive at least one unit each. Group the rectangular ones across permutations as follows. Fix the two rectangle rows and two rectangle columns as unordered pairs, the outside row $p$, the outside column $\ell=\pi(k)$, and the matching on the remaining $n-3$ pairs. There are exactly four orientations: choose the hit row and hit column within the rectangle, match the other rectangle row to $\ell$, and match $p$ to the other rectangle column. All four choices work, because $\ell$ is untested against both rectangle rows and $p$ against both rectangle columns, and all remaining matched pairs are untested. This gives a partition of the counted rectangular triples, each with the same weight.

For each of the $n-3$ remaining matched pairs $(z,w)$ count the tested edges from the two rectangle rows to $w$ and from $z$ to the two rectangle columns. The sum is at most $m-4\le 2(n-3)-2$. Hence some pair has count zero, or at least two pairs have count one. A pair of count zero contributes one swap to $C$ in all four orientations. Each pair of count one contributes one swap in two orientations; counting two such pairs gives four units even if the two pairs favor the same two orientations, because the cap is two. Thus the sum of $\min(C,2)$ over each group is at least four, proving (5).

By (4), $T\le n-4+C$ in this range, so $T\min(C,2)\le(n-2)C$ (check $C=0,1,\ge2$ separately). Equations (3) and (5) give
$$
 A\ge0\quad(m\le 2n-4).                                           \tag{6}
$$
Two useful refinements for $n\ge7$ are
$$
 \begin{array}{ll}
 D\ge(n-2)m S & (m=n),\\
 D\ge(n-4)m S & (m=n+1).
 \end{array}                                                       \tag{7}
$$
Indeed for $m=n$ we have $T\le C$; for $m=n+1$ we have $T\le C+1$ and $T\min(C,2)\le3C$. Use (3), (5) where needed, and $B\ge mS$.

## 4. The early gain

For $n\ge6$ and $m\le n$ we prove
$$
 D\ge m(n-m).                                                      \tag{8}
$$
Let $N'$ count the matches among the $m$ original edges after merging, counting each original edge even when several project to the same pair. For an integer $v\ge0$ set $f(v)=0$ for $v\le2$, and $f(v)=\binom{v-1}2$ for $v\ge3$. Then
$$
 \mathbf1_{\{v=0\}}=1-v+\binom v2-f(v).
$$
Each individual edge has its matching probability increased by $1/[n(n-1)]$. The joint matching probability of any two distinct edges increases by at most $2/K$. Indeed for two sharing one endpoint the new probability is $u/(n-1)=2/K$, with $u=2/[n(n-1)]$ the probability of merging a specified pair. For two disjoint edges the change is
$$
 \frac{(1-u)^2}{(n-1)(n-2)}+\frac{u^2}{n-1}-\frac1{n(n-1)}
 =\frac2{n^2(n-1)}.
$$
It remains to show $\mathbb E f(N')\ge\mathbb E f(N)$, since then $D\ge m(n-1)-2\binom m2$.

In the coupling of §2 remove the pivot hit first if it disappears, losing at most $(N-2)_+$, and only if $i$ was hit and $k\ne p$. Each newly added hit then earns at least $(N-\mathbf1_{\{x_{ii}=1\}}-1)_+$ by convexity of $f$ on the integers. For each unhit edge $a$ let $L_a$ be the number of hits disjoint from it. It can be added in two ways, via the $x_{ik}$ or the $x_{pi}$ test, each with probability $1/[n(n-1)]$, never both for that same edge. In either case the pivot matched pair shares an endpoint with $a$, so $N-\mathbf1_{\{x_{ii}=1\}}\ge L_a$. Hence
$$
 n(n-1)\mathbb E[f(N')-f(N)]\ge
 2\mathbb E\sum_{a\ {\rm unhit}}(L_a-1)_+
 -(n-2)\mathbb E[N(N-2)_+] .                                      \tag{9}
$$
Use $(v)_j$ for the falling factorial. The final expectation is at most $\mathbb E (N)_3/2$. For the other term, $(L_a-1)_+\ge (L_a)_2/N$ (zero if $N=0$). Thus we can count ordered triples of pairwise disjoint edges, giving weight $1/N$ on the event that the first two hit and the third misses. For any such triple this event has probability $(n-3)/(n)_3$. Conditional on it, the expected $N$ is at most
$$
 2+(m-3)/(n-3)\le3 :
$$
after fixing two hits another edge has chance at most $1/(n-2)$ of hitting, and the conditioning on the third missing divides this upper bound by $(n-3)/(n-2)$. Jensen's inequality gives conditional mean weight at least $1/3$. Since the number of ordered disjoint triples divided by $(n)_3$ is $\mathbb E (N)_3$, the right side of (9) is at least
$$
 \left(\frac{2(n-3)}3-\frac{n-2}2\right)\mathbb E (N)_3\ge0 .
$$
This proves (8).

## 5. Finite boards and the late loss

Here and below a full row or column forces both survivals to vanish, even after merging. For $n=4,5,6$ we need the following exact finite counts. The minima in the last column are for boards **without** a full row or column, in order $m=1,\ldots,2n-3$. The middle minimum holds for all boards, separately for each of $A$ and $D$.

| $n$ | boards enumerated | $n!\min A=n!\min D$ | $n!\min D$ by $m$, no full line |
|---|---:|---:|---|
|4|420|$-24$|72, 96, 72, 48, 28|
|5|10226|$-144$|480, 720, 720, 480, 432, 216, 120|
|6|661374|$-960$|3600, 5760, 6480, 5760, 3600, 3360, 2784, 1152, 624|

Here is the entire enumeration rule, implemented in [the C++ replay](check_boards.cpp). Regard a board as a list of binary rows with the leftmost column most significant. Require nonincreasing row sums, nonincreasing binary row values within ties of row sum, and lexicographically nonincreasing columns read top to bottom. Every board has such a representative: first sort by row sums, then take the lexicographically greatest row-major array among all column permutations and permutations of rows of equal sum. An inversion in either required order could be swapped to increase the array. Generate all lists by appending each possible row satisfying the order and maintaining the column order on each prefix (only previously tied columns require checking). Multiple representatives do not affect minima. Loop over all $n!$ permutations using (2) and the unique-hit count immediately after it in §2, adding the losses for $N=0$, subtracting the restorations for $N=1$ and adding zero otherwise. Thus there is no optimization oracle or numerical approximation in this table.

For larger sizes the **pure triple** part of (1) has the exact minor identity
$$
 A(E)=\frac1{n(n-3)}\sum_{(u,v)\notin E} A(E_{-u,-v}) ,              \tag{10}
$$
where the minor deletes row $u$ and column $v$. Indeed in the triple coupling mark one of the $n-3$ untouched rows uniformly. That row and its image are uniform among all $n^2$ pairs. A tested marked pair makes both survivals zero; otherwise, removing the marked pair leaves exactly the triple coupling one size lower. Apply the two normalizing factors of (1).

Put $c_6=4/3$ and for $n\ge7$ put
$$
 c_n=\frac{n^2-2n+3}{n(n-3)}c_{n-1}.
$$
The table, (6) and (10) give $A\ge-c_n$ by induction: a negative value requires $m\ge 2n-3$, so at most $n^2-2n+3$ terms occur. Consequently $D\ge-c_n$ as well. This linear-size loss bound is useful because (1) is normalized by a cubic. In fact $c_8<3$ and $c_n\le n-5$ for $n\ge8$, by $(n^2-2n+3)(n-6)\le n(n-3)(n-5)$.

## 6. Summing along prefixes

For each $n\ge4$ define $a_n$ (first possible negative level), $b_n$ (loss bound), and $u_n$ (extra gain before that level) by
$$
\begin{array}{c|ccc}
 n & a_n& b_n& u_n\\ \hline
 4,5,6 & 2n-2 &2(n-2)/n &76/24,\ 768/120,\ 7920/720\ \text{respectively}\\[2pt]
 n\ge7 &2n-3 & c_n &
 \displaystyle\frac{(n-2)^2}{n-1}
   +\frac{(n-4)(n+1)(n-3)}{n(n-1)} .
\end{array}                                                       \tag{11}
$$
We have $D\ge0$ below level $a_n$ and $D\ge-b_n$ always. At $m=1,\dots,n-1$ the lower bounds $D\ge m(n-m)$ follow from (8) and the table. Also, for any sequence of boards without full lines through $m=a_n-1$ the sum of the lower bounds at levels $m=n,\ldots,a_n-1$ is at least $u_n$. For $n\le6$ use the table. For $n\ge7$ just use (7) at $m=n,n+1$ with
$$
 S\ge\frac{n-2}{n(n-1)}\quad(m=n),\qquad
 S\ge\frac{n-3}{n(n-1)}\quad(m=n+1)                               \tag{12}
$$
when there is no full line.

To check (12), let $d$ be the largest row or column degree. Conditioning on the match at this line gives the lower bound
$$
 \frac{n-d}{n}\left(1-\frac{m-d}{n-1}\right)
$$
by a union bound on the remaining edges. For $m=n$ and $2\le d\le n-1$ this suffices by concavity in $d$ and the two endpoints; likewise at $m=n+1$ for $3\le d\le n-1$. For the remaining cases $d\le2$, at least $\binom m2-m$ unordered pairs of edges are disjoint. In inclusion-exclusion through triples the triple term is at most $(m-2)/(3(n-2))$ times the pair term by counting extensions. Hence
$$
 S\ge1-\frac mn+
 \left(1-\frac{m-2}{3(n-2)}\right)\frac{\binom m2-m}{n(n-1)} .
$$
For $n\ge7$ the parenthesis is at least $3/5$, giving both required bounds.

For a fixed pair of original words, put $m_t,s_t,s'_t$ for prefix edge count and the two survival probabilities after $t$ visits. Write $g_n=\sum_{j=1}^{n-1} j(n-j)=n(n^2-1)/6$. For integer $H\ge a_n$,
$$
 \sum_{t=0}^{H-1}(s_t-s'_t)+s_H
 \ge \frac{g_n+\min\{0,u_n-b_n(H-a_n)\}}{K}.                        \tag{13}
$$
Indeed $m_t$ starts at zero and increases by at most one per step. Having any negative prefix requires reaching $a_n$, hence having passed all levels $1,\ldots,a_n-1$ without ever acquiring a full line (which would preclude all subsequent losses). The sequence gets both the early and extra gains, and at most $H-a_n$ prefixes can cost $b_n$. If no prefix is negative we need only the early gains. Any missed levels among $1,\ldots,n-1$ number at most $(n-m_H)_+\le ns_H$ by the union bound; each costs at most $n^2/4$, so the missing sum is at most $K s_H$.

## 7. From the comparison to the two strict inequalities

For any symmetric strategy at size $l$ let $P_t$ be its survival after $t$ visits and $Q_H=\sum_{t=0}^{H-1}P_t$. Restarting at a fixed horizon $H$ with a fresh near-optimal strategy, independently relabelled by each player, gives $M_l\le Q_H+P_H M_l$. Thus $M_l-Q_{H+1}\le (1-1/M_l)(M_l-Q_H)$ and
$$
 Q_H\ge M_l\big(1-(1-1/M_l)^H\big).
$$
This is the geometric truncation principle; see also [Du, §13](https://arxiv.org/pdf/2612.11388#page=35) and [Long's comparison note](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/size-continuity.md).

Average (13) over independent words at size $n$. The original mean includes the entire left-hand original survival sum through $H$; the transferred strategy at size $n-1$ satisfies the last truncation bound. Taking the infimum, for any upper bound $b\ge M_{n-1}$ we obtain
$$
 M_n-M_{n-1}\ge
 \frac{g_n+\min\{0,u_n-b_n(H-a_n)\}}{K} - b(1-1/b)^H .              \tag{14}
$$
We will show that the right side is strictly greater than $(b-1)/(n(n-2))$, which suffices also for $R_n>R_{n-1}$ by the identity of §1.

For $n\ge128$ take $b=n-1$ (uniform independent visits) and $H=\lceil3(n-1)\log n\rceil$. Using $b_n\le n-5$, the right side is at least
$$
 \frac16-\frac{3\log n}{n-1}-\frac1{(n-1)^2}-\frac1{n^2}>\frac1n.
$$
The last inequality holds at 128 using $\log128<5$ and the subtracted terms and $1/n$ decrease thereafter. This gives both asymptotic assertions too.

For $4\le n\le127$, take $H=5n-11$ for $n\le24$ and $H=7n$ otherwise. For the size $l=n-1$ upper bound use the Anderson–Weber strategy at fixed wait probability $p=1/4$. After the first day, from distinct homes run independent blocks of length $j=l-1$, waiting at home or touring all other locations in uniform random order. Set $d_h=\sum_{r=0}^h(-1)^r/r!$ and put
$$
 F=d_j+d_{j-1}/j,\qquad
 L=\sum_{r=0}^{j-1}\frac{(-1)^r(j-r)^2}{j(r+1)!}.
$$
These are the two-tour block failure probability and capped mean duration. Indeed at any specified $r$ steps both tours coincide with probability $(j-1)_r/(j)_r^2$, since the two tours have $j-1$ labels in common. Apply inclusion-exclusion through the first $t$ steps with multiplier $\binom tr$, taking $t=j$ for $F$ and summing over $t=0,\ldots,j-1$ for $L$. A mixed block always meets, at a uniform step. Thus take
$$
 b=1+\frac j{j+1}\frac{j p^2+(j+1)p(1-p)+(1-p)^2 L}
 {1-p^2-(1-p)^2 F},
$$
rounded **up** to a multiple of $10^{-6}$. Substituting in (14) with (11) gives, after subtraction of $(b-1)/(n(n-2))$, a margin greater than $1/1000$ in all 124 cases. The least margin is at 7 and floors to 1237 millionths. [The finite arithmetic replay](check_margins.py) uses rational arithmetic only.

Finally $M_1=1$, $M_2\le2$ and $M_2>1$ by the first-day mismatch probability; hence $R_2\le2$. At three locations with distinct homes each prescribed further day along the no-meeting path has unconditional meeting probability at most $1/3$: writing $p$ for the marginal probability of being home it equals $p(1-p)+(1-p)^2/4$ by the independent private labellings. Thus the mean additional time is at least $1+2/3+1/3=2$, with a uniform strict increment: the first four private letters including home agree between the two words with probability at least $3^{-4}$, and conditional on distinct homes the relative permutation is then a derangement with probability $1/2$. This gives $R_3>2$ and $M_3>2$, completing the proof.

Replay from this directory: `g++ -std=c++17 -O3 check_boards.cpp -o check_boards && ./check_boards`, then `python3 check_margins.py`. Both checks use exact arithmetic.
