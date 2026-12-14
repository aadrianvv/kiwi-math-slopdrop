# Eventually positive consecutive differences in symmetric rendezvous

**Proposed proof.** This is a partial answer to [Anderson and Weber (1990), §5 conjecture (1), p. 851](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=13). It gives a positive constant lower bound for the gap at **every sufficiently large size**, not a check of the remaining finite range.

## 1. Result and prior comparisons

On $n$ locations both players independently follow the same randomized strategy, with no common labelling or communication before meeting. Each may stay or visit any other location at each step. Equivalently they sample independent private words from one law on $[n]^{\mathbb N}$; the identification of the two alphabets is an independent uniform bijection. Indeed one may sample the moves along the entire history of no meeting in advance. Let $M_n$ be the optimal mean first meeting day, counting the first visits as day one. Let $R_n$ be the optimal mean **additional** time given distinct first locations. The first pair matches with probability $1/n$ for every law, so
$$
 M_n=1+(1-1/n)R_n .
$$
This also gives the game starting from two distinct homes: one can canonically name the first private label home, and the relative labelling is uniform subject to distinct homes. See [Weber's three-location paper, pp. 1, 12](https://www.statslab.cam.ac.uk/~rrw1/research/K3%20revised.pdf#page=12) for the latter formulation and the monotonicity question.

**Theorem.** As $n\to\infty$,
$$
 M_n-M_{n-1}\ \ge\ \frac16-O\!\left(\frac{\log^3 n}{n^{1/3}}\right),\qquad
 R_n-R_{n-1}\ \ge\ \frac16-O\!\left(\frac{\log^3 n}{n^{1/3}}\right).
$$
No optimality of the constant is asserted.

[Du, §7, Theorems 7.1–7.2](https://arxiv.org/pdf/2612.11388#page=26) gives a divisibility comparison and a short-horizon one. [Long's source register and finite checks](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/PROBLEMS.md) record strict meeting-day comparisons through six locations. [Long, Theorem 1](https://hexagonmath.org/pdf/2612.01001v1#page=1) establishes convergence of $M_n/n$; neither convergence nor the [nearby-size continuity bounds](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/size-continuity.md) give the sign of individual successive differences. The same applies to effective estimates for the limiting coefficient. We need no numerical bounds on that coefficient. The high/low usage distinction is related to the sparse-visit decomposition of Du and Long, but here we keep a first-order gain under a one-letter deletion, not a zeroth-order survival approximation.

## 2. A private one-letter deletion

Fix a horizon $L=\lceil 5n\log n\rceil$ and put $D=\lceil n^{2/3}\rceil$. In each private word of length $L$ call a letter light if it occurs at most $D$ times, including unused letters; otherwise it is heavy. Delete a uniformly random **light letter** from the alphabet. Retain the time slots. At each occurrence of the deleted letter independently substitute a uniform surviving letter. Relabel the surviving alphabet uniformly on the $n-1$ physical locations. Both players do this independently, including sampling their length-$L$ words from the original common law. This implements a symmetric strategy at size $n-1$; it uses no shared randomness.

Fix two original words, and in a prefix of length $t\le L$ let $E$ be the set of distinct tested pairs of letters. Regard it as a bipartite graph, left letters called rows and right letters called columns. Let $m=|E|$, and let $d_i,e_j$ be the row and column degrees. Write $I,J$ for the light rows and columns from the **whole** words, with $A=|I|=n-a$ and $B=|J|=n-b$. Thus
$$
 a,b\le L/D,\qquad m\le L,\qquad d_i,e_j\le D\quad(i\in I,j\in J).
$$
Write $m_{LL},m_{HH}$ for the numbers of edges with both endpoints light, respectively both heavy. Let $S$ be the original probability of no meeting through this prefix, and $S'$ the corresponding probability after the deletion, averaging all new random choices and the relative labelling. We show, uniformly in the two words and the prefix,
$$
 S'\le S-\frac{mS}{n^2}
       + O\!\left(\frac{\log^2 n}{n^{4/3}}\right).                 \tag{1}
$$

### 2.1. Counting the possible surviving matchings

Given deletions $i,j$, the relative labelling is a uniform bijection of the remaining rows to the remaining columns. Equivalently it is the restriction of a uniform permutation $\pi$ of size $n$ conditioned on $\pi(i)=j$. Use this identity just for counting; the players never coordinate their deletions.

For an unconditioned $\pi$ put $N=|\{i:(i,\pi(i))\in E\}|$. In the count for deletions $i,j=\pi(i)$, a match at any other permutation edge precludes survival. Thus either $N=0$ or $N=1$ with the unique matched edge equal to $(i,j)$. In the latter case discard any further tests for an upper bound. In the former case there is no occurrence of $(i,j)$ in the prefix. At least $d_i+e_j$ slots have precisely one letter replaced, each giving a fresh independent chance $1/(n-1)$ of meeting conditional on the surviving bijection. It follows, with $r=1-1/(n-1)$, that
$$
 S'\le \frac{n}{AB}\left[
 \mathbb E\left(\mathbf 1_{\{N=0\}}
    \sum_{i\in I:\,\pi(i)\in J} r^{d_i+e_{\pi(i)}}\right)
    +\Pr(N=1,\ \text{unique match light-light})\right].             \tag{2}
$$
Here $1/(AB)$ is the private deletion weight and $n$ undoes the conditioning.

For each permutation with unique match $(i,j)\in I\times J$, interchange the images of $i$ and a row $k$ with $(k,j)\notin E$ and $(i,\pi(k))\notin E$. There are at least $n-d_i-e_j\ge n-2D$ choices, each producing a permutation with no matches. Conversely from a no-match permutation and a proposed original edge $(i,j)$ one recovers $k$ as the current inverse image of $j$ and hence the original permutation. Therefore
$$
 \Pr(N=1,\ \text{unique match light-light})\le S\,\frac{m_{LL}}{n-2D}.
 \tag{3}
$$
We use sufficiently large $n$ throughout.

### 2.2. The gain from replacement

Write $U=\sum_{i\in I}d_i+\sum_{j\in J}e_j=m+m_{LL}-m_{HH}$. Put
$$
 w=\frac{1-D/(n-1)}{n-1}.
$$
For $0\le l\le 2D$, $r^l\le 1-wl$ by the first two inclusion-exclusion bounds for at least one success. The number of light-light pairs in the permutation equals $n-a-b$ plus the number of heavy-heavy pairs. The latter has **unconditional** expectation $ab/n$. Also the sum of $d_i+e_{\pi(i)}$ over the light-light pairs is $U$ less the degrees of light vertices paired to heavy vertices. Those missing degrees have unconditional expectation at most $m(a+b)/n$. Both error quantities are nonnegative, so their expectations with the no-match indicator are no larger, even when conditioning on avoidance would badly distort the permutation. Thus (2) and (3) give
$$
 S'\le\frac{n}{AB}\left[
     (n-a-b)S+\frac{ab}{n}
      -w\left(SU-\frac{m(a+b)}n\right)
      +\frac{Sm_{LL}}{n-2D}\right].                                \tag{4}
$$

Since $n-a-b=AB/n-ab/n$, $w=1/n+O(D/n^2)$, and $(n-2D)^{-1}=1/n+O(D/n^2)$, the main terms on the right give
$$
 S-\frac{S(U-m_{LL})}{AB}
 \le S-\frac{Sm}{n^2}+\frac{ab}{AB}.
$$
Here $m_{HH}\le ab$ and $AB\le n^2$. The remaining upper errors are
$$
 O\!\left(\frac{ab}{n^2}+\frac{m(a+b)}{n^3}+\frac{Dm}{n^3}\right)
       =O(n^{-4/3}\log^2 n),
$$
using $AB\asymp n^2$, $a,b=O(n^{1/3}\log n)$ and $m=O(n\log n)$. This proves (1).

## 3. A uniform positive gap

Take an optimal size-$n$ infinite word law. Existence follows by diagonal extraction on finite-prefix distributions along a minimizing sequence: the limiting consistent law has each capped mean at most $M_n$, hence is optimal by monotone convergence. Let $S_t$ be survival through day $t$ under that law, averaged over the two words, and $B_t=\sum_{u\ge t} S_u$. Switching both players to fresh independent uniform locations after day $t$ gives mean remaining cost $n$ on survival. Optimality gives $B_t\le n S_t$, so $B_{t+1}\le(1-1/n)B_t$ and
$$
 S_L\le B_L\le n(1-1/n)^L\le n^{-4}.
$$
This restart bound is the standard geometric truncation argument; see also [Du, §13](https://arxiv.org/pdf/2612.11388#page=35) and [Long's comparison note](https://github.com/long-mathematics/mozart-cafe-rendezvous/blob/a0e205f99344a458f3e6456be67e368676d665d8/notes/size-continuity.md).

For each pair of fixed original words write $s_t$ for its survival probability over the permutation, and $m_t$ for its number of distinct prefix pairs. Then $S_t=\mathbb E s_t$. The union bound gives $s_t\ge1-m_t/n$. Since $m_t$ starts at zero and increases by at most one at a time,
$$
 \sum_{t=0}^{L-1}\frac{m_t s_t}{n^2}
 \ge \sum_{k=0}^{\min(m_L,n)-1}\frac{k(1-k/n)}{n^2}
 \ge \frac{1-n^{-2}}{6}-\frac{s_L}{4}.                             \tag{5}
$$
Indeed the full sum to $n-1$ is $(1-n^{-2})/6$, with at most $n s_L$ omitted terms of size at most $1/(4n)$.

Use the transferred strategy for $L$ days and then independent uniform choices on $n-1$ locations. Its mean is the sum of its survival probabilities through prefixes $0,\ldots,L-1$ plus $(n-1)$ times its survival probability through day $L$. By (1) the latter contribution is at most $(n-1)(S_L+O(n^{-4/3}\log^2 n))$. Applying (1) also to the earlier prefixes and averaging (5) now yields
$$
 M_{n-1}\le M_n-\tfrac16+O(n^{-1/3}\log^3 n).
$$
Finally $R_n=M_n-1+(M_n-1)/(n-1)$, with $1\le M_n\le n$. Once the meeting-day difference is positive, the corresponding distinct-home difference is at least $M_n-M_{n-1}-1/(n-1)$, proving the second assertion.
