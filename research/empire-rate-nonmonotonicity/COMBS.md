# Interleaved combs obstruct the uniform contour bound at rate one

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. Scope and statement

Start with the regular hexagonal tiling of unit side. At rate one per
unordered pair of adjacent regions, irrespective of the number of
their shared edges, the pair merges. Fix the center $b$ of one tile
and let $R_t$ be the **full boundary of its region** at time $t$.

In [Aldous–Ong–Zhou, §3, pp. 5–7](https://www.stat.berkeley.edu/~aldous/Papers/me123.pdf#page=5),
the proposed Peierls argument first considers the integral of a sum
over the actual circuits. It then suggests using a common upper
bound $p_{2n}(t)$ on $\Pr(R_t=C)$ for each prescribed enclosing
circuit $C$ of length $2n$, together with an exponential bound on
the number of circuits. Their sufficient test (8) asks for
$$
 \sum_n 2^{(2-\delta)n}\int_0^\infty p_{2n}(t)\,dt<\infty .
$$
The authors explicitly call the analysis nonrigorous and discuss
the distinctness and extra-adjacency issues in §3.1.

**Theorem.** Let $a_L$ be the actual number of simple honeycomb
circuits of length $L$ enclosing $b$. For any such common upper
bounds,
$$
 \sum_L a_L \int_0^\infty p_L(t)\,dt=\infty .                       \tag{1}
$$
Indeed the fixed-time sum diverges at every sufficiently large $t$.
Thus not even using the actual counts in place of the exponential
majorant can make the **uniform** test work. A shape-sensitive sum
is different: we do not multiply each contour's own probability by
the total number of contours. This result neither rules out the
original shape-sensitive argument nor decides finite-time hegemony.

The lower bounds below hold in every finite domain containing the
specified contour and its immediately incident cells. Hence (1)
applies in particular to estimates uniform in finite volumes.
They also hold directly for any infinite evolution obeying the
pair-rate rule throughout the time interval in question: each
adjacent pair still has intensity one, including pairs involving
any infinite region if such regions occur, and changes to the
tracked labels are by individual pair mergers. No existence assertion
for an infinite-volume process is needed. We are **not** bounding
from below the probability of an event additionally requiring that
no infinite region has arisen elsewhere.

## 2. Switches and a survival inequality

Follow a prescribed circuit $C$ with a connected tile interior. Assume
every interior tile has at least one edge on $C$. Call a merger across
$C$ a killing event, and stop at the first such event. While alive,
the regions touching the circuit each lie on one side. Reading the
edges of the circuit in cyclic order, record on each edge its ordered
pair of interior and exterior region labels.

At every initial corner of $C$ exactly one of these two labels
switches: three hexagons meet, and two of them are on one side.
The switching tiles are themselves adjacent across the third edge
at the corner. Group these initial switches by the unordered pair
of switching tiles, indexed by $j$. The multiplicity $m_j$ of each
group is one or two, since two adjacent tiles share a single edge
with two endpoints. In particular $\sum_j m_j=L$, the contour length.

A switch group stays live until its two tiles are in the same region.
All $m_j$ switches of the group disappear together. Write $J$ for
the current set of live groups. The cyclic word has exactly
$\sum_{j\in J}m_j$ changes. The number $k$ of distinct pairs that
could kill the circuit is bounded by the number of runs, or by one
when the word is constant. Thus
$$
                 k\le 1+\sum_{j\in J}m_j.                           \tag{2}
$$
Each live group belongs to exactly one current same-side adjacent
pair. Groups can now belong to a common pair even if they were
initially different.

We claim that, for $T>0$,
$$
 \Pr(R_T=C)\ \ge\
 e^{-T}\prod_j \frac{1-e^{-(1+m_j)T}}{1+m_j}.                      \tag{3}
$$
In fact set $f_j(u)=(1-e^{-(1+m_j)u})/(1+m_j)$ and, up to $T$,
consider
$$
 M_t=\mathbf1_{\{\text{alive at }t\}}e^{-(T-t)}
                           \prod_{j\in J} f_j(T-t).
$$
For $t<T$ on the live event, its time derivative divided by its
current value is $1-\sum_{j\in J} f'_j/f_j$, with arguments $T-t$.
Killing contributes $-k$ to the relative drift. For a current
same-side pair carrying the live groups $I$, its merger at rate one
contributes
$$
 \prod_{j\in I}f_j^{-1}-1\ \ge\
 \sum_{j\in I}(f_j^{-1}-1)
 =\sum_{j\in I}(m_j+f'_j/f_j).
$$
The inequality follows by expanding the product of numbers
$1+(f_j^{-1}-1)$ with nonnegative increments. No independence of the
switch lifetimes is used. All other mergers leave $M$ unchanged.
By (2) the total drift is nonnegative. This is a bounded submartingale;
only finitely many current pairs affect its jump terms and their
total intensity is bounded in terms of $L$. One may first stop
short of $T$ and use bounded convergence.

At $T$ its value is one precisely on survival with no switches left.
In that case all interior tiles belong to a single region because
they all touch $C$, and it has not merged with any exterior tile.
Its full boundary is $C$. Therefore $\Pr(R_T=C)\ge\mathbb E M_T
\ge M_0$, as claimed.

## 3. The comb contours

Index hexagon centers by triangular-lattice coordinates $(i,j)$ with
neighbor displacements $(1,0),(0,1),(1,-1)$ and their negatives.
Take $b$ in the tile $(0,0)$. For odd $m\ge3$ take the interior
$$
 I_m=\{(i,0):0\le i\le 2m-2\}
       \cup \{(2r,j):0\le r<m,\ 1\le j\le m\}.
$$
It is connected. Its complement is connected too: gaps between the
teeth lead straight out the top, and below the base or to either
side one reaches the same exterior. Every tile is exposed to the
boundary. Thus the boundary is a single simple circuit $C_m$:
the boundary vertices have degree two by trivalence, and distinct
boundary cycles would separate components or holes. The number of
tiles is $m^2+2m-1$. There are $2m-2$ horizontal, $m^2$ vertical and
$m-1$ diagonal internal adjacencies, so
$$
             L_m=|C_m|=4m^2+6m\equiv2\pmod4.
$$

For every $0\le i\le2m-2$ and $1\le j<m$, the tiles $(i,j)$ and
$(i,j+1)$ are on the same side. The third tiles at the two endpoints
of their common edge are $(i-1,j+1)$ and $(i+1,j)$, both on the
other side: for even $i$ this is a tooth, and for odd $i$ an
exterior gap. Thus this one same-side adjacency accounts for **two**
switches. We have found $(2m-1)(m-1)$ distinct double groups. All
but at most $12m-2$ of the $L_m$ corner switches belong to those
groups. It follows from (3) at every fixed $T>0$ that
$$
 \liminf_{m\to\infty,\ m\ {\rm odd}}
       \Pr(R_T=C_m)^{1/L_m}
         \ \ge\ \sqrt{\frac{1-e^{-3T}}3}.                           \tag{4}
$$
For the integral version, on any fixed interval $[T,T+1]$ one can
use the same lower bound (3) with prefactor $e^{-(T+1)}$ and all
the product factors evaluated at $T$. This also gives (4) with
the probability replaced by its integral over that interval.

## 4. Enough actual circuits of the same lengths

For completeness we need only the elementary bound
$$
      \liminf_{L\to\infty,\ L\equiv2\ (4)} a_L^{1/L}>\sqrt3,         \tag{5}
$$
not an exact enumeration or even the exact connective constant for
walks. Represent the honeycomb as a brick wall on $\mathbb Z^2$ with
all vertical edges and an east edge out of $(x,y)$ when $x+y$ is
even. Begin just after entering a column by an east edge, so the
current parity is odd. Use the following blocks:

* move up or down by any positive odd number of steps, then east
  once;
* use the specific ten-step block
  $U,E,U,U,W,U,U,E,U,E$.

The special block has three crossings of its first column boundary,
is simple, and exits two columns to the right. In every block the
exit column is first reached on the final step, and the entry
column is never left to the west. Concatenations are simple and
uniquely parsed: the column boundaries crossed three times mark
the special blocks. The length generating function for a block is
$$
                 B(z)=\frac{2z^2}{1-z^2}+z^{10}.
$$
Since $B(1/\sqrt3)>1$, there is $z_0<1/\sqrt3$ positive with
$B(z_0)>1$. The total series of concatenations diverges there.
Widths and displacements for length $M$ have only $O(M^2)$ possibilities.
Hence for some fixed even $M$ there is a collection of
$K>3^{M/2}$ distinct walks of length $M$, all of the same width $w$
and vertical displacement $d$: otherwise the series at $z_0$ would
converge.

Concatenate $2r$ independently chosen walks from this collection,
reflecting every second one vertically about its starting height.
These reflections preserve the brick-wall graph. Starting at $(0,1)$,
this yields a path of length $2rM$ ending at $(2rw,1)$ and staying
within vertical distance $2M$ of height one. Take an independent
copy displaced up by an even height $H\ge6M$. Join the two right
endpoints vertically in their final column, and join the two left
endpoints by using one extra west edge at each and the intervening
vertical segment in column $-1$. This is a simple polygon of length
$$
                       L=4rM+2H+2.
$$
For each sufficiently large $L\equiv2\pmod4$, choose the even $H$
in $[6M,8M)$ with the required residue modulo $2M$, giving an
integer $r\ge1$. There are $K^{4r}$ choices. Translate each polygon
so an enclosed tile goes to the fixed tile at $b$; parity-preserving
translations act transitively on the tiles. Multiplicity after
translation is at most $2L$, since marking the original start and
direction recovers the two fixed-length paths and their block
decompositions. This gives (5), with lower bound $K^{1/M}>\sqrt3$.

Now choose $T$ so large that the right side of (4) times $K^{1/M}$
is greater than one. Along the lengths $L_m$, even the terms
$a_{L_m}\int_T^{T+1}p_{L_m}(t)\,dt$ grow exponentially. This proves
(1) and its fixed-time version. The obstruction is the synchronized
switching on both sides of a long circuit, not a failure of the
contour count.
