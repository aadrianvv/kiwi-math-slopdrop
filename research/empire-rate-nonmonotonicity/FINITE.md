# Terminal mergers at constant adjacent-pair rate

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. The finite problem

Run the [Aldous–Ong–Zhou](https://www.stat.berkeley.edu/~aldous/Papers/me123.pdf)
constant-rate process on the nearest-neighbor graph of the $n$ by $n$
square box or square torus, with $N=n^2$ original vertices, starting
from singletons. We take $n\ge5$. The quotient graph has one vertex
for each current region and a single edge for each adjacent pair,
irrespective of common boundary length. Each such unordered pair merges
at rate one. Thus a jump contracts a uniformly chosen quotient edge
and removes all loops and parallel copies. Let $V_t,A_t$ count quotient
vertices and edges and put
$$
 Z_t=V_t-1,\qquad C_t=A_t-V_t+1,\qquad
 W_n=\inf\{t:C_t=0\},\qquad T_n=\inf\{t:Z_t=0\}.
$$
Here $C_t$ is the cycle rank, $W_n$ the start of the tree phase
and $T_n$ the completion time.

**Theorem.** For the box,
$$
 W_n=\tfrac13\log N+O_{\mathbb P}(1).
$$
For the torus the lower bound $\tfrac13\log N-O_{\mathbb P}(1)$
and upper bound $\tfrac12\log N+O_{\mathbb P}(1)$ hold.
For both graphs, $T_n=\log N+O_{\mathbb P}(1)$ and the following
conditional law describes the whole terminal process.

Choose deterministic $s=s_n$ with $s\to\infty$ and
$\log N-s\to\infty$. Define the observed centering
$$
 B_n=s+\log(Z_s\vee1)=\log N+O_{\mathbb P}(1).
$$
For $b=b_n\ge0$ with $b=o(\min(s,\log N-s))$, the process of
all merger times minus $B_n$, restricted to $[-b,\infty)$,
conditional on the history through $s$, converges in total variation
to the Poisson process of intensity $e^{-x}\,dx$ on that interval.
More precisely the expected conditional total variation distance
tends to zero, also for these growing intervals. In particular
$T_n-B_n$ has asymptotically standard Gumbel law, conditionally in
the same sense. If $B_n-\log N$ has limit law $H$ along a subsequence,
then $T_n-\log N$ on that subsequence has limit law $H+G$, with $G$
a standard Gumbel independent of $H$. We do **not** assert convergence
to a deterministic shift.

This concerns the continuous clock. The [2026 Zenodo collection,
record 21826018](https://zenodo.org/records/21826018) describes work
on the corresponding **discrete** process choosing an unrestricted
pair uniformly and charging an attempt even when it is nonadjacent.
The embedded successful jump chain agrees; the mean waiting costs
at a quotient with $k$ vertices and $A$ edges are respectively
$1/A$ and $\binom{k}{2}/A$. The collection's stated bulk and surface
conjectures for those attempted steps are not consequences of the
terminal law. Its referenced V5 source archive was unavailable for
direct inspection; no claim of priority against its bounds is made.
None of the results below settles infinite-volume finite-time hegemony.

## 2. Counting surviving cycles

A single contraction reduces $Z$ by one and $C$ by the number of common
neighbors of the contracted endpoints. In particular $C$ cannot
increase, and once the quotient is a tree it stays a tree. We claim
$$
 \mathbb E C_t\ \le\ 4N e^{-3t}
            +\mathbf1_{\mathrm{torus}}\,(2n/3)e^{-t}.              \tag{1}
$$

Over $\mathbb F_2$ map each original edge to its current quotient
edge, or to zero if internal to a region. This linear map carries
cycles to cycles, **adding modulo two** all contributions landing on
the same edge. The induced cycle-space map is onto: lift each quotient
cycle by choosing one original edge per step and linking successive
endpoints within their connected region. The lifted closed walk
projects to that cycle. In the box the original square boundaries
span the cycle space. On the torus add a horizontal and a vertical
coordinate ring. Indeed the face boundaries have only the one relation
summing them all on the torus, by dual connectivity, and no relation
in the box by using the exterior face as well. In the torus the two
coordinate rings are independent modulo face boundaries by the two
seam-crossing parities. These dimensions exhaust the ranks.

For the projected walk from one square to be nonzero, its four
corners must currently have four distinct labels, or three labels
with the repeated label adjacent in cyclic order. With opposite
corners identified the walk backtracks, and all later projections
of a zero cycle remain zero. In the four-label state, any of the
four cyclically neighboring pairs contracts at rate one; other
identifications can only kill the cycle. Thus the probability of
still being in this state is at most $e^{-4t}$, with transition
density to the three-label state at most $4e^{-4t}$. That state is a
triangle, killed at total rate three irrespective of all other mergers.
Consequently the survival probability is at most
$$
 e^{-4t}+\int_0^t4e^{-4u}e^{-3(t-u)}\,du
       =4e^{-3t}-3e^{-4t}.
$$
Each original bond individually remains between distinct regions
with probability $e^{-t}$ since its two labels are always adjacent
until they coincide. A coordinate ring with nonzero image must have
at least three surviving bonds because the quotient is simple.
Its expected contribution to the rank is at most $ne^{-t}/3$.
This proves (1) and the asserted upper bounds on $W_n$ by Markov's
inequality.

For the lower bound, use rate-one proposals on original bonds with
a fixed representative per adjacent pair chosen by a predetermined
order. Only the current representative can effect a contraction;
distinct pairs have distinct representatives, giving exactly the
required rates. During the first unit of time prepare independent
triangles as follows. In the central $2$ by $2$ square of sites
of a block designate two adjacent sites. Merge the twelve sites
in the surrounding $4$ by $4$ ring into one region.
Also join the two designated central sites to that
ring, leaving the other two central sites single and adjacent.
Require that no other incident mergers occur. This is a fixed positive
probability event: require **all** bonds internal to
the desired connected set to ring once in each of a fixed number of
rounds while suppressing the other incident clocks, including all
clocks incident to the two singletons. If not yet connected, at least
one contraction occurs per round. Use disjoint
$6$ by $6$ blocks, so the required clocks are disjoint. Thus at least
$a'N$ prepared triangles are present with high probability for
an absolute $a'>0$.

For each of these triangles the two private singleton labels have
no contacts other than each other and their common exterior region.
Until the first contraction of the triangle they stay private, even
when exterior regions from several blocks merge. Hence the active
triangles have distinct sets of three designated pairs and a merger
kills at most one of them. Their survival indicators after time one
are independent rate-three lifetime indicators: the projected live
set loses each member at rate three and has no other changes.
Taking $t=\frac13\log N-x$ and letting $x$ grow proves the lower
bound on $W_n$ for both graphs.

## 3. The observed center

Similarly, in disjoint $5$ by $5$ blocks merge the eight sites
around the central site into a ring by time one, leaving the center
untouched and the block isolated during preparation. Again a fixed
number of rounds of internal rings suffices. These central singletons
become pendant vertices, each with one distinct rate-one death
pair until it disappears. They survive independently given the
prepared set, by the same projected-process argument. On the preparation event (which has probability tending to one), $Z_s$ conditionally dominates a binomial variable with at least $cN$ trials and success probability $c'e^{-s}$ for positive absolute constants and $s\ge1$.
Indeed an exterior region always remains in addition to the surviving
centers. The preparation events are independent between blocks.

Conversely $Z$ has unit downward jumps at rate $Z+C\ge Z$, so
$Z_s$ is stochastically bounded above by a binomial variable with
$N-1$ trials of probability $e^{-s}$. These bounds prove that for
some fixed $c_0>0$,
$$
       c_0 N e^{-s}\le Z_s\le 2N e^{-s}
                      \quad\text{with probability tending to one}. \tag{2}
$$
They also directly yield the claimed tightness of $T_n-\log N$ by
applying the binomial bounds directly to $Z_t=0$ at $t=\log N\pm x$, then letting $x\to\infty$.

## 4. Coupling the terminal law

Conditional on the history through $s$, give each of $m=Z_s$ tokens
an independent exponential lifetime of rate one. Let $Y_t$ count live
tokens at time $t\ge s$. Couple the actual graph so exactly $Z_t$
tokens among the live ones are marked. When a marked token expires,
make a uniformly random edge contraction. In addition at rate $C_t$
make such a contraction and unmark a marked token without changing
its lifetime; choose this token without looking ahead. Unmarked
expirations do nothing to the graph. All tokens start marked. The
graph has the required transition rates by memorylessness, and
$Y_t-Z_t$ has upward rate $C_t$ and downward rate $Y_t-Z_t$. Hence
for deterministic $h\ge s$,
$$
 \mathbb E(Y_h-Z_h)=\int_s^h e^{-(h-v)}\mathbb E C_v\,dv
 \le 2N e^{-h-2s}
        +\mathbf1_{\mathrm{torus}}\,(2n/3)(h-s)e^{-h}.              \tag{3}
$$
Set $h=\log(c_0N)-b$. Then $h\ge s$ eventually, the last bound is
$o(1)$ and (1) gives $\mathbb E C_h=o(1)$. With probability tending
to one, all tokens still live at $h$ are marked and the graph is a
tree. On this event all merger times from $h$ on agree with the
remaining token expirations. By (2), $B_n-b\ge h$ with high probability.

Given $m$ as in (2), a token expires in the selected tail with
probability $e^b/m$, and conditional on doing so its centered time
has density $e^{-x-b}$ on $[-b,\infty)$. Replacing the number of
tokens by an independent $\mathrm{Poisson}(m)$ gives exactly a Poisson
process of intensity $e^{-x}\,dx$ there. Coupling by a common list
of independent lifetimes, the probability that the selected tail
changes is at most $e^b/\sqrt m=o(1)$ because the mean absolute
change in token count is at most $\sqrt m$. All the failure
probabilities above tend to zero also after first taking their
conditional probabilities and then averaging. This proves the total
variation assertion by the coupling bound.

Choose $b\to\infty$ slowly in the allowed range. The Poisson process
misses the selected tail with probability $\exp(-e^b)$; its maximum
on the full line has distribution function $\exp(-e^{-x})$.
The resulting conditional Gumbel limit in mean total variation gives
the claimed independence from any subsequential limit of the observed
shift, since that shift is measurable by time $s$.
