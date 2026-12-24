# Faster merger rates can prevent percolation in the square-grid empire process

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r519.md). This is not peer review or formal verification.

Research draft, 14 December 2026. Proposed proof, not peer reviewed.

## 1. The comparison question

Start with the unit squares of the square grid. Two regions sharing a
positive length of boundary merge at rate $\lambda(A,B)$. Hegemony means
the appearance of an infinite-area region in finite time.
[Aldous, Ong and Zhou, *J. Phys. A* **43** (2010), 025001, §2,
(3)–(5) and §2.1](https://www.stat.berkeley.edu/~aldous/Papers/me123.pdf#page=3)
ask whether increasing the rates pointwise preserves hegemony.
They explicitly suspect that implication (4) can fail and sketch an
idea involving exceptional area levels. The stronger comparison
condition (5) sufficient for a refinement coupling is not in question.

**Theorem.** For every $\varepsilon>0$ there are symmetric rates on
the same square grid, invariant under translations and all grid
symmetries, for which on every pair of adjacent finite regions
$$
             0<\lambda_1(A,B)<\lambda_2(A,B)
                    \le(1+\varepsilon)\lambda_1(A,B).
$$
Both rates are zero off adjacency. Both are bounded above by a fixed
constant times the common boundary length. The first process almost
surely has an infinite region by a deterministic finite time; the second
almost surely has none at any finite time.

The rates depend only on the two current shapes, not on time, additional
colors, or a preferred set of grid locations. We give an infinite-volume
graphical construction. As the question is about onset, rates are
compared on finite regions; we specify a continuation as well, not
requiring strict positivity for contacts with a region already infinite.
The grid can be uniformly shifted to obtain continuous translation
stationarity. The result does **not** decide hegemony at the constant
pair rate one, nor use rates depending just on areas.

We first build two endpoint systems with a finite, possibly huge, rate
ratio. Bounded interpolation then yields the displayed comparison.

## 2. Geometry and rates

Identify squares with sites of $\mathbb Z^2$, side adjacency with
nearest-neighbor edges, and area with cardinality. A region is a connected
set of sites. All distances between sites used below, except for graph
connectivity, are in the maximum norm.

A **hole** of $A$ means a missing site with all eight surrounding sites
in $A$. A hole cannot belong to any disjoint connected set of size two
or more. Choose fixed positive integers $R,M$ (large below) and put
$Q=(2R+1)^2$. Assign the following types by geometry:

* $F$: size at most seven.
* $G$: each site of $A$ lies within distance $R$ of some hole of $A$.
  This requires at least eight sites.
* $T$: $A$ contains every site of some square of side $2R+1$ sites.
* $I$: the remaining regions.

Here $R\ge2$. The types do not overlap: the center of a full square
in the third test cannot be covered by a hole as in the second.
Type $T$ is hereditary under enlargements. The union of two neighboring
$G$ regions is $G$ and preserves all their holes, because neither
region can occupy a hole of the other.

For each original lattice edge run the following independent Poisson
proposal clocks. A proposal joins the two incident regions when they
are distinct and its test succeeds; otherwise it has no effect on the
partition. All tests are symmetric.

1. **Growth**, rate one.
   * Two $F$ regions may join if the union is $F$ or $G$.
   * A $G$ region of size at most $M$ and an $F$ region may join
     if the union is $G$ and no hole of the $G$ operand is filled.
2. **Joining**, rate $\eta>0$: two $G$ regions may join.
3. **Reset**, for each integer $k\ge1$ at rate
   $\delta(e^{-k^3}-e^{-(k+1)^3})$, with $\delta>0$: join if
   $|A|+|B|\le k$, regardless of geometry.
4. **Bounded merger**, rate $s\ge0$: join if $|A|+|B|\le Q$.
5. **Attachment**, rate $j>0$: join a $T$ region to a non-$T$ region
   of size at most $Q$.

The pair rate is the number of shared edges times the sum of the
applicable per-edge rates. In particular the reset contribution per
edge for finite operands is $\delta e^{-(|A|+|B|)^3}$.
The first endpoint uses $s=0,\ j=\delta$; the second uses
$s=S,\ j=J\ge\delta$. We shall choose $R,M,\eta,\delta$ first, then
$S,J$ large but finite. Only the last two clocks are accelerated.

## 3. The infinite system and a nonexplosion property

Keep an increasing graph of opened edges, initially empty, with regions
its connected components. Store the type on each site. This extra data
implements, rather than changes, the geometry tests. The joining clock
between two $G$ sites can simply open the edge even if redundant; no type
changes. All tests with bounded operands can explore open components up
to the stated cutoff by a bounded search, stopping as soon as the cutoff
is exceeded. For an attachment only the non-$T$ operand needs to be
explored; its sites become $T$. The other bounded updates recompute the
type of the finite union. A reset of index $k$ needs only a ball of
radius $O(1+k)$ about the edge. All other updates use a fixed finite
radius depending on $M,Q$. Type tests on a finite region are computed
from its site set.

Here and throughout, the Poisson construction has the following
locality property. Associate to each proposal type and edge a potential
support ball $D$ containing all sites and edges read or changed,
including any operands that must be entirely explored when the update
is made. Include incident edges in the ball by increasing its radius
by a constant. If $r_D$ denotes the corresponding rate, then
$$
                 \sup_x\sum_{D\ni x}r_D\, |D|=:C<\infty.
$$
Indeed the only unbounded radii come with the cubic exponential tail.
From any one site the expected number of time-ordered chains of $n$
intersecting supports in an interval of length $t$ is bounded by
$(Ct)^n/n!$: sum over the next proposal through a specified site and
over the choice of an intersection site in its support. This is the
Poisson factorial moment formula, allowing repeated clock types at
different times. The same bound holds backwards. Hence almost surely
all backward and forward dependency sets from finite sets on bounded
time intervals are finite, simultaneously for all sites and integer
time horizons. This gives the dynamics by local finite evaluation
and makes it a translation-equivariant function of the clocks.

We detail why the types are consistent even at large components.
Every finite update maintains equality of types along all opened
edges. Each finite component at any time has the correct type, as can
be checked by reproducing the finite set of its sites and incident
edges using finite backward dependencies. Equivalently on each bounded
time interval the histories of these finitely many entries agree
with all sufficiently large finite-box constructions. These checks
are simultaneous by countability of the finite sets.
A site labeled $F$ cannot lie in an infinite component, by the same
finite-box check on any eight connected sites. An $I$ component can
only change by a bounded update involving it in full, or be attached
in full to a $T$ region. It cannot grow to infinity: after its last
full assignment at a given site the assigned finite component stays
unchanged until another such update or attachment. Every $G$ assignment
by a bounded update supplies actual hole witnesses. They persist under
growth and joining; a hole site can join only the surrounding component,
so cannot be lost except by a bounded update involving that component
in full. In particular each site in an infinite $G$ component retains
the witnesses of its last assignment. This reasoning is valid also
at a limit time: entering a missing site requires opening an incident
edge at an actual proposal.

**No $T$ component can be infinite at any finite time.** A $T$ type
is first created by a bounded update or inherited in an attachment;
an attachment adds only a bounded set to a preexisting $T$ component.
Follow any $T$ site backwards through attachments, from an added site
to the adjoining old $T$ site. Finite backward dependencies force
arrival at a bounded creation or reset, since there are no $T$ sites
initially. Thus a full square is present in every $T$ component.
A reset or bounded merger involving a $T$ component includes it in
full and preserves its type. Starting from any bounded creation, the
sites added to its component solely by attachments before a fixed
finite horizon are contained in the forward dependency set from the
creation support: an attachment support includes the contact site and
every site added. A later bounded update incorporating that component
also includes the whole prior component in its support and extends the
same forward chain. No unbounded joining step is allowed between two
$T$ components. More explicitly, explore events touching the growing
component of the creation in time order. The only effective expansions
are attachments or bounded updates whose supports meet it and contain
all added sites. The finite forward closure exhausts these events; no
other open edge can connect it to an outside site. This proves the
assertion simultaneously for all creations. It also completes the type
check.

All rules are therefore rules on current regions. Redundant edges within
a region do not affect future tests, which inspect either the complete
bounded component, a size cutoff, or the types. The partition process
is Markov with the rates above; its continuation uses the same rules
with infinite size exceeding every cutoff. There are no instantaneous
infinite regions at startup: all opened edges are dominated by the
independent edges having at least one proposal, which for sufficiently
small time have subcritical path counts by the elementary union bound.

## 4. The first endpoint percolates

We construct large-scale blocks of high probability in which small
rings are first produced, then spread their $G$ type, and finally
coalesce. Two length scales ensure that the early growth has bounded
range with high probability while leaving many independent ring trials.

Let $L$ be a sufficiently large integer, and set
$$
 H=L^5,\quad R=1000H,\quad M=(1000H)^2,\quad \eta=L^{-20},\qquad
 t_1=1+20L^3,\quad t_2=t_1+L/\eta .
$$
The parameter $\delta\le1$ will be fixed sufficiently small **after**
$L$. Tile the grid by coarse blocks of $H$ by $H$ sites, subdivided into
fine tiles of $L$ by $L$ sites. For a coarse block let $D$ consist of
it and its eight neighboring coarse blocks. Let $D^+$ be the
$100H$-neighborhood of $D$.

First impose these conditions using only the independent growth and
joining clocks:

* In each fine tile of $D$ at least one prescribed ring trial in its
  central half succeeds during $[0,1]$. A trial uses a $3$ by $3$ square,
  and requires exactly seven growth proposals along a path around the
  eight exterior sites, in order, with no other growth proposals
  incident to the square in this time interval. Trial squares can be
  spaced five apart. Each trial has a fixed positive probability and
  there are at least $cL^2$ independent trials per tile.
* In each of $20L^2$ successive intervals of length $L$ from $1$ to
  $t_1$, every edge internal to $D$ receives a growth proposal.
* Until $t_1$ no joining clock rings at an edge meeting $D^+$.
  Between $t_1$ and $t_2$ every edge internal to $D$ receives a joining
  proposal.
* In $[0,t_1]$ there is no chain of $H$ growth proposals in increasing
  or decreasing time order, starting at an edge within distance $30H$
  of $D$, with consecutive edges at distance at most $20$ (minimum
  distance of their endpoints).

The probability of failure tends to zero with $L$. The first two tests
fail with probability at most
$O(H^2 e^{-c'L^2}+H^2 L^2 e^{-L})$, and the third with probability
$O(H^2\eta t_1+H^2e^{-L})$. The last has failure probability at most
$C H^2 C_1^H t_1^H/H!$ by the ordered-time integral and the bounded
number of next edges, which tends to zero. These tests depend on
clocks in a bounded number of coarse-block spacings independent of $L$.

Finally require that no reset or attachment **potential support** meets
$D^+$ in $[0,t_2]$. For attachment we use a ball covering the contact
and all the sites of the bounded operand; the existing $T$ host is
not explored. Call a block good if all tests hold.

### 4.1. Early growth stays within its cutoff

On a good block every successful trial gives an eight-site $G$ region
at time one: before the last merger it uses only $F$ regions, and the
last union has the missing center as a hole. These holes persist until
$t_2$. We check that up to time $t_1$ every $G$ region touching $D$
has size at most $M$ and diameter less than $R/2$.

A site of type $G$ in $D$ can be traced back either to its creation
in an $F$–$F$ merger or, when acquired as part of an $F$ operand, to
the old $G$ site on the other end of the growth edge. In the latter
case continue from that old site. Each acquisition adds at most seven
sites, so successive traced edges are at distance at most seven.
Until leaving $D^+$ there are no reset, joining or attachment proposals
affecting such a trace. The forbidden backwards chain therefore forces
arrival at a creation within $H$ steps and within $10H$ of $D$.
The created region has at most fourteen sites.

Now follow its growth forward. Before any non-growth event involving
it, each added site has an ancestry back to the creation through
successive $F$ attachments. The first attachment can start anywhere
in the initial connected set of at most fourteen sites. Each subsequent
ancestry step travels through an attached connected set of at most seven
sites, so advances at most seven lattice steps including the contact edge.
In particular the consecutive proposal edges are at distance at most
fourteen. The forward chain test confines the entire growing region
within $10H+20$ of the creation edge. Hence no joining, reset
or attachment can involve it in this time interval: the first such
event would meet $D^+$. This induction takes place within a finite
buffer with finitely many relevant proposals. The resulting bounds
imply the claimed size and diameter. Moreover no $I$ or $T$ site
occurs in $D$ up to $t_1$: such a type can only be introduced there
by a reset or attachment at this endpoint.

### 4.2. Filling and joining

Fix two fine tiles sharing a side, both in $D$, and a successful
trial ring in each. Connect selected ring sites by a lattice path
inside the two tiles, staying at least one site away from their outer
boundary, of length at most $4L$. Detour around any sites on the path
that are holes of $G$ regions at time $t_1$, using the eight-site ring
of the hole. A hole is an isolated singleton in the current partition,
so none of these detour sites is itself a hole. Replacing each
two-step passage by at most four steps gives a walk of length at most
$20L^2$ in $D$ avoiding all such holes.

At time one its starting site is $G$. Induct along the walk, allowing
one of the prescribed growth intervals per step. A $G$ site remains
$G$ throughout. If the next site is still $F$ at the proposal, its
region has at most seven sites. The current $G$ operand has size at
most $M$, and every added site is within $R$ of a hole of that
operand, by the diameter bound and the size of $F$. No old hole could
be filled: that would require the next operand to be the singleton
hole, which would persist to time $t_1$ by the no-filling rule. That
site was avoided. The merger is therefore allowed. The walk consists
of $G$ sites at $t_1$. Selecting the walk using the final holes is
legitimate because the proposal requirement holds for **all** edges
in every interval, not just for an adapted path.

These sites remain $G$ to $t_2$ by absence of resets and attachments,
and all edges of the walk receive joining proposals. Thus the two
rings are connected at $t_2$. Using a common choice of one successful
trial per fine tile, all selected rings across adjacent good coarse
blocks are connected. An infinite nearest-neighbor chain of good
blocks suffices for hegemony.

### 4.3. Percolation of good blocks

For any prescribed set of $n$ distinct coarse blocks the probability
that all fail the growth/joining tests is at most $p_L^{n/C_2}$,
where $p_L\to0$ and $C_2$ is absolute. Greedily select at least
$n/C_2$ blocks with disjoint clock sets.

For the remaining tests let $Y$ count incidences of reset and attachment
supports with the enlarged neighborhoods of the prescribed blocks,
through time $t_2$. For fixed $L$ and any fixed $\theta>0$,
$$
                  \mathbb E e^{\theta Y}
                            \le e^{\delta C_{L,\theta} n}.
$$
Indeed for a reset of index $k$ at an edge, the number $b$ of
neighborhoods hit is at most $C_L(1+k)^2$, and the sum of $b$ over
all edges is at most $C_L n(1+k)^2$. In the Poisson exponential
formula use $e^{\theta b}-1\le\theta b e^{\theta b}$; the factor
$e^{-k^3}$ makes the series convergent. Attachment has a fixed finite
support radius and rate $\delta$, so the same bound applies. Hence the
probability that all $n$ blocks fail this part is at most
$\exp((-\theta+\delta C_{L,\theta})n)$. Splitting the set by failure
type and using independence of the two clock families gives
$$
 \Pr(\text{all } n\text{ blocks bad})\le
       \left(p_L^{1/C_2}+e^{-\theta+\delta C_{L,\theta}}\right)^n .
$$
The base can be made arbitrarily small by choosing $L$ large, then
$\theta$ large, then $\delta>0$ small. The ordinary site Peierls
argument now applies: if the origin block is good but has a finite
good component, its external boundary gives a surrounding circuit of
distinct bad blocks with side or corner steps. This follows by tracing
the outside boundary of the union of its unit block squares; the
exterior neighboring squares give a closed star walk, from which one
keeps a surrounding simple circuit. There are at most $C n^2 8^n$
such circuits of length $n$, by starting within distance $O(n)$ of
the origin. Including the probability the origin itself is bad, the
failure probability is less than one. By translation ergodicity there
is almost surely an infinite good component. This proves hegemony of
the first endpoint.

## 5. The accelerated endpoint does not percolate

Keep all choices above. The growth, joining and reset clocks will be
called **base clocks**; their combined rate per edge is at most three.
The two additional clocks have rates $S,J$ to be chosen. Once a site
has type $T$ it retains it forever. We show that these sites soon
leave only finite connected components of the complementary sites.
We need not, and do not, join all neighboring $T$ regions.

### 5.1. Very early times

Choose a small $t_0>0$. Until $t_0$ every non-$T$ component has used
only bounded mergers and base clocks: attachment makes the entire
component $T$. A connected path of edges opened by bounded mergers
alone lies in a set of at most $Q$ sites, since the last such proposal
on any finite connected list of those edges must produce or lie in
a component of size at most $Q$ (ignore redundant bounded mergers).
Thus an infinite non-$T$ component would require an infinite chain of
distinct edges with a base proposal by $t_0$, at consecutive distances
at most $Q+1$. The base indicators are independent across edges with
probability at most $3t_0$ and each next edge has at most $C(Q+1)^2$
choices. Choosing $t_0$ sufficiently small rules this out by a union
bound simultaneously for all times up to $t_0$. Infinite $T$ regions
are already ruled out by §3.

### 5.2. Production of full squares and local attachment

Tile the grid by blocks of side $N\ge Q+2$, to be chosen large.
For one block require the following:

* No base proposal through time $t_0$ on any edge meeting the
  $(Q+1)$-neighborhood of the block.
* During $[0,t_0/2]$ at least one trial square of side $2R+1$
  inside the block has its $Q$ sites joined in a prescribed spanning
  path order by the bounded-merger **proposals**, with no other
  bounded-merger proposals incident to this square during that
  half-interval. This test uses only the clocks, not actual acceptances.
* During $[t_0/2,t_0]$ every edge internal to the block receives an
  attachment proposal in each of $N^2$ equal time slots.

Under the first condition every non-$T$ component meeting the block
has size at most $Q$ throughout the interval. For each site there,
until it becomes $T$, the first crossing of that size threshold
would require a base proposal touching its previous component, hence
in the specified buffer. Such a crossing cannot occur at a limit
without a finite witness: $Q+1$ connected sites are witnessed by a
finite set of opened edges.

Under the second condition either some trial site has already become
$T$ by an attachment, or the trial square fills by bounded mergers
and becomes $T$. In the absence of an earlier attachment the square
is isolated from all other mergers during the trial, and each partial
union has size at most $Q$. Once one block site is $T$ the third
condition spreads this type to the entire block, one lattice step
per slot, since every still non-$T$ neighbor in the block is small
enough for attachment. This is a statement about the type of every
block site, not about their belonging to a single region.

For clarity the choices achieving high probability are noncircular.
Set $S=2/t_0$. The probability of a prescribed trial is a positive
constant depending only on $Q$, since the cumulative proposal rate
per edge in the first half is one. First take $N$ large enough to get
many independent trials (use squares separated by two sites), making
the second failure probability arbitrarily small. Then take $t_0$
small enough for §5.1 and for the base-clock exclusion on the fixed
buffer to have high probability. Finally take $J\ge\delta$ sufficiently
large for the last test, by a finite union bound.

The block tests use independent clocks at distances greater than a
fixed number of block spacings, since $N\ge Q+2$. As in §4.3, for
$n$ prescribed failing blocks their joint probability is at most
$\xi^n$ with $\xi$ arbitrarily small. Counting self-avoiding paths
from each fixed block excludes an infinite connected path of failing
blocks. At $t_0$ every connected component of the non-$T$ sites
is therefore finite. At later times the set of non-$T$ sites can
only shrink. Since each non-$T$ region is connected and §3 precludes
infinite $T$ regions, the second endpoint is nonhegemonic.

## 6. Arbitrarily small pointwise increases

For finite adjacent shapes let $\lambda^-,\lambda^+$ denote the two
endpoint rates. The rate ratio is uniformly bounded:
$$
 0<\lambda^-\le\lambda^+\le C\lambda^- .
$$
Indeed the extra bounded merger applies only at total size at most $Q$,
where the per-edge reset rate is at least $\delta e^{-Q^3}$, and
attachment already had per-edge rate $\delta$ wherever it applies.
The bound $C$ need not be small.

Interpolate linearly between the two systems, equivalently varying
$s$ from zero to $S$ and $j$ from $\delta$ to $J$ linearly. The
construction of §3 applies throughout. At each parameter the event
of hegemony has probability zero or one by translation ergodicity.
If it has probability one, some deterministic integer time has an
infinite region almost surely: the countable union over those times
gives the event, and each fixed-time event is invariant.

On a uniform mesh of $n$ intervals the pointwise ratio of consecutive
rates is at most $1+(C-1)/n$. Somewhere a hegemonic mesh point has a
nonhegemonic successor. Choose $n$ so large that the last ratio bound
is strictly below $1+\varepsilon$, and speed up that successor by
a further common factor just above one, keeping the ratio at most
$1+\varepsilon$. This merely changes its time scale. These two rates
give the theorem.
