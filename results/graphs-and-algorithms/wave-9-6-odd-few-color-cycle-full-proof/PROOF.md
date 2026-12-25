> **ID:** `Wave 9.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [Allen–Böttcher–Clemens–Hamann–Skokan–Taraz, arXiv:2607.03243, Problem 22](https://arxiv.org/abs/2607.03243)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Scope is the leading odd-cycle upper asymptotic for Problem 22 (even asymptotic and refined special cases are prior; exact Ramsey values unclaimed). Earlier small-case checks mentioned in prose were never bundled and are unverified; an independent SANITY-ONLY check was added in the 2026-12 verification campaign.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-9-6.md)

---

# The odd-cycle Ramsey number with at most two colour changes

**Statement and conventions** (Allen–Böttcher–Clemens–Hamann–Skokan–Taraz,
arXiv:2607.03243 v1, Definitions 6–7). For an edge-coloured graph $`G`$, a
*colour change* occurs at a vertex incident with two edges of different
colours; $`G`$ has $`k`$ colour changes if exactly $`k`$ vertices are of this
kind. $`R_q^k(G)`$ is the least $`N`$ such that every $`q`$-edge-colouring of
$`K_N`$ contains a copy of $`G`$ with at most $`k`$ colour changes. A copy of
the cycle $`C_n`$ ($`n`$ vertices) with at most two colour changes is either
monochromatic or the union of two monochromatic paths of different colours
with common ends. The source proves $`R_3^2(C_n)=(3/2+o(1))n`$ for **even**
$`n`$ (Theorem 9) and asks in Problem 22 (§6): *determine the behaviour of
$`R_3^2(C_n)`$ for odd $`n`$.* The theorem below answers this to leading order:
for every $`\xi>0`$ there is $`n_0`$ such that
$`\lfloor(3n-4)/2\rfloor<R_3^2(C_n)\le(3/2+\xi)n`$ for all odd $`n\ge n_0`$.
The additive behaviour ($`3n/2+O(1)`$ or otherwise) is not addressed.

**Theorem.** For odd $`n`$,

```math
R_3^2(C_n)=(3/2+o(1))n .
```

This answers the leading-asymptotic question in
[Allen–Böttcher–Clemens–Hamann–Skokan–Taraz, Problem 22 (2026)](https://arxiv.org/html/2607.03243v1#S6).
The lower bound is theirs: their three-colour construction in §3
(on $`N=\lfloor(3n-4)/2\rfloor`$ vertices, valid for both parities of $`n`$,
with $`|W|=2`$ when $`n`$ is odd) forbids
even a path on $`n`$ vertices with at most one colour change. Such a path
would follow from the required cycle by dropping one edge incident
with a colour-change vertex (or any edge in a monochromatic cycle).
The proof below supplies the odd upper bound. Draft, not externally
refereed; no priority claim. All matchings in the proof are ordinary.

## 1. The reduced graph theorem

In an edge-coloured graph, call a subgraph *eligible* if it is a
nonbipartite monochromatic component, or the union of two intersecting
components of different colours whose union is nonbipartite.
In the latter case either a component is nonbipartite, or the two
bipartitions disagree in the relative parities of two shared vertices.
Consequently such a union admits an odd closed walk with at most
two colour changes. The walk can visit any desired edges in each
component: for two bipartite components take monochromatic paths
between the shared vertices in the two different parities; otherwise
take a closed odd walk from a shared vertex in the nonbipartite
component, and an even closed excursion from that vertex in the other.
Any additional visit is an even detour (go to the edge, traverse it
out and back, and return). The one-component case is similar.

**Matching theorem.** For each $`\eta>0`$ there exist
$`\delta>0`$ and $`r_0`$ so that every three-coloured graph on
$`r\ge r_0`$ vertices with at most $`\delta r^2`$ missing edges
has a matching of at least $`(1/3-\eta)r`$ edges in an eligible
subgraph.

We prove the sequential form: in any sequence with $`r\to\infty`$
and $`o(r^2)`$ missing edges, the largest eligible matching has
size at least $`r/3-o(r)`$. Failure of the uniform theorem would
give a sequence with $`r\ge k`$, at most $`r^2/k`$ missing edges,
and matchings short by a fixed positive fraction. We freely pass
to subsequences of any such counterexample sequence, and write
all part sizes and matching sizes in units of $`r`$, up to $`o(1)`$.
A part called positive has positive limiting size. Discarding
$`o(r)`$ vertices changes no target coefficient. In particular,
if there are $`b=o(r^2)`$ missing edges, discarding vertices with
more than $`\sqrt{b}+1`$ non-neighbours leaves every surviving
vertex with $`o(r)`$ non-neighbours.

Here are elementary matching facts used below. A near-complete
clique or a near-complete bipartite join has a matching leaving
$`o(r)`$ vertices unmatched (on the smaller side for a join):
otherwise a maximal matching leaves too many missing pairs.
A complete multipartite graph, with some parts additionally
cliques, has a matching covering all but $`O(1)`$ vertices if
no independent part exceeds half the order. Treat clique vertices
as singleton parts and pair vertices in the largest two remaining
parts repeatedly; the size condition persists until at most one
vertex remains. Its near-complete counterpart has the same
estimate up to $`o(r)`$: omit sublinear parts; starting with the
complete model, randomly permute vertices independently in each
of its finitely many original parts, then discard unavailable
matched edges. This loses $`o(r)`$ edges in expectation, because
each prescribed linear part pair has only $`o(r^2)`$ missing edges.
This last argument also applies after removing any chosen matching's
vertices. We apply completion only to joins and cliques whose
colours are already forced, never to certify an eligible component.

Finally, if a nearly complete bipartite cut has two colours, its
largest monochromatic matching is at least half the size of the
smaller side up to $`o(r)`$: take a near-perfect cross-matching
and retain its majority colour.

## 2. A near-spanning component

Two auxiliary facts for a two-coloured near-complete graph on
a linear-size vertex set $`H`$, normalized size $`h`$:

1. It has a component containing an edge inside a side of any
   prescribed bipartition of $`H`$, and a matching of size at least
   $`h/4-o(1)`$.
2. It has an eligible subgraph with a matching of size
   $`h/2-o(1)`$.

In any such $`H`$, one colour has a near-spanning component $`D`$.
If no component of the first colour is near-spanning, pass to a
subsequence with its largest component missing a positive fraction.
Partition its components into two sets of linear size (take a
largest linear component if there is one, otherwise greedily
group components). All present edges across these two sets are in
the other colour. Their nearly complete bipartite cut has a
near-spanning connected component: deleting $`o(r)`$ vertices
with large missing degree makes both sides have degree to almost
all of the other side, which ensures connectedness.

For fact 1, if $`D`$ has no within-side edge in the prescribed
bipartition, the larger side inside $`D`$ is a near-clique in the
other colour. If $`D`$ has such an edge and its matching reaches
$`h/4-o(1)`$, use $`D`$. Otherwise the vertices of $`D`$ not
covered by a maximum matching form an $`h/2-o(1)`$ or larger
near-clique in the other colour. Its giant component supplies
the desired matching and a within-side edge. Near-cliques on
linear sets have giant nonbipartite components, for example after
missing-degree cleanup.

For fact 2, if $`D`$ is nonbipartite, take a maximum matching in
$`D`$ and a near-perfect other-colour matching on its uncovered
vertices. If this uncovered set is linear, its giant other-colour
component meets $`D`$ and the union is eligible; if it is sublinear,
$`D`$ alone suffices. If $`D`$ is bipartite, each side on its own
is a near-clique in the other colour. Discard sublinear sides.
If the two near-clique giants belong to the same other-colour
component, their matchings already suffice. If not, the present
edges between the giants all have the colour of $`D`$.
Match across them up to the smaller side, then match the
remainder of the larger one inside its other-colour giant.
That giant is nonbipartite and meets $`D`$.

Now suppose the three-coloured graph has a near-spanning component
$`C`$. Let $`x`$ be its maximum matching size in units of $`r`$,
and $`U`$ the uncovered vertices of $`C`$.
All present edges within $`U`$, of size $`1-2x-o(1)`$, have the
other two colours. If $`x\le1/6`$ in the limit, fact 2 on $`U`$
gives $`1/3-o(1)`$. Otherwise obtain a connected matching of size
$`(1-2x)/4-o(1)`$ from fact 1, using the $`C`$-bipartition if
$`C`$ is bipartite and any partition otherwise. The selected
component is eligible together with $`C`$: in the bipartite case
its within-side edge certifies the relative parity conflict
unless the selected component itself is nonbipartite. Combine
the two vertex-disjoint matchings to obtain
$`x+(1-2x)/4-o(1)\ge1/3-o(1)`$. If $`U`$ is sublinear, $`C`$
already has a matching of size $`1/2-o(1)`$; a nonbipartite $`C`$
is eligible alone, and for bipartite $`C`$ adjoin the component
of any present edge lying within its larger side.

## 3. Classification when every colour is fragmented

List the components of each colour in decreasing order of size
(ties broken arbitrarily), and label a vertex by its three
component indices. Regard the indices as elements of the compact
space $`\mathbb N\cup\{\infty\}`$, the limit of indices tending to
infinity being $`\infty`$. The laws of the label triples of a
uniform vertex have a subsequential weak limit $`\mu`$ on the
third power of this space. This can also be formed by diagonal
subsequence extraction over the finite truncations (coordinates
above $`K`$ become a common overflow symbol); the consistent
finite distributions define the limiting law. The space is
countable, so its points of positive mass account for all mass.

Two independently chosen limiting triples agree in at least
one **finite** coordinate almost surely. For finite graphs,
unless they are a missing pair or equal vertices they share a
component. In one colour the probability of equality at an
index larger than $`K`$ is at most $`1/K`$: each component past
$`K`$ has relative size at most $`1/K`$, so the sum of their
squared sizes is at most $`1/K`$. Agreement within the first
$`K`$ labels is a clopen event, so the estimate passes to
$`\mu\otimes\mu`$ and $`K\to\infty`$. Hence every pair of positive
mass triples (including a triple paired with itself) shares a
finite label. No finite label is universal, by the near-spanning
case.

There are two triples sharing exactly one finite label. Indeed,
if all pairs share at least two finite labels, either there is
only one triple, or a distinct pair agrees on two coordinates.
For any third triple to share two coordinates with each, it has
to share those same two: otherwise it would need to agree with
both distinct values at the third coordinate. This gives
universal labels, a contradiction.

Write such a pair as $`(a,b,c),(a,b',c')`$, with $`a`$ finite.
Here $`b,b'`$ and $`c,c'`$ are unequal as *finite* labels
(they may both be $`\infty`$). A triple missing the label $`a`$
must meet the pair in the opposite-coordinate combinations
$`(b,c')`$ or $`(b',c)`$ in its last two coordinates, with
both labels finite. There is at least one such triple.

* If both combinations occur, every triple with either
  combination outside $`a`$ has the same finite first label
  $`a'`$, since it must intersect every one with the other
  combination. Every triple inside $`a`$ must meet both outside
  types, so it has last two coordinates $`(b,c)`$ or $`(b',c')`$.
  Thus the support consists of exactly four positive types.
  Every cross-part edge has the unique common colour label
  of its endpoints; the six joins in the four-part partition
  form three opposite pairs of the same colour. Call this the
  *split* case.
* If only the combination $`(b,c')`$ occurs outside $`a`$
  (relabel if necessary), consider the three main labels
  $`a,b,c'`$. Every triple contains at least two: outside $`a`$
  it contains both others; inside $`a`$ it has to meet an
  outside triple. This gives three private parts $`X_i`$
  missing exactly main label $`i`$, and a common part $`Z`$
  containing all three. Every private part is positive
  (no universal label), and $`Z`$ may have zero limiting size.
  Call this the *three-component* case.

These descriptions use only finitely many finite labels.
Membership in their specified pattern classes is clopen;
therefore in the finite graphs all but $`o(r)`$ vertices
are in the stated parts, with the stated proportions.
Keep the main components of the original reduced graph even
if discarding vertices. In the split case the union of the
cross joins certifies each of the six corresponding component
memberships; an internal edge in a part and of the colour of
a join from it is therefore in that join's component, and
makes it nonbipartite (a common neighbour in the opposite
positive part supplies a triangle after cleanup).
Labelling vertices by their monochromatic components is the classical
duality between $`r`$-edge-coloured complete graphs and $`r`$-partite
intersecting hypergraphs due to Gyárfás (1977), recalled for instance in the
abstract of [Gyárfás and Király](https://arxiv.org/abs/1604.02791);
the argument here gives the dichotomy and its near-complete
transfer directly.

## 4. The split case

Write $`a_i`$ for the limiting part sizes. If every $`a_i\le1/3`$,
take a near-perfect matching separately within each part,
ignoring colours. For each of the 12 choices of a middle part
$`i`$ and two other parts $`j,k`$, let $`p`$ be the total
number, normalized by $`r`$, of selected internal edges in
$`j,k`$ whose colours agree with their respective joins to $`i`$.
The two join components intersect on $`i`$, and are eligible
if $`p>0`$ in the limit, by the triangle criterion. The join
$`i`$ versus $`j\cup k`$ uses only these two components.
Combining a submatching of the indicated internal edges with
the join gives size $`1/3-o(1)`$ whenever $`a_i+p\ge1/3`$.
Indeed $`a_j+a_k\ge1/3`$ and $`a_i+a_j+a_k\ge2/3`$;
we may use $`1/3-a_i`$ internal edges and then $`a_i`$
cross edges, up to $`o(1)`$ rounding and missing-edge loss.

The sum of the 12 scores $`a_i+p`$ is at least $`4-o(1)`$.
The middle terms sum to 3; each internal edge counts twice
(its colour determines the unique middle part, and there are
two choices of the other leaf), giving the remaining 1.
For choices with $`p=0`$ the limiting score is at most $`1/3`$,
and at least one choice has $`p>0`$. Therefore some choice
with $`p>0`$ has score at least $`1/3`$ in the limit:
otherwise the sum would be strictly less than 4.

Now let a largest part $`A`$ have size $`a\ge1/3`$,
with its three join colours indexed by $`1,2,3`$ and
opposite part sizes $`b_1,b_2,b_3`$. A colour used on any
surviving internal edge of $`A`$ makes that join component
nonbipartite. If some $`b_i>1/3`$, combine colour $`i`$
with any internal colour of $`A`$ (and any other colour if
that internal colour is $`i`$). The $`A`$-to-$`b_i`$ join
alone gives the required matching. Hence all $`b_i\le1/3`$.
For a pair of join colours $`j,k`$, let $`p_{jk}`$ count
edges of those colours in a fixed near-perfect internal
matching of $`A`$. The matching from the two joins and
these internal edges has size at least

```math
\min\{a,\ (a+b_j+b_k)/2,\ p_{jk}+b_j+b_k\}-o(1).
```

To see this, if the outside side is larger than $`A`$, just
use the join; otherwise choose as many internal edges as
available up to half the excess of $`A`$, then use the join.
The first two bounds are at least $`1/3`$. If at least two
colours occur on internal edges of $`A`$, all three pairs
are eligible. The sum of their third bounds is
$`a+2(1-a)-o(1)\ge1-o(1)`$, since each matching edge counts
twice. If just colour $`j`$ occurs, pair $`j`$ with the
colour for the larger of the other two parts: the third
bound is at least $`a/2+(1-a)/2-o(1)`$.
In every case an eligible pair attains $`1/3-o(1)`$.

## 5. The three-component case

Let $`D_1,D_2,D_3`$ be the main components (their indices are
also their colours). Write $`a_i=|X_i|/r`$ in the limit and
$`z=|Z|/r`$, so $`\sum_i a_i+z=1`$.
Every present edge in the cut from $`X_i`$ to its complement
belongs to the union $`F_i=D_j\cup D_k`$, $`\{i,j,k\}=\{1,2,3\}`$.
In fact $`X_i`$-$`X_j`$ is in $`D_k`$, and $`X_i`$-$`Z`$ has
one of the two allowed colours. These two components intersect
in $`X_i`$. When $`F_i`$ is ineligible, it is bipartite and
its dense cut forces the two cut sides to be its two parity
classes on the retained vertices. In particular every present
edge inside $`X_i`$ is in a secondary component of colour
$`i`$, since every edge there in the other colours would
be in $`F_i`$. Also all present edges inside $`Z`$, and
between $`Z,X_j,X_k`$ in different parts, belong to $`D_i`$:
any such edge in another colour would belong to $`F_i`$
or be prohibited by the component labels.

**All private parts small.** If every $`a_i<1/3`$, put
$`u_i=1/3-a_i>0`$, so $`\sum_i u_i=z`$. Take a near-perfect
matching in $`Z`$. Let $`p_i`$ count its edges (in units of $`r`$)
belonging to $`F_i`$; then $`\sum_i p_i=z`$ in the limit.
If an eligible $`F_i`$ has $`p_i\ge u_i`$, keep $`u_i`$
internal edges and then match $`X_i`$ to the remainder of
its exterior. There are enough exterior vertices since
$`1-a_i-2u_i=1/3+a_i`$.
If all $`F_i`$ are eligible, averaging supplies this choice.
Otherwise $`z>0`$ and an ineligible $`F_i`$ forces the
near-clique in $`Z`$ into $`D_i`$, making $`D_i`$ nonbipartite.
Both other unions are then eligible and each has $`p=z/2`$.
At least one other $`u`$ is at most $`z/2`$, as $`u_i>0`$.

**A large private part.** Fix $`X_i`$ of size $`a\ge1/3`$.
If $`F_i`$ is eligible and $`a\le2/3`$, its dense cut suffices.
If $`F_i`$ is eligible and $`a>2/3`$, let $`x`$ be its
maximum matching size inside $`X_i`$. If $`x\ge a-2/3`$,
keep $`a-2/3`$ internal edges and match the outside side
of size $`1-a`$ to the uncovered vertices of $`X_i`$.
The combined size is $`1/3-o(1)`$.
Otherwise the unmatched vertices in $`X_i`$ form a
near-clique of colour $`i`$, with a nonbipartite giant
meeting each of $`D_j,D_k`$. From the interior matching
retain the majority colour, and add the near-perfect
clique matching disjoint from it. The resulting size is at
least $`x/2+(a-2x)/2=a/2-x/2\ge1/3`$.

It remains to consider ineligible $`F_i`$.
The near-clique on $`X_i`$ in a secondary colour-$`i`$
component immediately suffices when $`a\ge2/3`$, so assume
$`1/3\le a\le2/3`$ and put $`d=2/3-a`$.
Let $`s`$ be the larger of the maximum cross-matching sizes
in colours $`j,k`$. Each such cross-matching belongs to its
main component, which intersects the secondary clique component.
If $`s\ge d`$, use $`d`$ cross edges of one colour and match the
leftover clique inside $`X_i`$, for $`(a+d)/2=1/3`$ edges.
Since $`s\ge\min(a,1-a)/2`$, this always works for $`a\ge4/9`$.

Finally suppose $`1/3\le a<4/9`$ and $`s<d`$.
Each of the other private parts has size strictly less than
$`d`$, because each joins $`X_i`$ entirely in one colour
and $`a\ge d`$. Thus $`z>0`$: if $`z=0`$, their total
$`1-a`$ would be strictly less than $`2d=4/3-2a`$,
contrary to $`a\ge1/3`$. In the exterior of $`X_i`$,
the component $`D_i`$ contains all present joins of the
three parts $`X_j,X_k,Z`$ and all present internal edges
of $`Z`$. It is nonbipartite. Take a single-colour
cross-matching of size $`a-1/3`$, possible since
$`s\ge a/2`$. The exterior remaining has size $`2d`$,
and each independent part has size less than $`d`$.
In its near-complete multipartite graph with $`Z`$ a
clique, take a matching of size $`d-o(1)`$.
Its component $`D_i`$ meets the chosen cross colour on
the exterior (if $`a=1/3`$, use $`D_i`$ alone).
This gives $`d+(a-1/3)=1/3`$ in an eligible union.

All comparisons involving part sizes and maximum matching sizes
above use their limiting values (take a further subsequence for
the finitely many quantities in the relevant case). At equality
one rounds the desired integer size down by $`o(r)`$, not up.
The near-spanning case, split case and three-component case
exhaust the sequence, proving the matching theorem.

## 6. Transfer to actual cycles of every prescribed odd length

Use the usual simultaneous three-colour regularity lemma to
partition an $`N`$-vertex complete graph, with an exceptional
set of size at most $`\epsilon N`$, and $`r`$ equal clusters
of size $`m`$. Choose $`r_0\le r\le R(\epsilon,r_0)`$,
and $`\epsilon`$ so small that at most $`\delta r^2`$ regularity
failures occur (absorb the factor of three if the formulation
counts each colour separately). On the remaining cluster pairs
choose a colour of density at least $`1/3`$; all those pairs
are regular in that chosen colour. Apply the matching theorem.

Here is the embedding detail, to check both odd parity and exact
length, not just a long walk. Let $`M`$ be the eligible matching
of size $`t\ge (1/3-\eta)r`$. In the reduced graph take an odd
witness closed walk as in §1 and extend its monochromatic
segments by even excursions to designate one traversal of each
edge of $`M`$. A spanning tree tour of each component, plus
short simple paths and an odd cycle for the parity witness,
gives a walk of length $`O(r)`$; matching edges outside the
tour can be included by two-step excursions from one endpoint.
Both pure-colour and two-segment closed walks are allowed.

In each cluster reserve $`\gamma m`$ vertices as a scaffold
reservoir, with $`\epsilon\ll\gamma\ll1`$. On each matching
edge use the nonreservoir vertices as a long-path pool, so distinct
matching edges use disjoint clusters. Slicing and typical-degree
pruning give a balanced superregular pair in the edge's colour
on $`(1-O(\gamma))m`$ vertices on each side, with minimum
relative degree bounded below by an absolute positive constant.
For each occurrence in the scaffold walk incident to a designated
edge, restrict its reservoir choices to vertices typical into
the opposite pruned pool, deleting $`O(\epsilon m)`$ possibilities.
Embed the scaffold walk as a simple cycle on distinct actual
vertices, greedily treating each walk occurrence as a separate
vertex of a cycle of length $`O(r)`$. Each vertex has at most
two previously embedded neighbours and at most two later
neighbours. Maintain a candidate set for each later occurrence;
select a vertex typical toward each unembedded neighbour's
current candidate set. Each candidate set loses a constant factor
at most twice and remains $`\gg\epsilon m`$; each typicality
requirement excludes at most $`\epsilon m`$ vertices. The
$`O(r)`$ already used vertices can be excluded for $`m`$
large enough, since $`r`$ is bounded before $`N\to\infty`$.
This standard greedy embedding works even when cluster labels
repeat: the original walk is loopless, so consecutive
occurrences always lie in distinct clusters.

The two embedded endpoints of a designated traversal may be
adjoined to their corresponding path pool, preserving
superregularity with small parameter changes, because each
has the requisite typical degree. By
[Jenssen–Skokan, Lemma A.1](https://arxiv.org/pdf/1608.05705#page=36)
(the superregular odd-path lemma, there credited as Lemma 5 of Figaj–Łuczak,
*The Ramsey number for a triple of large cycles*, arXiv:0709.0048: in a $`(\delta,d)`$-super-regular pair with both sides of size $`m`$,
$`1/m\ll\delta\ll d`$, any $`u\in V_1`$, $`w\in V_2`$ are joined by paths of every
odd length $`3\le\ell\le2(1-5\delta)m`$), that edge can be replaced
by same-colour paths of **every** odd length from 3 to
$`2(1-O(\gamma))m`$ rounded down to odd, or kept at length 1.
These choices are independent for the disjoint pools. Thus
all odd lengths from the scaffold length up to at least
$`2(1-O(\gamma))mt`$ minus an $`O(r)`$ rounding error occur.
All replacements preserve the sequence of monochromatic
segments, hence the two-change bound.

For any fixed $`\xi>0`$, set $`N=\lceil(3/2+\xi)n\rceil`$.
Choose $`\eta,\gamma,\epsilon`$ sufficiently small (in this
order, also choosing $`\delta,r_0`$ from the matching theorem
before $`\epsilon`$). Then the maximum guaranteed odd length
exceeds $`n`$, since $`mr\ge (1-\epsilon)N`$ and
$`t\ge(1/3-\eta)r`$; the initial scaffold size $`O(r)`$ is
bounded independently of $`n`$. This gives a cycle of exactly
the desired odd length for every sufficiently large odd $`n`$.
Together with the published lower bound this proves the theorem.

## Replay and provenance

> **Replay provenance (2026-12):** The original [sanity check](checks/replay_odd_cycle_full.py) was recovered unchanged, and its output matched the archive log. The [replay instructions](checks/REPLAY.md) distinguish it from the newer independent check.

The companion replay enumerates the maximal intersecting label
families on a three-label alphabet per colour plus null; it finds
9 universal, 54 split, and 27 three-component families. Its
Edmonds matching implementation agrees with 700 exact subset-DP
checks and tests 1,800 colourings (900 with missing edges).
These are checks of the structural and matching implementation,
not a replacement for the asymptotic proof.

The published inputs are the lower bound in §3 of the original
paper, regularity, and the prescribed-endpoint superregular odd-path
lemma. The split pattern already appears in the original paper;
the two-component parity criterion, robust classification and matching
bound, and their use to give the full odd upper bound are the contributions
of this draft. Targeted searches for the title, Problem 22, and the
odd leading constant found the posed problem and the even theorem,
not a prior resolution of the odd asymptotic. That search does not
establish priority.

## Prior work and what is new

- **Problem, definitions, lower bound:** Allen–Böttcher–Clemens–Hamann–Skokan–Taraz,
  *On Ramsey-type problems for paths and cycles with few colour changes*,
  arXiv:2607.03243 v1 (2026): Definitions 6–7, the construction of §3 (lower
  bound $`\lfloor(3n-4)/2\rfloor<R_3^1(P_n)\le R_3^2(C_n)`$ for all large $`n`$,
  either parity), Theorem 9 (the even case, proved without the regularity
  method but via their Theorem 2) and Problem 22. Their §6 remarks that only
  Case 1 of their Lemma 19 fails for odd $`n`$; the split four-part pattern of
  §4 here is their lower-bound template.
- **Tools:** the multicolour Szemerédi regularity lemma; the connected-matching
  method of Łuczak (JCTB 75, 1999) for long monochromatic paths/cycles, in its
  odd-cycle form (nonbipartite connected matchings) as used by
  Kohayakawa–Simonovits–Skokan, Figaj–Łuczak (arXiv:0709.0048) and
  Jenssen–Skokan (arXiv:1608.05705, Lemma 8.3 and Lemma A.1, the latter being
  Figaj–Łuczak's Lemma 5); the component-label duality of Gyárfás (1977).
- **New here:** the notion of an *eligible* subgraph (one nonbipartite
  monochromatic component, or two intersecting components of different colours
  with nonbipartite union, which is exactly what a closed odd walk with at
  most two colour changes needs), the matching theorem ($`(1/3-o(1))r`$ edges
  in an eligible subgraph of an almost complete 3-coloured graph) with its
  near-spanning / split / three-component case analysis, and the resulting
  odd upper bound. Together with the source's lower bound this determines
  $`R_3^2(C_n)`$ for odd $`n`$ to leading order, so the odd and even asymptotics
  coincide, as the source suspected. The verification campaign (2026-12)
  found no earlier or later resolution (queries in the review report); a
  negative search result, not a priority certificate.

## Reproducibility

The proof is pure (asymptotic, regularity method); no step relies on
computation. [`checks/sanity_eligible_matching.py`](checks/sanity_eligible_matching.py)
is a **SANITY-ONLY** independent check (standard library, about 30 s): it
validates its blossom matching routine, confirms that the source's template
blown up with parts of size $`q`$ has largest eligible matching exactly $`q=r/3`$
(so the constant $`1/3`$ of the matching theorem is sharp), and samples 20000
random template blow-ups without finding one below $`\lfloor r/3\rfloor-1`$.
Exact command and expected output: [`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

[`wave9_6_ranked_closure`](../../../formalization/KiwiLean/Wave9_6Closure.lean)
proves the complete ranked asymptotic for the actual least forcing order. For every
`ξ>0`, eventually on odd `n`, `(3n−4)/2 < fewChangeRamsey n` and
`fewChangeRamsey n ≤ (3/2+ξ)n`; along `n=2s+3`, the ratio tends to `3/2`.
The explicit lower colouring, eligible matchings, simultaneous regularity, reduced
walks, and host embedding are local Lean proofs using mathlib's regularity
infrastructure. No external matching theorem or computation is a premise.

From `formalization/`, run `./replays/check-wave9-6-cold.sh`. The strict 30-module
cold replay passed with source hashes, warnings as errors, `--error=hasSorry`, and
55 axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`. See
[the scope and verification record](../../../formalization/WAVE9-6-SCOPE.md).
