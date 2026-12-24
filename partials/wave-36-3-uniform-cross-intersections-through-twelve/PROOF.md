> **ID:** `Wave 36.3` · **Category:** Partial Theorem
> **Field:** Posets, set systems and topology · **Source Year:** 1989
> **Target / Source:** [Ahlswede, Cai and Zhang (1989), §4](https://noah.nrw/ubbihs/download/pdf/5110281). This reviewed special case is counted under [R011](../../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md). The review covers only the range below.
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/cross_intersection_small.py`](checks/cross_intersection_small.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-36-3.md)

---

# The Ahlswede–Cai–Zhang formula for exact cross-intersection sizes 3 through 12

For n≥2t−1 and 3≤t≤12, the largest possible product |A||B| of
two set families on [n] with |A∩B|=t for every cross pair is
`binom(2t,t) 2^(n−2t)`. The upper bound holds also for smaller n.
The traditional singleton/level construction gives equality in the
stated range. This resolves ten fixed values of t uniformly in n;
the original [Ahlswede–Cai–Zhang conjecture](https://noah.nrw/ubbihs/download/pdf/5110281)
asks for all t. Do not book eight solves: this is one substantial
partial to an unrestricted conjecture. The argument does not re-count
t=1 (classical and discussed in Wave 34), t=2 (Keevash–Sudakov), or
the sufficiently large, unspecified t covered by Alon–Lubetzky.

**Statement.** For $`t\ge0`$ and $`n\ge1`$ let $`P_t(n)`$ be the maximum of
$`|\mathcal A||\mathcal B|`$ over pairs of families
$`\mathcal A,\mathcal B\subseteq2^{[n]}`$ with $`|A\cap B|=t`$ for all
$`A\in\mathcal A`$, $`B\in\mathcal B`$. Theorem: for every
$`3\le t\le12`$ and every $`n\ge1`$,
$`P_t(n)\le\binom{2t}{t}2^{n-2t}`$, with equality for all
$`n\ge2t-1`$. This is the Ahlswede–Cai–Zhang conjecture (Adv. Appl.
Math. 10 (1989) 75–94; stated for $`n\ge2t-1`$ in Keevash–Sudakov,
J. Combin. Theory Ser. A 113 (2006) 1536–1542, before their
Theorem 1.2) for these ten values of $`t`$.

## Deletion and the irreducible core

Write (c_t=2^{-2t}\binom{2t}{t}). Proceed by induction on ground-set
size, choosing a maximizing pair with both families nonempty (otherwise
the bound is trivial). Both are inclusion-maximal. If some coordinate
is absent from at least half the members of A, discard the members
containing it and project B along the coordinate. If at least one A
used the coordinate, the B-projection has no duplicate: two B members
differing only there would have different cross-intersection sizes
with that A. If no A used it, the projection loses at most a factor
two in B, with no loss in A. In either case the original product
is at most twice the maximum on n−1. The same applies with the
families switched. This is the singleton-case form of the
[Keevash–Sudakov deletion](https://people.maths.ox.ac.uk/keevash/papers/x-pairs-journal.pdf)
and reduces to the case where every coordinate occurs with frequency
strictly greater than one-half in each family, called irreducible.

If t≥2 and the pair is irreducible, each member A has size at most
2t−1 by averaging |A∩B|=t. Also each B has |B\A|≤t−1; averaging over
B gives n−|A|≤2t−3, using strict majority if A has nonempty complement.
Thus n≤4t−4. This last finite bound is only needed for a small-family
arithmetic case, not to enumerate all families at n of that size.

## Dense affine slices force low dimension in irreducible pairs

Let a,b denote incidence vectors, viewed over the reals. Their affine
direction spaces (U,V) are orthogonal; additionally (b_0\perp U) and
(a_0\perp V) for any selected (a_0,b_0) in the two families. Since
(a_0\cdot b_0=t>0), (b_0\notin V), so (dim U+dim V\le n-1).
Inclusion-maximality implies A is the complete binary slice of its
affine hull: any binary point of that hull has dot product t with every
member of B. Analogously for B. For a d-dimensional affine hull choose
d coordinate variables so that all remaining coordinates are affine
functions of these variables. Write (\alpha=|A|/2^d), the proportion of
the binary parameter cube on which every coordinate function is binary.

We use the following two facts.

**(i) If an irreducible binary slice has $`\alpha>5/8`$, it has size 1
or 3.** A constraint given by an affine form with at least four
nonzero coefficients accepts at most 5/8: fix all but four of them,
flip signs to make their coefficients positive, and note that
the two allowed levels form a union of two antichains. The
two-family Sperner bound is ((6+4)/16). Nontrivial zero- or
one-variable functions accept at most one-half. A remaining nontrivial
constraint, on two or three variables, can thus only accept exactly
3/4. It excludes either one pattern on two variables, or two antipodal
patterns on three variables. To see the three-variable assertion, flip
coefficients positive; if the least or greatest vertex is accepted,
the other level has at most three points and there are at most four
accepted points, not six.

Distinct exclusion events of these two types intersect in measure at
most 1/8. For two single patterns this follows by counting shared bits.
For an antipodal pattern and a single two-bit pattern, conditioning on
two shared bits leaves at most one of the two antipodes and fixes one
other bit, giving 1/8; zero or one shared bit gives at most 1/16.
Two antipodal events with exactly two shared bits can agree on at most
two of their four shared patterns, and then each specifies the one
remaining bit, giving at most 1/8. With at most one shared bit the
measure is 1/16; distinct events on identical supports are disjoint.
Hence two distinct events exclude at least 3/8, forbidden here. If no
event occurs, the projected cube is full and every parameter variable
would have frequency 1/2, so d=0. If there is one event, all outside
variables have frequency 1/2. A three-variable antipodal exclusion
also leaves every parameter balanced, so the only irreducible
nonconstant case is precisely three points in a two-dimensional
projection.

**(ii) The following stronger dimension bounds hold:**

```math
d\ge6\Longrightarrow\alpha\le9/16,\qquad
d\ge8\Longrightarrow\alpha\le17/32,\qquad
d\ge9\Longrightarrow\alpha\le33/64.
```

We give the core-growth argument for all three. Above density 33/64,
any constraint with at least eight nonzero coefficients is impossible:
fix all but eight and use the two-level bound
$`(70+56)/256<33/64`$. A constraint on four or five variables
specifies an allowed core of density $`\rho\le5/8`$, and one on six
or seven variables specifies a core of density
$`\rho\le35/64`$. If instead all nontrivial constraints have support
two or three, the only case not disposed of by the argument in (i)
for zero or one distinct exclusion event contains two distinct
events. Intersect their allowed sets. If their supports meet,
this gives a core on at most five variables of density at most
5/8. If the supports are disjoint, the union of supports has size
at most six and the density is exactly 9/16.

To grow the core consider any nontrivial constraint using a variable
outside it. If it uses two or more outside variables, it accepts at
most 3/4 of the outside cube for each allowed core point, already too
few (since $`\rho\le5/8`$). If it uses just one outside variable, both
values can be binary only if the coefficient is $`+1`$ or $`-1`$ and
the affine core part takes the unique matching constant value.
If that core part is not constant, choose a core direction with
nonzero coefficient. Among the $`2^{s-1}`$ pairs in that direction,
at least $`(\rho-1/2)2^s`$ have both endpoints in the allowed core.
On at least one endpoint of each such pair the outside function
cannot accept both values. Thus its accepted density is at most
$`\rho-(\rho-1/2)/2=\rho/2+1/4`$, and the core grows by just one
variable. If the affine core part is constant, the constraint is
either an unrestricted literal, or it accepts at most half the
outside choices. Once no further nontrivial constraint uses an
outside variable, such variables are unrestricted and balanced,
so irreducibility forces the whole projection into the core.

Above 9/16, neither the six/seven-variable core nor the disjoint
core can occur. Starting with at most five variables and density
at most 5/8, one extension drops to at most 9/16, so $`d\le5`$.
Above 17/32, that same core can grow by at most one variable.
The disjoint six-variable core cannot grow at all, nor can the
six/seven-variable single-constraint core (one extension gives
at most $`67/128<17/32`$). Thus $`d\le7`$.
Above 33/64, the core of at most five variables can grow by
at most two; the disjoint core can grow by at most one, as can the
six/seven-variable core (two extensions give at most $`131/256`$).
Consequently $`d\le8`$, as claimed.

## Finishing the bound

If one family is a singleton, (|A||B|/2^n\le\binom{m}{t}/2^m) where
m is its member's size. The maximum over m is (c_t):
the ratio of successive values is ((m+1)/(2(m+1-t))).
A two-member irreducible family is impossible, since coordinates
differing between its two members would have frequency one-half.

If one family consists of three distinct members, each coordinate is
in at least two of them. Split the ground set into o coordinates common
to all and three groups of sizes a,b,c each missed by exactly one
member. At least two of a,b,c are positive. A set of the other family
must select the same number j from each group and select t−2j from
the common group. Hence the product is at most
`3 sum_j binom(o,t−2j) binom(a,j) binom(b,j) binom(c,j)`.
The short integer replay checks this quantity against (c_t 2^n)
for 3≤t≤12 and all nonnegative parameters summing to
(n\le4t-4), with at least two groups positive. No set families
are enumerated in this check.

All remaining irreducible pairs have each slice density at most
5/8. With total affine dimension at most n−1, their product is
at most ((25/128)2^n), strictly below (c_t2^n) for 3≤t≤8.
For 9≤t≤10, if either dimension is at least six the stronger bound is
$`(45/256)2^n\le c_t2^n`$. Otherwise the product is at most $`20^2=400`$,
which suffices for n≥12. The replay handles $`t\le n\le11`$.

For t=11 or 12, if both dimensions are at least six then the product
is at most $`(81/512)2^n\le c_t2^n`$. If both are at most five the
earlier bound suffices at n≥12. If exactly one is at most five,
for t=11 a larger dimension of at least eight gives
$`(85/512)2^n\le c_{11}2^n`$; if it is six or seven the product
is at most $`20\cdot72=1440`$, sufficient for n≥14.
For t=12 a larger dimension of at least nine gives
$`(165/1024)2^n\le c_{12}2^n`$; if it is six, seven or eight the
product is at most $`20\cdot136=2720`$, sufficient for n≥15.
The replay therefore handles only $`11\le n\le13`$ for t=11
and $`12\le n\le14`$ for t=12. In every finite ground-set case,
only sets missing at most two elements can have positive degree
in the compatibility graph.
The finite scan is independent of the affine analysis: list only
subsets of size at least t, form the compatibility graph with a left
and right copy of those subsets, and enumerate closed bicliques.
For a right set B its closure is the complete compatible left set A.
Starting from all right vertices, intersect B with the neighborhood
of a proposed new left vertex of index j, taking its left closure.
Skip a branch if it introduces some new left vertex of smaller index.
Every closed biclique is represented: take its least not-yet-present
left index in ascending order. Any new left element forced by this
choice belongs to the target closure, so there is no smaller-index
conflict along this path. All maxima extend to closed bicliques.
Only positive products are relevant.

Equality for n≥2t−1 is realized by a singleton on 2t−1 coordinates,
paired with all subsets selecting exactly t of those coordinates
and choosing freely on all others. This completes the proof.

## Reproducibility and prior work

Run `python3 checks/cross_intersection_small.py` (standard library
only; about 0.3 s; exit status 0; it prints the counts of three-set
configurations for t = 3, …, 12, 102080 in total, and the exact
maximum product for each finite ground set listed below). The two
Sperner slice estimates and deletion reduction are the general part,
not an inference from finite ground sets.

**What rests on the computation (THEOREM-CRITICAL).** Two steps:
(a) the three-member-family inequality
$`3\sum_j\binom{o}{t-2j}\binom aj\binom bj\binom cj\le c_t2^n`$
for $`3\le t\le12`$, $`t\le n\le4t-4`$ and all splits with at
least two positive groups (exact integer arithmetic, no families
enumerated); (b) the exact value $`P_t(n)=\binom nt`$ (hence the
bound) on the finite ground sets $`t\le n\le11`$ for $`t=9,10`$,
$`11\le n\le13`$ for $`t=11`$ and $`12\le n\le14`$ for $`t=12`$, by
enumerating all closed bicliques of the compatibility graph. Everything
else (deletion, the slice-density bounds (i) and (ii), the singleton
case and the cases $`t\le8`$ and large $`n`$) is proved by hand.

Original: Ahlswede–Cai–Zhang (1989), and formulation in
[Keevash–Sudakov (2006)](https://people.maths.ox.ac.uk/keevash/papers/x-pairs-journal.pdf)
(J. Combin. Theory Ser. A 113, 1536–1542), which proves t=2
(Theorem 1.2) and remarks in its concluding section that the method
may verify other small values. The deletion step is their Lemma 2.3
with $`L=\{t\}`$, and the size bounds for irreducible pairs are a
slight sharpening of their Lemma 2.1 ($`n\le4t-3`$ there).
[Alon–Lubetzky](https://arxiv.org/abs/math/0608173) treat sufficiently
large t, not through an explicit theorem stating these ten values.
[Melo–Winter](https://arxiv.org/abs/1712.01763) and
[Groenland–Johnston](https://arxiv.org/abs/1810.02729) study cube-slice
sizes; the bare 3/4 gap and standard Sperner estimates are not new.
Here the majority-coordinate rule makes dense slices low-dimensional,
and that is combined with cross-orthogonality. Our Wave 34 draft on
exact intersection 1 addresses different targets and does not imply
any of the new fixed-t cases. The original source, title, adjacent
papers and public proof registries were searched; no matching
resolution of these fixed parameters was located in the inspected
sources. This is not a priority certificate.
