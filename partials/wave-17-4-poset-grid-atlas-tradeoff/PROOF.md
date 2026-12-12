> **ID:** `Wave 17.4` · **Category:** Partial Theorem
> **Field:** Posets, set systems and topology · **Source Year:** 2026
> **Target / Source:** [Felsner–Hodor–Ortali–Wolff (2026), Section 6](https://arxiv.org/abs/2605.20877)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_poset_grid_atlas.py`](checks/replay_poset_grid_atlas.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-17-4.md)

---

# Sharp certificate and atlas tradeoffs for product posets

**Scope.** Felsner–Hodor–Ortali–Wolff (2026),
[Section 6, items 1 and 3](https://arxiv.org/html/2605.20877v3#S6),
propose higher-dimensional atlases and ask about certifying
each principal upset using few choices from a shared list of
linear extensions. We determine both growth rates on products
of chains, and give the sharp worst case of their query budget
at each dimension and fixed storage multiplier. This does not
compute their invariant on arbitrary input posets. Their separate
item 2 (unbounded atlas thickness in dimension three) was already
settled: the tight set of a plane map induces a subposet of
dimension at most two, so atlas thickness is at least Fishburn's
thickness, and Fishburn (*Thicknesses of ordered sets*, SIAM J.
Discrete Math. 3 (1990) 489–501) gives dimension-3 posets of
unbounded thickness. It is not counted here (the case
$`d=3,\ j=2`$ of the chart bound below gives another such family).

For $`P=[m]^d`$ with the coordinatewise order and $`m\ge2`$,
let $`s_j(P)`$ be the smallest number of linear extensions in a
pool from which each point x can select at most j orders whose
common upper set at x is exactly $`\uparrow x`$.
Let $`a_j(P)`$ be the minimum number of j-dimensional charts
whose tight sets cover P, with the original upper-quadrant
definition generalized in the natural way.

**Theorem.** For fixed positive integers $`j\le d`$,

```math
s_j([m]^d)=\Theta_{d,j}(m^{\lceil d/j\rceil-1}),\qquad
a_j([m]^d)=\Theta_{d,j}(m^{d-j}).
```

Thus for every fixed $`d,k\ge1`$ and sufficiently large m,
the paper's $`t(k)`$ on $`[m]^d`$ is exactly d: even $`kd`$ shared
extensions cannot lower the worst point's certificate size to
$`d-1`$. This is the worst possible value among posets of dimension d.

## 1. Boundary witnesses of a principal upset

Write $`u_i(b)`$ for the point with ith coordinate b and all
other coordinates m. For an extension L and a point x, let

```math
t_i(L,x)=\max(\{b\in[m]: u_i(b)<_L x\}\cup\{0\}).
```

The boundary line $`u_i(1),\ldots,u_i(m)`$ is a chain. Consequently
$`t_i(L,x)`$ is nondecreasing as x advances through L. Moreover
$`t_i(L,x)\le x_i-1`$, since $`u_i(x_i)\ge_P x`$.
For $`x_i>1`$, order L certifies the ith inequality of the upset
at x precisely when $`t_i(L,x)=x_i-1`$. In fact $`u_i(x_i-1)`$
is itself outside the upset, and every y with $`y_i<x_i`$ is
below or equal to $`u_i(x_i-1)`$ in P. For $`x_i=1`$ there is
nothing to certify. It follows that a set of orders certifies
$`\uparrow x`$ exactly when each active coordinate is certified
by some order in the set. For all $`i`$, including those with
$`x_i=1`$, this means that the coordinatewise maximum of
their t-vectors equals $`x-\boldsymbol{1}`$ (use a nonempty
set of orders; the unique minimum can always use any order).

## 2. Lower bound on shared storage via coordinate pigeonholing

Let $`q=\lceil d/j\rceil`$ and restrict to the $`(m-1)^d`$
points with all coordinates at least two. Whenever at most j
orders certify such a point, at least one of the chosen orders
must certify at least q coordinates (assign each active
coordinate to one of its certifiers). For a fixed order L and
a fixed q-set I of coordinates, the vector
$`(t_i(L,x))_{i\in I}`$ takes at most $`q(m-1)+1`$ values as x
moves through L: it is coordinatewise nondecreasing with total
increase at most $`q(m-1)`$. Hence the set of points having
all I certified by L has at most
$`[q(m-1)+1](m-1)^{d-q}`$ members in the restricted box;
once the t-vector is known it fixes the projection x on I.
Every one of our restricted points must fall in one such class
for some pool order and some I. Therefore

```math
s_j([m]^d)\ \ge\
\frac{(m-1)^q}{\binom dq\, [q(m-1)+1]}
=\Omega_{d,j}(m^{q-1}).
```

In particular for $`j=d-1`$, $`d\ge2`$, the bound grows
linearly in m.

## 3. Upper bound via coordinate groups and chain orders

Partition the coordinate indices into j nonempty groups I,
each of size at most q. In $`[m]^I`$, partition the points
into $`m^{|I|-1}`$ chains, fixing every coordinate but one.
For any chain $`e_1<\cdots<e_\ell`$ in a poset Q there is a
linear extension that certifies the exact upset of every chain
element using that one order. To construct it, order points
by the largest index e_i below or equal to that point (zero if
there is none); put e_i first in its own nonzero group and
use a linear extension inside that group. The index is
nondecreasing under comparabilities, and e_i is a minimum of
its group. A point is after or equal to e_i precisely when it
is above or equal to e_i in Q. This is the chain-order device
also underlying the source's Lemma 11 (numbering of arXiv v3).

For each group and each chain, lift its order of $`[m]^I`$
to P by comparing projections first, then extending the
order on the remaining coordinates among equal projections.
This is a linear extension of P. A point x chooses one order
per group for the chain containing its projection x_I. For any
y outside its upset, there is some group I with y_I not above
x_I, so y precedes x in the corresponding chosen order.
The other direction holds because every order is a linear
extension of P. Thus all x are certified with at most j chosen
extensions from

```math
\sum_I m^{|I|-1}\le j m^{q-1}
```

orders. Taking all combinations of one chain per group also
gives $`m^{\sum_I(|I|-1)}=m^{d-j}`$ charts, each using its own
j selected extensions as coordinate orders.

## 4. Lower bound for charts, even without global order preservation

The source's chart normalization (Lemma 9) works with any
number j of coordinates. For each coordinate, order the tight
set T by that coordinate; refine any ties by a common
lexicographic order of the full chart tuples. This retains
weak coordinatewise dominance and its failures on T.
Insert each external point p immediately after the last
T-predecessor of p in that order (or before all T if none);
break ties between external points by any linear extension.
These are linear extensions of P: T's internal order is
respected by tightness, and transitivity makes the last
predecessor index monotone on external comparable points
and strictly before any T-successor. A comparison from t in T
to p that did not hold in P had a coordinate where p was
strictly below t in the original chart; no T-predecessor of p
in that coordinate can be at or beyond t, so the failure
is retained after the insertion. Actual comparable successors
are retained in every coordinate. Thus T survives the
normalization, using j linear extensions.

For each normalized extension, the full t-vector takes at
most $`d(m-1)+1`$ values. For a point tight in the chart, the
coordinatewise maximum of the chart's j such vectors fixes
the point by Section 1. Therefore one chart makes at most
$`[d(m-1)+1]^j`$ points tight, and $`m^d`$ points require
$`\Omega_{d,j}(m^{d-j})`$ charts. This completes the proof.

The order dimension of $`[m]^d`$ is d: sorting by each
coordinate first gives d linear extensions realizing the
product, and for d≥3 the $`\{1,2\}^d`$ subposet contains
the standard example $`S_d`$ (use the vectors of ranks
1 and d−1). For d=2 the grid is not a chain, and for
d=1 it is a chain. Hence $`t(k)=d`$ for m sufficiently large
at fixed d,k; the converse upper bound d comes from a realizer.

## Prior work and what is new

The source's Lemma 9 (chart normalization; the lexicographic
tie-break in Section 4 makes its tie handling explicit) and the
chain-order device of its Lemma 11 (v3; cited earlier as "Lemma 2.13"), the classical product-grid
dimension, and the dimension-three separation (Fishburn 1990,
via atlas thickness $`\ge`$ thickness) are prior. Searches by title, principal-upset certificates,
space/query tradeoff, product of chains and public agent-proof
indices did not locate the two sharp exponents above. These
are substantial answers for the family and the worst-case
query barrier, not a result computing $`t(k)`$ on all posets.
What this writeup adds: the two growth exponents on $`[m]^d`$
(the pigeonhole lower bounds of Sections 2 and 4 and the matching
coordinate-group constructions) and the consequence $`t(k)=d`$ on
large grids.

**Computation.** The proof uses no computation. The bundled
`checks/replay_poset_grid_atlas.py` (Python 3 standard library,
about 1 s, prints the three counts and exits 0) is a sanity
check (SANITY-ONLY) of the Section 1 criterion, the Section 3
constructions and the Section 4 normalization on small grids.
