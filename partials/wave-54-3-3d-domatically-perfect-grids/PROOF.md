> **ID:** `Wave 54.3` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2020
> **Target / Source:** [Matsumoto (2019/2020), Problem 5.1 (AKCE Int. J. Graphs Comb.)](https://www.tandfonline.com/doi/full/10.1016/j.akcej.2019.06.008)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/domating-grid-tiles.py`](checks/domating-grid-tiles.py), [`checks/domating_grid_3d.py`](checks/domating_grid_3d.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Complete classification in 3D only (Matsumoto Problem 5.1; domatically full vs. domatically perfect distinguished; general d open).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-54-3.md)

---

# 54.03 | Domatically perfect three-dimensional path grids

**Theorem.** For $`2\le a\le b\le c`$, the graph
$`G=P_a\square P_b\square P_c`$ is domatically perfect, meaning
$`d(G)\gamma(G)=abc`$, exactly when $`a=b=2`$, or
$`(a,b,c)`$ is one of

```math
(2,3,4),\quad (2,4,4),\quad (2,4,5).
```

In each positive case $`d(G)=4`$ and $`\gamma(G)=abc/4`$.
This solves the whole three-dimensional case of
[Matsumoto, *Domatically perfect graphs*, Problem 5.1 (2020)](https://doi.org/10.1016/j.akcej.2019.06.008),
which asks for all dimensions $`r\ge3`$. Higher dimensions remain
open here, so the slot is a substantial partial. Chang's separate
domatically **full** grid conjecture is not this question.

Every grid considered here has minimum degree 3, so each corner's
four-element closed neighborhood implies $`d(G)\le4`$. It follows
that $`\gamma(G)<abc/4`$ suffices to rule out perfection.

## Two sides of length two

On $`Q_2\square P_c`$ color a vertex $`(x,y,z)`$ by the binary
pair $`(x,y)+(z\bmod2)(1,1)`$. A vertex, its horizontal neighbors,
and either of its vertical neighbors exhibit all four colors.
Hence $`d=4`$.

For any dominating set, let $`s_i`$ be the number selected in its
$`i`$-th $`Q_2`$ layer, and interpret the nonexistent end layers
as zero. If $`s_i=0`$ then $`s_{i-1}+s_{i+1}\ge4`$, since a
selected vertex in an adjacent layer can dominate only its
same-position counterpart there. Thus for every empty layer
the sum of the excesses $`(s_j-1)_+`$ at its two neighbors is
at least 2: there are at most two nonempty neighbors to subtract.
A nonempty layer contributes to at most two empty layers, so
the total excess is at least the number of empty layers.
Consequently $`\sum_i s_i\ge c`$. The four-coloring already
gives a dominating set of size $`c`$, proving equality.

## Tiling eliminates all but three small boxes

A decomposition of each axis into consecutive intervals tiles
the grid by smaller boxes. The union of dominating sets of
those boxes is a dominating set of the full grid, since every edge
inside a tile is also an edge of the original graph. Thus it
suffices to tile by boxes with certified dominating sets of size
at most a quarter of the volume, with at least one strict tile.

The file checks/domating-grid-tiles.py lists explicit sets for
the following finite tiles (coordinates are zero based).
checks/domating_grid_3d.py verifies all neighborhoods and
all inequalities by integer operations.

- All ten triples with each side in $`\{3,4,5\}`$ have strict sets.
  Every integer at least 3 is a sum of these lengths, so this
  eliminates every grid with no side of length 2.
- For $`2\times u\times v`$, $`u,v\in\{3,4,5\}`$, all six tiles
  have a set of size at most a quarter. The pairs $`(3,3)`$,
  $`(3,5)`$ and $`(5,5)`$ are strict. Every $`n\ge6`$ can be
  expressed using $`3,4,5`$ with at least one 3: write
  $`n=3+(n-3)`$. Thus if neither longer side equals 4, each
  decomposition can contain a piece of length 3 or 5, so a
  strict tile occurs.
- For $`2\times4\times n`$, $`n\ge6`$, take one tile of length
  $`6,7,8,`$ or $`9`$ congruent to $`n`$ modulo 4 and add as many
  length-four tiles as needed. Each of the four first tiles is
  strict, and the length-four tile is nonstrict.

These cases leave exactly the three listed small boxes to check.

## Exact small-box certificates

The following four-color words are read in lexicographic
$`(x,y,z)`$ order starting at $`(0,0,0)`$:

```math
\begin{array}{c|l}
(2,3,4) & 013023210130321210033212\\
(2,4,4) & 01202331133202103123200110023213\\
(2,4,5) & 0102023213212120303032331101023030312121
\end{array}
```

Their neighborhoods all contain each color; this also follows
by the literal replay. For the lower bound on $`\gamma`$,
the replay uses the following exact finite recurrence.
For the set $`U`$ of currently uncovered vertices and a
remaining budget $`t`$, take any $`u\in U`$. A dominating
completion must choose some vertex $`v\in N[u]`$; branch
on each $`v`$, changing $`U`$ to $`U\setminus N[v]`$ and
decrementing $`t`$. If $`U=\varnothing`$ succeed; if the budget
is zero or $`t`$ times the largest available uncovered
neighborhood is smaller than $`|U|`$, fail. The recursion
strictly decreases the budget and exhausts all possibilities
by the mandatory cover of $`u`$. It rejects the budgets
5, 7 and 9 respectively. The presented colorings give the
matching dominating upper bounds 6, 8 and 10; this proves
domatic perfection in all three cases.

**Novelty boundary.** Matsumoto already treats two-dimensional
path products in Theorem 3.4. Literature, exact-clause and public
proof-repository searches found no previous all-sides
three-dimensional classification. The general proof is an
unbounded tiling argument plus the separate infinite tube
lower bound; small finite witnesses are explicitly replayable.

## Prior work and what is new

- **Source.** N. Matsumoto, *Domatically perfect graphs*, AKCE Int. J. Graphs Comb. 17(1) (2020) 242–251, doi:10.1016/j.akcej.2019.06.008. A graph of order $`n`$ is domatically perfect if $`d(G)=n/\gamma(G)`$. (The verification campaign could not open the full text; the statement of Problem 5.1 and of Theorem 3.4 is as reported by this entry.)
- **Standard ingredients.** $`d(G)\le\delta(G)+1`$ and $`\gamma(G)\le n/d(G)`$; unions of dominating sets of tiles dominate the whole grid. Since $`P_2\square P_2\square P_c=C_4\square P_c`$ is a cylinder, the value $`\gamma=c`$ in the case $`a=b=2`$ falls within the computed domination numbers of cylinders $`C_m\square P_n`$ for small $`m`$ (attributed to Žerovnik for $`m\le11`$ and Crevals for $`m\le30`$ in the recent cylinder-domination literature; the campaign did not open those sources); the layer argument above is a direct proof. Searches (see the review report) found no earlier determination of the domatically perfect three-dimensional grids.
- **What this writeup adds.** The complete list of domatically perfect $`P_a\square P_b\square P_c`$ ($`2\le a\le b\le c`$), via the layer-counting lower bound for $`a=b=2`$, a finite tile library with certified dominating sets, and exact domination numbers of the three exceptional boxes.

## Reproducibility

Role: **THEOREM-CRITICAL.** The proof depends on (i) the 20 literal dominating sets in `checks/domating-grid-tiles.py` (size at most, and for 17 tiles strictly below, a quarter of the volume), (ii) the three domatic 4-colourings of $`(2,3,4)`$, $`(2,4,4)`$, $`(2,4,5)`$, and (iii) the exhaustive branch-and-bound showing that these three boxes have no dominating set of size $`6-1`$, $`8-1`$, $`10-1`$. `checks/domating_grid_3d.py` checks all three; it asserts that the tile library is exactly the set of tiles used in the tiling argument.

```
python3 checks/domating_grid_3d.py
# expected (about 0.3 s, standard library only):
# (2, 3, 4) exact gamma 6 exact domatic 4, lower-bound states 172
# (2, 4, 4) exact gamma 8 exact domatic 4, lower-bound states 2077
# (2, 4, 5) exact gamma 10 exact domatic 4, lower-bound states 24253
# 20 literal dominating tiles and all three exact lower-bound replays passed
```

`checks/domating-grid-tiles.py` is a data file (it defines `DOMINATING_TILES` and prints nothing).
