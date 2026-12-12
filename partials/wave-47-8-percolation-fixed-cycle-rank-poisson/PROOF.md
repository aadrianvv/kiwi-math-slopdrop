> **ID:** `Wave 47.8` · **Category:** Partial Theorem
> **Field:** Analysis, probability and optimization · **Source Year:** 2012
> **Target / Source:** [MathOverflow 108265](https://mathoverflow.net/q/108265)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Dec 5, 2026 Lean proof of sparse/dense threshold scales in d=2,3; retained scope is the exact Poisson law and explicit square-grid intensities.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-47-8.md)

---

# Poisson windows for each fixed cycle rank in square-box percolation

**Substantial advance on [Jacqueline de Beaudrap, MathOverflow 108265 (2012)](https://mathoverflow.net/questions/108265/expected-number-of-components-with-multiple-cycles-in-a-subgraph-of-a-square-lat).** Take independent bond percolation on the free-boundary $`L\times L`$ square grid. For each fixed $`r\ge1`$ let $`C_r`$ count connected components of cyclomatic rank exactly $`r`$. Set

```math
m=2+\lceil2\sqrt r\rceil,\quad v=r+m-1,\quad e=v+r-1,\quad
\nu=\sum_{a+b=m,\, ab\ge v}[z^{ab-v}]\prod_{j\ge1}(1-z^j)^{-4},
```

where $`a,b`$ are ordered positive integers. The sparse appearance scale is $`p=L^{-2/e}`$; for $`pL^{2/e}\to t\in(0,\infty)`$, $`C_r`$ converges to Poisson with mean $`\nu t^e`$. The dense disappearance scale for the same finite rank is $`1-p=L^{-1/m}`$; for $`(1-p)L^{1/m}\to t\in(0,\infty)`$, $`C_r`$ converges to Poisson with mean $`\nu t^{2m}`$. At either endpoint, the count vanishes in probability below the relevant scale (in $`p`$ or $`1-p`$ respectively), and diverges in probability above it when the parameter still tends to that endpoint. This does not claim the cubic case or fixed-$`p`$ limits. An earlier [formal result](https://lefttosolve.com/p/mo-108265) already proves thresholds for trees, unicyclic and multicyclic categories; the rank-by-rank Poisson laws and intensities are the scope here.

## Minimal shapes

For $`n`$ vertices in the infinite square grid, if $`a,b`$ rows and columns are met, the induced edge count is at most $`2n-a-b`$, and $`ab\ge n`$. Thus it is at most $`2n-\lceil2\sqrt n\rceil`$, the classical Harary–Harborth polyomino bound (F. Harary and H. Harborth, "Extremal animals", J. Combin. Inform. System Sci. 1 (1976) 1–8; [OEIS A123663](https://oeis.org/A123663)). To see sharpness, use the nearly square rectangle with side sum $`j=\lceil2\sqrt n\rceil`$ and maximum area $`\lfloor j^2/4\rfloor`$, removing the excess from its last row at a corner. The excess is smaller than the shorter side since $`n>\lfloor(j-1)^2/4\rfloor`$, and every row and column remains one interval. The maximum cycle rank at order $`n`$ is thus $`n-\lceil2\sqrt n\rceil+1`$. The first $`n`$ attaining rank $`r`$ is $`v`$: with side sum $`j`$, the maximal rank of a connected shape is $`\lfloor j^2/4\rfloor-j+1=\lfloor(j-2)^2/4\rfloor`$, so $`j\ge m`$ and $`n\ge r+j-1`$. At $`n=v`$ the same nearly square construction gives equality. Every minimizer has all its induced edges open, since the rank cannot exceed $`r`$ there.

An optimal connected shape of size $`v`$ has row count $`a`$, column count $`b`$, $`a+b=m`$, and each row and column is an interval. Conversely those properties imply equality. Its deficit $`ab-v`$ is strictly less than either side, since $`v>\lfloor(m-1)^2/4\rfloor`$. Consequently it has a full row and a full column. Each missing cell lies in a corner quadrant cut by those full lines; row and column intervality implies closure of the missing cells towards that corner, so each corner deficit is an ordinary Ferrers diagram. Any four such diagrams with the specified total deficit fit disjointly: their total depth along either axis is at most the deficit, less than the side length. They leave every row and column interval nonempty. This gives the coefficient formula counting translation classes with axes and reflections not identified. (Identifying a vertex set with the polyomino of its unit cells, the minimal shapes are exactly the fixed minimum-perimeter polyominoes with $`v`$ cells, and this four-corner Ferrers description and the factor $`\prod_j(1-z^j)^{-4}`$ are in S. Kurz, "Counting polyominoes with minimum perimeter", Ars Combin. 88 (2008) 161–174, [arXiv:math/0506428](https://arxiv.org/abs/math/0506428), §2, where they are used to count the classes up to symmetry, [OEIS A100092](https://oeis.org/A100092).)

## Sparse window

There are $`\nu L^2+O_r(L)`$ translated minimal shapes. Each is a component with probability $`p^e(1+O_r(p))`$. Any other rank-$`r`$ component has at least $`e+1`$ edges. The number of connected candidate $`k`$-edge subgraphs rooted at a vertex is at most $`4^{2k}`$: a depth-first traversal of the graph with each edge doubled is a walk of length $`2k`$ encoding its edge set. Thus the expected number of non-minimal components is $`O_r(L^2p^{e+1})`$ when $`p\to0`$. This also proves the sparse expectation $`\mathbb E C_r=\nu L^2p^e(1+O_r(p+1/L))`$.

## Dense window and free-boundary control

Write $`q=1-p`$. For vertex set $`S`$, the number of forced closed edges for a specified rank-$`r`$ component is exactly $`\sum_{x\in S}\deg_\mathrm{box}(x)-I(S)-(|S|-1+r)`$, where $`I(S)`$ counts all induced edges. In the interior this is at least $`|S|+1-r+\lceil2\sqrt{|S|}\rceil`$, increasing strictly with size, and attains $`2m`$ exactly on the same $`\nu`$ minimal shapes. For a bounded size component that meets one side, subtract at most one of $`a,b`$ from the analogous formula $`|S|+1-r+a+b`$; the result is at least $`m+1`$. For a bounded size component in a corner, subtract at most $`a+b`$ to obtain at least $`m`$. There are $`O_r(L)`$ side and $`O_r(1)`$ corner placements per bounded shape, so these do not affect the critical window.

The bounded-size restriction in this argument is justified uniformly. The number of intervals along rows and columns, summed, is $`2|S|-I(S)`$. The number of boundary contacts subtracted from $`4|S|`$ can exceed that interval count only on fully occupied box rows or columns, of which there are at most $`2|S|/L`$. Thus the number of required closures is at least $`|S|+1-r-2|S|/L`$. For $`L\ge4`$ this is at least $`|S|/2+1-r`$. Connected candidate vertex sets of size $`k`$ have at most $`16^k`$ rooted encodings by traversing a spanning tree, and at most $`2^{2k}`$ internal edge choices. For large fixed $`K=K(r)`$ the sum over $`k\ge K`$ therefore contributes $`O_r(L^2q^{2m+1})`$ to the expectation. Bounded interior sizes other than the optimal shapes also have exponent at least $`2m+1`$. The dense mean is thus

```math
\nu L^2 q^{2m}(1+O_r(q+L^{-1}))
+O_r(L q^{m+1}+q^m)
```

as $`q\to0`$; in particular the error tends to zero at $`q=O(L^{-1/m})`$.

## Poisson and above-window behavior

Count only the minimal shapes in the interior at first. Component indicators have a finite interaction range depending on $`r`$. For fixed factorial moment order, tuples of separated placements factorize. Tuples containing nearby placements split into bounded-distance clusters, with $`O_r(L^{2b})`$ choices for $`b`$ clusters (constants may also depend on the moment order). An incompatible overlapping pair has probability zero. A cluster with at least two compatible distinct placements forces at least $`e+1`$ different open edges in the sparse case. In the dense case it forces at least $`2m+1`$ different closed edges: each shape has $`2m`$ boundary edges, and two distinct disjoint finite sets cannot share their entire edge boundary, since an extremal vertex of their union has an edge to the exterior. Each other cluster forces at least $`e`$ opens or $`2m`$ closures. At criticality the non-separated contributions thus vanish. This proves convergence of each factorial moment to the corresponding Poisson moment. Non-minimal and boundary contributions have vanishing expectation there, and the same mean bounds give vanishing below the scale. Above the scale, the minimal-shape expectation diverges and its variance is at most its expectation plus $`O_r(L^2p^{e+1})`$ or $`O_r(L^2q^{2m+1})`$ by the analogous two-placement argument. The relative variance tends to zero, proving divergence in probability for the full count.

## Prior and scope

The original asks about emergence and disappearance in square and cubic lattices. The posted formal contribution already addresses coarse threshold powers for the three broad categories in both dimensions, not the Poisson laws for each fixed rank. The perimeter formula and enumerations of minimum-perimeter polyominoes are prior; the new combination is to derive the rank-specific sharp windows and their explicit intensities, including the free-boundary and unbounded-size checks. No matching account found in the prior screening, and the older waves returned no exact-target hit.

## Prior work and what is new

- The coarse threshold exponents for trees, unicyclic and multicyclic components (sparse and
  dense, $`d=2,3`$) are the Lean-checked statement on
  [Left to Solve, MO 108265](https://lefttosolve.com/p/mo-108265), accepted 5 December 2026.
- The extremal count of induced edges is Harary–Harborth (1976); the structure of the extremal
  shapes (a bounding rectangle with four Ferrers diagrams removed at the corners, deficit smaller
  than the short side) and the generating function behind $`\nu`$ are Kurz (2008), cited above;
  $`\nu`$ is the number of fixed (translation classes only) minimum-perimeter polyominoes with
  $`v`$ cells, e.g. $`\nu=1,2,6,1,8,2,22,6,1,30`$ for $`r=1,\dots,10`$.
- The Poisson limits use the standard method of factorial moments for counts of small rigid
  configurations (as for small subgraphs of random graphs).

Searches of arXiv, Zenodo, MathOverflow and the web (December 2026; queries in the review report)
found no rank-by-rank Poisson law for components of bond percolation in a box; the source
question has no answers. What this writeup adds: for each fixed rank $`r`$, the exact sparse
scale $`L^{-2/e}`$ and dense scale $`L^{-1/m}`$, Poisson limits in both windows with intensities
$`\nu t^e`$ and $`\nu t^{2m}`$, and the free-boundary and large-component estimates. The cubic
lattice is not treated.

## Reproducibility

The proof uses no computation and none is bundled. (The values of $`\nu`$ listed above were
recomputed from the coefficient formula during the review and agree with direct counts for
$`r\le4`$.)
