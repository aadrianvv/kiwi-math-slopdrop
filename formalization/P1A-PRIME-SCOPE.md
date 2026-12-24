# P1a: prime-group colorful convex partitions

Partial Lean formalization of the prime-group theorem and one elementary
consequence used in its regular strengthening. No ranking or badge change.
Replay: `bash formalization/replays/check-p1a-prime.sh` with the pinned
toolchain and mathlib revision. Entry: `KiwiLean.P1aPrimePartitions`.

## Checked

- Existence of the light-color thresholds by the greedy decrement
  procedure. The stopping estimate bounds every set of fewer than r
  colors, so no sorted-max statement is required.
- The marker support bounds per cell and per color. At a row of exactly
  the required total mass, zero markers imply the capped witness bound.
- Existence of a ray assignment with p−1 available slots per ray,
  the exact size of the fiber extending a deleted marker's clone
  injection, invertibility of each normalization in ZMod p, and
  compatibility of the product normalization with a single deletion.
- Fractional witness/filler decomposition, including separate capacities
  and exact row/column demands. A finite perfect matching rounds the
  allocation without changing its positive support. The matching is
  decoded into a labeling with exact cell sizes and at least the required
  number of colors. Given the weak separating hyperplanes, the terminal
  theorem proves the assigned cells have pairwise disjoint closed hulls.
- A nonzero hyperplane slice of a finite set in general position is
  affinely independent; the weak halfspace proof uses actual affine
  independence and convex hulls in a finite-dimensional real vector space.
  Strict power-diagram scores also imply disjoint hulls without genericity.

- Point-wise masses have a common convergent subsequence. Exact point totals,
  limiting cell totals and the capped color lower bound survive the limit.
  Supported representatives in affine cells give approximate separators; a
  subsequence of unit normals and bounded offsets gives the needed weak
  hyperplanes. Thus sequences of the stated smoothed allocations suffice
  for a convex partition. With representatives strictly inside the cells,
  the same labeling is strictly regular on arbitrarily close point lists.

- For the convex-hull conclusion, a continuous equivariant discrete
  optimizer replaces measure smoothing. A bounded two-cycle exchange
  and normalized site gaps give limiting separation. The resulting
  theorem takes only the capped-point topological property as an input;
  no existence or continuity of balanced power weights is assumed there.

- The actual heavy and light test arrays are continuous, compatible with
  relabeling, and meet the row and column caps. A simultaneous zero implies
  the required capped witness mass. The clone complex also has a
  kernel-checked nonzero equivariant ray map, with both coordinate families
  centered as in the reduced representations.

- At a generic point list, positive linear dependence certificates
  persist in a neighborhood: a nonsingular column chart gives continuous
  coefficients, and identically vanishing enlarged minors make the row
  relation exact. Hence a fixed label strictly realized on arbitrarily
  close point lists is strictly realized at the generic original list.

## Not checked

- Constructing the smoothed site-indexed power diagram, proving its
  continuity, and producing the smoothed allocations and supported
  representatives used as inputs to the checked endpoint.
- Equivariant homology, Euler classes, the configuration-space index,
  and the passage from the normalized clone lift to vanishing via the
  join. The scalar and finite combinatorial parts of that lift are
  checked, not the topological obstruction itself.
- Producing balanced smoothed allocations with strictly interior supported representatives for the strict regular conclusion.

The external geometry and topology are in the [prime-group proof](../projects/colorful-convex-partitions/02-prime-groups.md)
and [regular strengthening](../projects/colorful-convex-partitions/03-generic-power-diagrams.md).
