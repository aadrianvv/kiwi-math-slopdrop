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
  and exact row/column demands. Given an explicit integral rounding step
  and separating weak halfspaces, the terminal theorem produces an
  actual labeling of the point set with the specified sizes and number
  of colors and proves that its closed convex hulls are disjoint.
- A nonzero hyperplane slice of a finite set in general position is
  affinely independent; the weak halfspace proof uses actual affine
  independence and convex hulls in a finite-dimensional real vector space.
  Strict power-diagram scores also imply disjoint hulls without genericity.

- The fractional Hall reduction and a doubly stochastic matching gadget.
  Witness and filler slots are distinct; a color gate can accept at most
  one point. Lean verifies a supporting perfect matching. Its decoding
  into the required integral assignment is a separate step.

## Not checked

- Constructing the smoothed site-indexed power diagram, proving its
  continuity, and extracting the appropriate limiting positive-support
  allocation and separating hyperplanes.
- Equivariant homology, Euler classes, the configuration-space index,
  and the passage from the normalized clone lift to vanishing via the
  join. The scalar and finite combinatorial parts of that lift are
  checked, not the topological obstruction itself.
- The integer network-flow rounding theorem for this network and the
  generic sign-of-minors argument for existence of one strict diagram.
  A hypothesis named `hRound` states the exact rounding interface; no
  final full-prime existence or generic regular existence is claimed.

The external geometry and topology are in the [prime-group proof](../projects/colorful-convex-partitions/02-prime-groups.md)
and [regular strengthening](../projects/colorful-convex-partitions/03-generic-power-diagrams.md).
