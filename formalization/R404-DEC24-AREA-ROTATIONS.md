# R404 · rotating the annular area instead of assuming null cell frontiers

This is a partial verification of the signed occupation argument, not a badge for the ranked theorem.

1. `Dec24GPSLineNull`: for a random finite measure whose law is invariant under the rationally parametrized Euclidean rotations, a fixed line missing the centre receives zero mass almost surely. The proof does not assume the random total mass is integrable, that realizations are diffuse, or that individual realizations are rotation invariant. It uses the elementary fact that a point lies on only finitely many of the rotated off-centre lines. For a line through the centre the statement fails for a point mass at the centre.
2. `Dec24GPSPolygonFrontier`: this holds after arbitrary translations and for every affine normal. Hence a finite intersection of open or closed half-planes is an almost sure continuity set when its supporting lines miss the centre. The exported `critical_state_and_fixed_polygon` deduces joint convergence of the state and the *actual* polygon mass from weak convergence of the state and annular area, together with rotation covariance of the limiting area. No cell-mass limit or boundary-null premise remains.
3. `Dec24GPSClippedSlabs`: the lower boundary of each slab can be closed and its upper boundary independently open or closed. The orientation of each normal is arbitrary, so an axis-aligned deck square can be cut by a window parallel to the triangular lattice's axial coordinates.

The intended continuum inputs are theorem 5.1 (configuration jointly with the area of one fixed annulus) and theorem 6.7 (conformal covariance of that area, with derivative factor one for rotations) of [Garban, Pete and Schramm](https://arxiv.org/abs/1008.1378). Rotations are about the physical centre of a concentric annulus in an invariant domain; the probability law of the unmarked critical state must be rotation-invariant. We do not assume there are lattice rotations by these angles or that the axial-coordinate sup norm is rotation-invariant. The paper's external percolation estimates, physical theorem instantiation, and final ranked limit are not proved by these modules.

Strict native replay: Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; all exported endpoints report only `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Source SHA-256 | Native object SHA-256 |
| --- | --- | --- |
| Dec24GPSLineNull | `4f4c6a91e3e5fdee53bab0d1474a826550717059f1431a73015db71ed802dde3` | `f44d15ec4083f36950fbe2af1592521f5c45e062abe5c9652b09abd0c2909874` |
| Dec24GPSPolygonFrontier | `bdffd288d9592f7a5d852260cee768f573e0d4efd47fd7a57cbed0dac9b3e50d` | `e4deb7a6099729ee2687a940955ddfb05d7821fc01cc0abfa1341f83c51d9036` |
| Dec24GPSClippedSlabs | `61d64f1620b8005242705dd6368878d370089c8d77ddcc19341b87a3560f9467` | `93b42a317763ef2ba56896b72b034f80af0e2202139b26c260e59dccfdc671b6` |
