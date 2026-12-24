# R007 part of #12: working source, not a fully verified result

The main target is the asymptotic equivalents for the actual uniform partition probabilities, not just a finite representation or a Gaussian comparison. This branch saves the non-Gaussian source under active elaboration and is not the authoritative strict branch. For replay, start from `dot-lean-r007-finite` (current exact checkpoint aa66a9ad744cfbfc18f284966f7d7dad554bb8c0) and overlay the source for the intended target from this commit. Generic quantitative group couplings use the separately verified R033 CLT/disintegration work as tracked in its campaign branch; no new axiom is intended. Do not assign a Lean badge from this snapshot.

## Routes

- `GraphicalRatio`: compare actual graphical and conjugate-dominated probabilities at even sizes without assuming a persistence prefactor, using a fixed-area switching inequality, independent central wing lattice prices and a uniform ballot lower bound.
- `EvenOddConjugate`: exact monotonicity on all original partition counts, polynomial-table estimates, elementary smoothness p(n)/p(n+1)→1, and interpolation of a possible power-law leading coefficient. It does not prove that the even leading coefficient exists. `TieEquivalent` similarly converts ordered to unordered comparison once an ordered asymptotic exists.
- `PhysicalJointPrice` and `AllPairedCharge`: locate the genuine one- and two-charge lattice constraints; separate the Gaussian endpoint limits from the integer conditioning.
- `PhysicalChunkCoupling`, `LeftStableChunk`, `ActualRosenthalRows`: genuine independent-vector lifts preserving arbitrary standard Borel marks, physical normalization and all-even-order moment concentration. These are parts of, not substitutes for, the full weighted persistence comparison.
- `DurfeeLocalGaussian` and `PhysicalSideSlope`: scalar physical side local limit and deterministic shift in the conditioned macroscopic limiting barrier.

`PhysicalCellScale` identifies the exact cell variance in the Brownian comparison and `WeightedPrefix` reduces every decreasing physical test weight on a block to its maximum centered prefix error. Native receipts, not source presence, determine checked scope.
