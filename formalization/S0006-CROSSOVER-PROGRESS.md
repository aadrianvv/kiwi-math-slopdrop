# S0006 exact-crossover companion: proof components

The lead, fixed-dimensional companion and proportional-dimensional companion are fully formalized. This final companion is still partial. The ranking row does not receive a whole-entry Lean badge until the full stated scope is proved.

## Strictly checked pieces

- [VariableGaugeSharp](KiwiLean/S0006/VariableGaugeSharp.lean): exact necessary-and-sufficient convexity criterion for actual subspaces of dimension at least two.
- [InverseGram](KiwiLean/S0006/InverseGram.lean): criterion for the span of independent actual transverse columns as a quadratic inverse-Gram statistic.
- [GramNormalization](KiwiLean/S0006/GramNormalization.lean): corrected reciprocal column normalization identity.
- [GaussianResidual](KiwiLean/S0006/GaussianResidual.lean), [ChiSquareLaw](KiwiLean/S0006/ChiSquareLaw.lean), [ChiMoments](KiwiLean/S0006/ChiMoments.lean), [GaussianSchur](KiwiLean/S0006/GaussianSchur.lean): actual Gaussian projection distribution, gamma law of the chi-square sum, inverse moment bound, and conditional inverse-Gram law with independent surrounding columns.
- [GaussianRightInvariant](KiwiLean/S0006/GaussianRightInvariant.lean), [GaussianRightMatrix](KiwiLean/S0006/GaussianRightMatrix.lean), [GaussianAlign](KiwiLean/S0006/GaussianAlign.lean): rectangular iid Gaussian matrix law under orthogonal right multiplication, matrix action and alignment to a specified coordinate.
- [CrossoverSlices](KiwiLean/S0006/CrossoverSlices.lean), [CrossoverEnvelope](KiwiLean/S0006/CrossoverEnvelope.lean), [CrossoverClip](KiwiLean/S0006/CrossoverClip.lean), [CrossoverClipVolume](KiwiLean/S0006/CrossoverClipVolume.lean): exact physical transverse radius, support, peak, derivative identities, convex filling, and quantitative upper numerator for relative distance.

All kernel-checked work uses the pinned Lean and mathlib versions and strict flags; the stated theorem scopes above are only these partial results.

## Still open in Lean

- The full joint law of sampled directions, radii and slopes, including actual angular distribution and its independence.
- Unconditional inverse-Gram law and integrated L1 perturbation bound, including all moment finiteness.
- Quartic scaling limits, empirical second-moment concentration, and the threshold limits in all three regimes.
- Matching lower relative distance and decreasing-waist scaling, plus final end-to-end cold replay.

The manuscript's reciprocal chi-radius identity was corrected on main. The work here does not claim that the new third companion's alternative witness gives the exact crossover of the original family.
