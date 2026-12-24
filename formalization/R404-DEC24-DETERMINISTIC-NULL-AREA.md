# R404: critical GPS area does not charge fixed compact null sets

For each **fixed** compact Lebesgue-null set in the axial plane, the limiting random annular area gives the set zero mass almost surely. The exceptional set can depend on the deterministic set: this is **not** pathwise absolute continuity. The state in the joint weak limit can carry other observables. The microscopic assumption is the literal closed-inner-disk critical area, or more generally domination of its nonnegative finite-measure tests; the latter also applies to the **open** inner-face convention of Garban–Pete–Schramm (Section 4.1).

The proof uses the actual triangular sites, closed hexagons and original single-arm weight. A selected site in the inner quarter of the observation radius must have an arm of length at least half the outer radius after a one-site allowance. Rank 16 gives the needed uniform upper ratio to the GPS square-arm normalizer via [the exact rank-16 reduction](R404-DEC24-RANK16-AREA-PROVIDER.md). Every relevant lattice site owns a disjoint half-open axial cell of area equal to the inverse mesh squared. Thickening a compact zero-area target shows the normalized expected mass of its continuous majorants is uniformly arbitrarily small. A bounded continuous capped test passes this estimate to the weak limit without assuming uniform integrability of the total mass. Finite intersections of axial half-open slabs, including cuts *through* the observation centre, have compact null frontier when confined to our observation box. No conformal covariance or random boundary-null hypothesis is used.

This is a research-branch intermediate result, not a full R404 verification. [Garban, Pete & Schramm, equation (1.2) and Theorem 5.1](https://arxiv.org/pdf/1008.1378#page=68) remain external for the single-annulus state/area weak law. Their inner face is open; this checked comparison is one-sided where it is supposed to be. It must not be used to equate the measures at finite mesh. The finite-stencil assembly and original path normalizer are tracked separately.

## Native replay

Lean 4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; `-DwarningAsError=true --error=hasSorry`. All files below yielded a zero exit and source/dependency-bound native object. The first two are the chart and atom modules recovered from earlier work (an unused tactic in the chart proof was removed for strict replay). The new printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

|Module|Source SHA-256|Native object SHA-256|
|---|---|---|
|`Dec23AreaPointChart.lean`|`a2661959715e38d00dd0f8b8df5d1ba912d77c85efdbe3cea6c75067bc338620`|`54b0de6201f4c12a162a9e27dac2e705dc75f5e381e63d78cf5e85e44848ce6f`|
|`Dec23RawAreaAtoms.lean`|`a2e320cd07eed29d1e99ffb36b789dc3bbdc5289d34686e48e0cd75ec5b9af5b`|`fbab6f349a8a61374a8668cdf8b75467b749b2e1c7431d37794e12a8b43192e8`|
|`Dec24GPSMicroscopicFirstMoment.lean`|`ed0fb0619c75f65bbe82a5e73df933d4af9ca03770011b7ff90df38026090b1d`|`b92b1775faabca5c26b20de02cec1bac022c2aa950f8300f0abb08b83cf2a857`|
|`Dec24GPSDeterministicFootprint.lean`|`3fadc99230085058cb75936ee20b6c2733b9cb7f1f8d746dd25665fae853ff1c`|`b5acab990ace455ecd51e4d14a011782f0bdb9f443f5617119f5eac8f61c2f6a`|
|`Dec24GPSLatticeMosaic.lean`|`0cd47500157bc9b61fc9c798576c8afe86a332f8ee750945fe4dd8d87659ff17`|`d3a4471c20f5c99c0574f0bd3d0cbbf30f567a54e737e0e0f0b32e49f9370c9d`|
|`Dec24GPSOriginalNullArea.lean`|`88e39fe0f6653182656d131002c48337723c7fcf6e3152d5f738d17ecfe8e395`|`b4e6c9b81e26f8fee2281de00bc85eeca4d0432a19a4472e1c74988d61c55a06`|
