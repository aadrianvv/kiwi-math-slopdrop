# R404 (rank 7): full novel scope, conditioned on printed inputs

**Status: source-conditional, not a fully unconditional Lean badge.**
This checkpoint records the proposed lead scalar near-critical profile and the
K1613 exact-mass spatial cluster-shape companion together. The original
percolation results used by the manuscript are named Lean hypotheses, not
new postulated axioms. The result is not claimed to be an unconditional
verification of those external theorems.

## Scope of the endpoint

The aggregate `KiwiLean.R404.Triangular.Shape.ranked_scope_from_printed`
expresses the exact original finite-cluster probabilities on triangular site
percolation, and jointly:

- The positive scalar local-limit profile, critical cumulative normalization,
  rapid decay and continuity, smoothness away from the critical value,
  uniform weighted finite differences and compact relative mass equivalents.
- For every moving real mesh, bias and integer mass with positive limiting
  scaled mass, convergence of the actual empirical cluster measure under
  the literal exact-mass conditional law to a jointly continuous family.
  The limiting measure has the prescribed total mass, compact support, and
  no atoms.
- Uniform exponential conditional radius tails on compact mass and raw
  bias windows, for every outer radius multiplier K ≥ 1. No uniform
  near-critical RSW at the arbitrarily large outer scale is a hypothesis.
- The true normalized gyration law and all positive real moments, strictly
  positive finite continuous mean and RMS, and the expected probability
  profile obtained by sampling an actual site after centering each actual
  cluster at its own barycenter.

In particular the marked local limit is not inferred by conditioning an
ordinary vague limit on a null event. The proof uses the actual marked
Fourier and nearest-neighbor energy estimates, a positive scalar atom
denominator, exact conditional law identities, then compactness,
moment determination, and the microscopic diagonal bound.

The ordinary published inputs left explicit are Nolin (2008) arXiv:0711.4948
(3.4), (6.1), (7.13), (7.23), Du–Gao–Li–Zhuang sharp alternating normalization
and mixed four-arm upper bounds (1.6)/(1.7), Camia–Newman (2006)
arXiv:math/0605035 Lemma 6.1 proof Eq. (11), the printed GPS/ASP
(Ahlberg–Steif–Pete arXiv:1405.7144 appendix p.23 and
Garban–Pete–Schramm arXiv:1305.5526) trajectory convergence and
quad-state topology presentation, and the actual disk prefactor from
Kiwi rank 16. The exact ordered hypotheses can be read in the endpoint.
Independently checked canonical digital disk boundary geometry and its
reverse normalization transfer are supplied in
`Dec24CanonicalPhysicalDisk.lean`. None of the novel marked limits,
conditional tails, or gyration profiles is assumed as a hypothesis.

## Reproduction

The endpoint passed strict native Lean with only the three standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.
The [combined native audit](ranked-scope-audit.tsv) binds 1,007/1,007 local
source and compiled object identities to their exact direct dependency
objects (997 modules in the aggregate endpoint, plus supplements).
Its SHA-256 is
`e65fd2a494a882cb8ac5e17f1fec72046422efa78af589d476ccd4e9cf25a37d`.
The auxiliary checked theorems include the actual equilateral-coordinate
finite pair-squared gyration identity, random centered-measure law
convergence, and simultaneous relative mean and RMS equivalents uniformly
on each compact moving-bias window. The literal exact-size conditioning
law uses positive atom witnesses; the scalar LLT gives eventual positivity
for the original cofinal sequences. The checked `raw_eventually_positive`,
`raw_common_weak_limit` and `natural_profile_on_raw_inputs` theorems
remove all finite-prefix positivity premises from the original moving inputs.
The joint physical pair `Dec24ShapePhysicalCenteredPair.lean` checks the
actual barycenter and translated random measure weak convergence together.
After restoring the optional port and building the exact transitive imports,
replay the endpoint using `lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/R404/Dec24RankedScopeFromPrinted.lean`
from the formalization directory. The dedicated theorem prints its axiom
footprint.
The original pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and
Lean 4.35.0 are unchanged. Reconstruct the 128 optional Schoenflies sources
according to the existing
[optional dependency instructions](../../optional/r404-schoenflies/README.md):
Álvaro Begué's Apache-2.0 schoenflies-lean at
05a43d29cde026618777db3d4e4316204ccca237; source archive SHA-256
b88257d11decc0e82a7073d25c41eecf2f07c4796fe85cd1935f203d858d40d5,
compatibility patch SHA-256
fec02ef07dad3cdee69dd07b7474394b4b0270a9425ecdfc1f555daf327f9e2e.
No donor sources are copied into Kiwi; the default build remains unchanged.

For the exact mathematical claims see [R404](../../../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md)
and [K1613](../../../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/supporting/stauffer-exact-mass-conditioned-cluster-shape.md).
