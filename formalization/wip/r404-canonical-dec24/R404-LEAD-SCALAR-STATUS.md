# R404 lead scalar manuscript: source-conditional Lean verification

The theorem `KiwiLean.R404.Triangular.nearCritical_profile_from_published_plane`
in `formalization/KiwiLean/R404/Dec24NearCriticalProfileFromPublishedPlane.lean`
was checked by Lean 4.35.0 using the pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The exact source-, object- and direct-dependency-bound native audit covers 828/828
modules. Its endpoint has only the ordinary three Lean axioms
`[propext, Classical.choice, Quot.sound]`.

The conclusion covers the scalar profile, critical cumulative normalization,
strict positivity, smoothness away from zero, rapid decay, all scaled volume
differences, and the uniform weighted/compact relative equivalents. The proof
derives the ordinary reference Fourier/rectangle and positive-record inputs,
the common spatial cutoff and the entire cofinal Eq. (6) input. It does not
assume a weighted conditional spatial limit, a positive-record atom or the
scalar result as a premise.

**This is source-conditional verification, not an unconditional verification
badge for rank 7.** The explicit hypotheses include the original Nolin ordinary
strip/word/characteristic-length and minority-crossing results, DGLZ alternating
normalization and mixed four-arm upper bound on the actual physical discretized
circles, Camia–Newman's critical mixed six-arm unit annulus bound, the actual
published GPS/linear-clock path convergence, metrizability of the separated
quad-state topology, and the literal disk prefactor of Kiwi's separately
verified rank-16 result. The source signatures are tightened to the relevant
ordinary statements; the original external percolation papers have not all
been formalized unconditionally here. The rank-16 disk prefactor is an explicit
imported theorem hypothesis, not a freshly rebuilt optional donor.

The published inputs are documented by their original conventions:
Nolin (2008), arXiv:0711.4948, (3.4), (6.1), (7.13), (7.23);
Du–Gao–Li–Zhuang, ordinary sharp disk normalization and polychromatic upper
bound (1.6)/(1.7); Camia–Newman (2006), *Two-Dimensional Critical Percolation:
The Full Scaling Limit*, arXiv:math/0605035, Lemma 6.1 proof Eq. (11);
Ahlberg–Steif–Pete arXiv:1405.7144 appendix p.23 (linear bias clock, Euclidean
four-arm normalization), and Garban–Pete–Schramm arXiv:1305.5526.

## Reproduction and dependency source

The audit in this directory records the exact 828-module source closure and
its compiled object/direct-import identities. The 700 non-Schoenflies
sources are provided by this branch. The 128 Schoenflies dependency sources
are intentionally not duplicated in this repository. Follow
[`formalization/optional/r404-schoenflies/README.md`](../../optional/r404-schoenflies/README.md)
to reconstruct them in an isolated formalization tree from Álvaro Begué's
Apache-2.0 [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean)
at commit 05a43d29cde026618777db3d4e4316204ccca237 using the exact
`lean435-port.patch`. The unmodified source archive SHA-256 is
b88257d11decc0e82a7073d25c41eecf2f07c4796fe85cd1935f203d858d40d5;
the compatibility patch SHA-256 is
fec02ef07dad3cdee69dd07b7474394b4b0270a9425ecdfc1f555daf327f9e2e.
The 128 donor sources in the final audit match the previously checked
ambient-chart source hashes exactly. The external proof and license
remain credited, and no default build configuration is changed.

## Remaining ranked scope

The same ranked R404 row includes K1613, the reviewed exact-mass spatial
cluster-shape companion:
[paper](../../../results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/supporting/stauffer-exact-mass-conditioned-cluster-shape.md).
Its compact nonatomic conditional spatial law, exponential conditional
radius tail, gyration moment profiles and centered measure convergence
are not asserted by the scalar endpoint. These require additional actual
marked Fourier estimates, probability/tightness and radius-tail
arguments. We are not claiming those results have been verified by this
checkpoint.

The prior ordinary-source closure, including all original published inputs
as real Lean proofs, also remains distinct from this verified conditional
reduction.
