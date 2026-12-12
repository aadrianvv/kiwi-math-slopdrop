# Signed-off geometry audit

Every result in the [register](README.md) has its proof in this edition. I checked the dependencies against the actual statements, including the distinction between ordinary affine general position and stronger power-diagram genericity. Sign-off here is an internal mathematical audit, not a publication or novelty claim.

- **Clustered majority:** checked central ham sandwich including odd stocks, parity of the two cap tests after a toggle, empty chambers, and the at-most-three markers at a double crossing. The topological contradiction uses an order-two element in the projective-plane fundamental group and the torsion-free fundamental group of a graph. The outlier proof uses assignment duality and the bound on offsets after raising the only possible unclustered cell; the small radius keeps all minority winning margins strict.
- **Prime groups and regularity:** checked the greedy threshold inequalities and all cap sums, augmentation and face compatibility of the equivariant chain lift, nonvanishing of the simplex-ray section, the Euler degree in [BLZ Theorem 6.1](https://arxiv.org/pdf/1207.2852), and the relative cup product. The high-heavy branches are proved by balancing d−1 independent colors in the same site-indexed power model so regularity is not inferred from mere hull separation. The strict regularity argument is local constancy on the dense open set specified by minors. Published [d-color equipartition](https://arxiv.org/abs/1705.03953) and the [hamburger theorem](https://arxiv.org/abs/1503.06856) give relevant prior cases.
- **Composite counts:** checked weighted ham-sandwich rounding and the four-rainbow cap cases; the 3D palette reduction uses [HKV Lemma 8](https://arxiv.org/abs/1602.02264) only when k≥4. The prime-supercell Euler vanishing now uses the signed-off cloning lemma with row cap one. Both selective thresholds and factor-switching preserve the strict loss <1. The graph-braid cap uses the exchange double cover and torsion-freeness; the stronger stock bound is used when the limiting cap planes coincide. Checked the ledger's dependency order from the prime counts and four-group results to the supercells and rainbow counts.
- **Geometric and combinatorial conditionals:** checked the approximate replication normalization, Hall integrality and pair-separator limits, signed-ray criteria, all cases of the planar minority split, the exact scope of support-based pooling, and the independent geometric-separation hypothesis of the repair theorem. For the anchored examples, checked propagation in the regular triangulation, open segment/tetrahedron witnesses, balanced padding using a perfect matching and directed cycles, and strict combination of the two-stage affine charts. None of these converts an incidence-only repair to separated convex hulls without its geometric hypothesis.
- **Obstructions:** checked plane enumeration completeness using the normalized pointed cone of weak separators and the freedom to perturb signs on an affinely independent boundary. Checked determinant-based hull tests, the propagation of first-cut obstruction through majority replication and the dimension lift, the contraction of the coherent-cloning marginals to p slots, and the exact six-A saturated count at the first-contact obstruction.

## Exact checks on this edition

Run the following using Python 3 from this directory. The symbolic clustered-majority proof does not depend on the 320 supplementary stress tests or on numerical geometry packages.

| Script under `checks/` | Verified result |
|---|---|
| `colorful-central-rainbow-pair-tree-2026-12-05.py` | 320 exact ray-tree tests. |
| `colorful-eight-nonhierarchical-exact-replay-2026-12-05.py` | No feasible binary first cut, all four-point determinants nonzero (minimum absolute value 300), and 28 hull separations of the displayed grouping. |
| `colorful-eight-regular-exact-replay-2026-12-05.py` | Same no-cut conclusion and exact strict regular scoring margin 7131 for a second grouping of the same input. |
| `colorful-three-nonhierarchical-minimal-replay-2026-12-05.py` | No feasible first cut, minimum determinant 1, exact regular scoring margin 999935. |
| `check-fixed-halving-certificates.py` | THEOREM-CRITICAL (eight groups, sizes k≥4, U2): the 15 listed eight-group line-avoidance directions avoid every corresponding exact bad box at k=4; the transfer to all k≥4 is by hand. |
| `colorful-check-weighted-halving-2026-12-05.py` | Search script and functions used by the verifier; with argument 8 it regenerates the n=8 lines of the log (about 6 s). |
| `colorful-factor-switch-3d-counts-2026-12-05.py` | THEOREM-CRITICAL (counts 9, 12, 15, 30 at size three; 12, 30 at all sizes): All 2, 3, 9 and 80 terminal rainbow palettes at counts 9, 12, 15 and 30; all 53 and 785 hard ordinary palettes at counts 12 and 30. |
| `colorful-eight-realized-bad-fair-zero-2026-12-05.py` | A general-position bad fair zero with Hall capacity 10 for 11 points; exact weak separators for the repair. |
| `colorful-eight-all-coarsenings-exact-replay-2026-12-05.py` | 4,139 proper coarsenings and 271,249 eligible assignments; 155 separated assignments with multiple pools, no single-pool repair. |
| `colorful-eight-two-chart-padding-exact-certificate-2026-12-05.py` | Original bad diagram, exact strict new chart and connected A-incidence graph; all point quadruples in the base input affinely independent. |
| `check-prime-threshold-lemma.py` | SANITY-ONLY (added in the 2026-12 verification campaign): greedy threshold lemma of the prime proof on 171,839 light profiles. |
| `check-prime-groups-small-cases.py` | SANITY-ONLY (2026-12 campaign): brute-force n=3, d=3 instances (incl. the Kano–Suzuki profile (2,2,2,2,1)) admit colorful hull-disjoint partitions. |
| `check-first-cut-independent.py` | Independent re-check (2026-12 campaign) of both no-first-cut certificates with the general Holmsen–Kynčl–Valculescu count criterion. |
| `check-first-contact-example.py` | SANITY-ONLY (2026-12 campaign): exact instance of the first-contact obstruction (note 20). |
| `check-two-center-samples.py` | SANITY-ONLY: three retained weighted-center samples admit 8 admissible minor-side masks each (ledger 21); not a theorem on real clusters. |

The exact arithmetic scripts verify the finite objects stated in their companion proofs. They are not substitutes for the topological or analytic steps.
