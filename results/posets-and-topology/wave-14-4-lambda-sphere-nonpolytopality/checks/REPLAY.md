# Replay instructions — Wave 14.4 (Λ spheres are non-polytopal)

Environment: Python 3.13; `numpy`, `scipy` only for `independent_certificate_check.py`
(`pip install -r review/requirements.txt`). Run from this `checks/` directory.

| Script | Role | Runtime |
|---|---|---|
| `replay_lambda_certificates.py` | **THEOREM-CRITICAL.** Rebuilds Λ³₅, Λ³₆, Λ⁴₆, Λ⁴₇, checks facet retention and relative orientations, and verifies every step of the two certificates in `LAMBDA-CERTIFICATES.json` with integer sign logic. The 12 link identities it also checks are SANITY-ONLY (the general identity is Novik–Zheng 2020, Prop. 4.1). | < 1 s |
| `independent_certificate_check.py` | **THEOREM-CRITICAL re-verification** (added 2026-12; shares no code with the bundled scripts): construction cross-checked against Pfeifle's explicit Δ⁴ₙ facet list, certificate replay by signed union-find with every Plücker record also evaluated numerically as an identity, negative control of the facet-sign convention on random polytopes, retention/orientation up to n+6, link identities for 5 ≤ d ≤ 9. | ≈ 8 s |
| `search_lambda_signs.py [d] [nmax]` | Discovery search (sign closure over all 3-term relations). Not needed by the proof. | ≈ 7 s for `3 8` |

```
python3 replay_lambda_certificates.py
python3 independent_certificate_check.py
```

Expected output of the first command (sha256 of stdout
`56395543de6d24368b3b1a1331268f317233f47748e814f73ee1b265d52bf7a2`):

```
d,n= (3, 5) facets, retained facets, exact certificate steps= (30, 16, 91)
d,n= (4, 6) facets, retained facets, exact certificate steps= (60, 44, 162)
Both independent sign certificates and 12 source-link identity checks passed
```

Expected output of the second command (sha256
`a034f50cd75713ae4e9592ec11770be783cc076bc98331a61f8438b219fc1f9f`):

```
[1] Delta^4_n (6<=n<=10) from Definition 2.6 equals Pfeifle's explicit facet list
[2] Lambda^d_n: W_n, cs, orientable pseudomanifold, cs-ceil(d/2)-neighborly; n=d+1 cross-polytope
[3] facet-sign premise: one global sign on 30 random simplicial polytopes
[4] (d,n)=(3,5): 54 facet premises + 37 relation steps -> contradiction
[5] (d,n)=(3,5): premise facets coherently oriented in Lambda^3_m for m<=11
[4] (d,n)=(4,6): 107 facet premises + 55 relation steps -> contradiction
[5] (d,n)=(4,6): premise facets coherently oriented in Lambda^4_m for m<=12
[5] descent link identities hold for 5<=d<=9, d+1<=n<=d+3
ALL INDEPENDENT CHECKS PASSED
```

Optional: `python3 search_lambda_signs.py 3 8` finds no contradiction for the cross-polytope
Λ³₄ and finds sign contradictions for Λ³₅, Λ³₆, Λ³₇ directly.

## Lean and exact retention replay

From `formalization/`, with the pinned toolchain and the Python dependencies above, run

```bash
bash replays/check-wave14-4.sh
```

For every (d) ≥ 3 and (n) ≥ (d+1), `lambda_polytopal_classification` proves that the Λ sphere admits a convex boundary realization exactly when (n=d+1). The realization uses a full-dimensional convex hull, injectively labelled extreme points and the specified maximal proper exposed faces. The positive case uses the explicit signed coordinate vectors.

Lean proves the three-term identities for actual real determinants and derives strict bracket signs from the supporting hyperplanes of affinely independent facets. It checks both finite sign obstructions. In dimension three it covers both relative sign choices for the disconnected retained facets. The generator reproduces these Lean proof files from the bundled traces and constructs the additional dimension-three branch.

Lean proves `retainedTest retained3 3 5 = true` and `retainedTest retained4 4 6 = true`. The pointwise evaluator follows the Δ and ball recursions. For a boundary ridge it counts the possible extending vertices inside the proved label bound. Its correctness theorem identifies each test with membership in the original facet family. Kernel evaluation checks all 16 listed facets at indices 5 and 6 in dimension three and all 44 at indices 6 and 7 in dimension four. The standalone executable checks the result independently by constructing the facet families. The two original certificate replays run separately. Their random-polytope and sample-link checks are sanity checks.

Lean proves retention for every later index. For descent it proves a fixed-face identity directly from the recurrence. The link of `{-3,4}` in Λ of dimension (d+2) at index (n+2) is Λ of dimension (d) at index (n), with nonzero absolute labels shifted up by two. Quotienting by the span of the face columns transports a supporting configuration to its link. This argument covers all admissible parameters and uses no external orientation, face-figure or last-link premise.
