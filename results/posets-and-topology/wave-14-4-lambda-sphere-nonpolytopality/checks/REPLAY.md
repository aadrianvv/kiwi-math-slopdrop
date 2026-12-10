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
