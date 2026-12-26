# Degree 37 residual: numerical coverage and a compressed character criterion

**Scope:** numerical diagnostics only. This is not a Lean theorem, a completeness certificate for all 55 finite degrees, or a request to change the ranking badge.

Use the prescribed self-conjugate source `(10,7,6,3,3,3,2,1,1)`. The finite checks below take a **superset** of the remaining degree-37 targets required by `RadiusResidual`: the height, width and strip restrictions apply, and the explicit route and rectangle catalogues are removed. We deliberately ignore the further `¬ HasTransfer` restriction. Consequently the check is conservative as a numerical test. No representation-theoretic obligation is assumed because of this filter.

## Source-only tail estimate

Let `r` index conjugacy classes, `C_r` be the class size, `z_r = n!/C_r` be the centralizer order, and `σr` the square class. For source character `x` and target character `y`, the ordinary and twisted numerators are

```
O = Σ_r C_r x_r² y_r
T = Σ_r C_r x_{σr} y_r.
```

The two split multiplicities are `(O±T)/(2 n!)`. For integer-valued symmetric-group irreducible characters, column orthogonality gives `|y_r| ≤ floor(sqrt(z_r))`. The target row orthogonality gives `Σ C_r y_r² = n!`. Therefore, retaining any class subset `R`,

```
O ≥ K := Σ_{r∈R} C_r x_r² y_r − Σ_{r∉R} C_r x_r² floor(sqrt(z_r)),
|T|² ≤ n! · U, where U := Σ_r C_r x_{σr}².
```

Thus `K>0` and `K²>n!·U` suffice for strict positivity of both pieces. The tail and `U` depend only on the source, so can be computed once per degree. Retain all nonzero-source classes moving at most k points. Self-conjugacy makes the ordinary numerator invariant under transposing the target, and the universal twisted bound applies to either target.

For targets not resolved by this lower bound, calculate the two exact integers using the complete character sum rather than counting them as successes. The included standalone Python diagnostic derives characters using Murnaghan–Nakayama (with the hook-length dimension shortcut), checks the source row identity and odd-class vanishing, and uses exact integer inequality tests.

## Reproduction

From repository root:

```sh
python formalization/optional/s0047-finite-work/diagnostic-degree37-selective.py
python formalization/optional/s0047-finite-work/diagnostic-degree37-selective.py formalization /tmp/degree37-details.json
```

The first command reports the exact summary and SHA-256 digests of the source rows and both result lists. The second additionally emits per-target lower bounds or exact split multiplicities. Only the diagnostic is claimed here; the group-valued character, column orthogonality, table enumeration and finite arithmetic still need to be connected natively to the existing Lean Specht interfaces.

The 26 December run found 4,283 residual-superset targets. The source-only envelope certified 3,972 (92.74%): 991 with moved-point cutoff 3, 1,696 with cutoff 5, and the rest with cutoffs 6–20. Exact ordinary/twisted sums certified the remaining 311, with minimum signed multiplicity 225. The full standalone script reproduced those counts and emits the summary alongside this note. This identifies a potentially much cheaper route for native finite certificates, not a new fully verified placement.
