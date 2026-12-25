# R001 scope: Ehrhart fluctuations, face indices, and period spectra

Status: ✅ `KiwiLean.R001.r001_ranked_closure` proves the complete ranked statement and passes the strict 100-module cold replay with 264 allowed-axiom reports.

## Ranked statement and Lean semantics

The formal parameter `d > 0` uses `HostAxis (d-1) = Fin 2 ⊕ Fin (d-1)`, of cardinality `d+1`; thus the ambient polytope dimension is at least two exactly as in the manuscript. The closure keeps three obligations independently quantified:

1. **Fluctuation characterization.** For every positive index chain `M` with `M (d+1) = 1`, every target family `g`, and either symmetry choice,
   ```lean
   R001Realization d M g symm ↔ R001Eligible d M g.
   ```
   A realization contains an actual rational convex-hull polytope with nonempty interior, optional origin symmetry `P = -P`, a positive common integer scale `N`, an `EhrhartPresentation` giving the literal positive-dilation lattice counts, the fluctuation identities `coeff i (E k) - coeff i (E 0) = N * g i k`, and exact face-index equivalences
   ```lean
   AllFacesMeetLattice P i k ↔ M i ∣ k
   ```
   for every positive `k`. Eligibility gives the lower-degree periodicity/zero conditions and the nonnegative sawtooth representation in the penultimate degree, including the exact denominator-LCM condition. This conjunct does not depend on any period-sequence hypotheses.

2. **Fixed-index period spectrum.** For the same actual lattice-count presentation and exact face indices, prescribed least periods are possible exactly when every lower `p i` is positive and divides `M i`, `p d = M d`, and `p (d+1) = 1`. `LeastPeriod` is proved through the divisibility iff for every positive natural translation, not merely through existence of one period.

3. **Minimal simultaneous indices.** For every positive period family with `p (d+1) = 1`, the suffix-LCM family `suffixPeriodLCM d p` is realized simultaneously with those exact least periods and exact face indices, again with optional origin symmetry.

The construction and necessity arguments use actual lattice counts, primitive facets, local cap/cut counts, exact exposed-face indices, and local character/Bernoulli calculations. No published characterization, external computation, or sanity script is a Lean premise.

## Ranked boundary

This covers prescribed periodic fluctuations up to one common positive scale, exact face indices, optional central symmetry, the full fixed-index least-period spectrum, and minimal suffix-LCM indices. The ordinary polynomial part and the least achievable common scale remain open, exactly as in the ranked row. Wave 3.7's unscaled period-sequence construction is a separate closure.

## Verification

From `formalization/` run:

```bash
bash replays/check-r001-cold.sh
```

The replay checks all 100 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 264 reports use only `propext`, `Classical.choice`, and `Quot.sound`; nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. Two broad/transitive imports were made explicit during the audit (`Convex.Combination`/`Tactic` and `Analysis.Normed.Affine.AddTorsorBases`); these infrastructure changes did not alter any theorem statement or proof.
