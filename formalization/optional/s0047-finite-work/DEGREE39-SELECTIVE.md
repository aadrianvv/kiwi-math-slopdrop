# Degree 39 selective signed-square diagnostic

**Numerical certificate only.** Extends the method and proof explanation in [degree 37](DEGREE37-SELECTIVE.md), without claiming a Lean verification or a new mathematical result.

The exact prescribed self-conjugate source is taken from `FiniteSources.lean`. The filtered set is a superset of the degree-39 structural residual, since the explicit route and rectangle catalogues and strip restriction are used but the additional negated HasTransfer condition is ignored. There are 8,749 targets.

Using exact integer source energies and the universal source-only bound, 8,309 pass the two-sign criterion (94.97%). Of these, 4,958 pass at moved-point cutoff 3 or 5 alone. The 440 other targets are checked by the full ordinary/twisted character sums. Every one has both multiplicities strictly positive; the minimum exact signed multiplicity among them is 479. Together the earlier degree-37 and the present degree-39 residual supersets cover 13,032 exact numerical checks.

Reproduce from repository root:

```sh
python formalization/optional/s0047-finite-work/diagnostic-selective-finite-residual.py 39 formalization /tmp/degree39-details.json
```

The output includes source and result-list digests. The same script supports the tested degree 37. The native adapters and actual finite-degree aggregation are still required.
