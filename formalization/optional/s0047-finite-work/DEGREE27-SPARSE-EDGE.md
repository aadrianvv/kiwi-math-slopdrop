# Degree 27: the last two-column sign test

For the prescribed self-conjugate source **(8,6,4,3,2,2,1,1)** and the target **(2¹³,1)**, both the symmetric and the exterior Kronecker multiplicities are strictly positive. [The checked theorem](../../KiwiLean/S0047/Middle27SparseEdge.lean) works with the original complex Specht modules, not surrogate lists of characters. Its only hypotheses are the indicated shapes and self-conjugacy.

The certificate reads 336 of the 3,010 target character classes and uses only the source dimension. After grouping 76 square images, the ordinary lower bill is `165276597299124395203191072000000`. The upper bill for the signed retained contributions is `9792669058287848556542080211520`. Applying the genuine Specht row norm to the unpaid indices leaves the strictly positive squared margin

```text
364011472407459196773907529096668208616743777190776702767507200
```

The [444-module native audit](../../audit/s0047-middle27/OriginalTwoColumn27-2026-12-26.json.gz) records the source, object and transitive-import signatures. The original-target binding and both-sign theorem use only `propext`, `Classical.choice`, and `Quot.sound`. The portable Murnaghan–Nakayama evaluator is identified with the canonical evaluator by [its independently checked bridge](../../KiwiLean/S0047/Finite26DirectAgrees.lean).

**Scope:** this settles this hard degree-27 target for both signs. The full degree uses the separately published reductions for other shapes and a degree-21 rectangular donor; this note does not claim their cold replay or a badge for the whole ranked problem.

Audit SHA-256 after gzip decompression: `f5a7828c378ed1eaa2db0f396cd32d46878178494ee189af6b0f74c5e93b4ef0`.
