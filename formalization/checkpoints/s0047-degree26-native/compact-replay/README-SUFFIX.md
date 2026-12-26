# Degree 26: the complement of the upstream atlas prefix

**Scope.** This is an alternative replay route for one finite degree of S0047. A generated source file, a passing isolated arithmetic check, and acceptance of the full signed Specht theorem are different milestones. This directory alone is not a degree closure or a ranked-placement badge.

The [pinned Work handoff](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/901802aa44bd2666f1bb168f94a367f88b36299f/formalization/KiwiLean/S0047) contains seven real degree-26 certificate modules. Their 62 literal groups account for the **first 287 of 2,436 partition shapes**, in exactly the enumerator's order. The new files cover only the missing 2,149 shapes. Within the 1,110 targets requiring numerical certification after local representation-theoretic reductions, the split is 280 upstream and 830 in the suffix. Of 6,070 target character reads before deduplicating transpose partners and repeated states, 4,483 are upstream and 1,587 in the suffix. The two sets are disjoint by position, not merely by count.

## Proof route

1. Reuse the upstream prefix proofs of its source hints and its target checks. Retain the original degree-26 source, class weights, trace bounds, limits and four prescribed exceptional conclusions.
2. On the suffix, there are 484 nonzero candidate source values to authenticate. Together with the needed target trace reads there are 1,977 distinct initial character queries. Their exact rim-hook recurrence DAG has 8,620 states. A 16-bucket sparse cache stores the 2,309 expensive nodes; the evaluator runs the actual defining recurrence on cache misses. The bucket certificates demand that *every listed value* agrees with one step of that recurrence. Thus a fully checked `fitted_eq` proves equality to the direct evaluator at **every input**, not just the printed roots. The exact prefix inequalities use both exchange signs separately.
3. Check all suffix groups and the literal `drop 287` coverage identity. The join uses `take_append_drop` on the same full catalogue and combines the actual upstream prefix facts, the normalization and signed-energy bills, the finite boundary lemmas, and the degree-22 donor to obtain `FiniteAtlas26.NativeSuffixJoin.degree_26_optimal`. Nothing about the prefix is promoted merely because it was in a handoff.
4. The *optional import slice* moves the exact two-line Boolean predicate `KiwiLean.S0047.FiniteCore.sixOffCheck` into its own leaf. Its qualified name, type, body and transparency are unchanged. `FiniteOffPrefix` imports the leaf and retains the original mathematical theorem. `FiniteAtlas26Data` imports the leaf instead of the large theorem. The 16 shared upstream tree files and all seven atlas block files retain their original bytes. This reduces the seven-prefix non-Mathlib closure from 1,476 to 431, and the combined degree-26 route from 1,777 to 876. The patch can be confined to an isolated build overlay; no checkout changes are necessary.

## Reproduce the exact sources

Let `F` be the `formalization/` directory of the pinned Work commit above, `G` this generator directory, and `W` an empty working directory. Reconstruct the two original optional dependencies as in [the main reproduction instructions](README.md). Then:

```sh
python3 -B "$G/reconstruct26.py" "$F" "$W/generated"
KIWI_FORMALIZATION="$F" KIWI_CERT_OVERLAY="$W/generated" \
  python3 -B "$G/reconstruct-suffix26.py" "$W/complement-manifest.json"
cmp "$G/complement-manifest.json" "$W/complement-manifest.json"
python3 -B "$G/thin-prefix-import26.py" "$F" "$W/generated" \
  --saxl "$W/saxl" --tau "$W/tau" --apply
python3 -B "$G/check_suffix26.py" --formalization "$F" \
  --overlay "$W/generated" --saxl "$W/saxl" --tau "$W/tau" --plan-only
```

The plan checks 195 new suffix modules, 89 reusable generated modules, two import-slice files in the actual endpoint closure, **309 canonical Kiwi sources**, 52 OAI sources and 229 TauCeti sources. All 309 canonical Git-blob hashes match the [S0047 subtree at the Work pin](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/901802aa44bd2666f1bb168f94a367f88b36299f/formalization/KiwiLean/S0047), Git tree `d4590b5c9c067bbdd133a5113934d46fbf72476f`. The replacement for the monolithic `FiniteOffPrefix` is supplied for semantic compatibility with its other consumers; this endpoint deliberately does not import it.

Remove `--plan-only` and add a separate `--objects "$W/output"` directory for a strict native run on pinned Lean 4.35.0/mathlib. Optionally add `--kernel` or `--fresh-kernel` for Lean's additional declaration check. Only a successful final endpoint run licenses a degree-26 completion claim.

## Verified numerical normalization

The [native normalization receipt](degree26-weights-native.json) covers all 2,436 rows of the source norm and both twice-signed energies, and records the exact earlier candidate source/target predicate scope separately. The source norm is 26!. This checks the numerical table, not by itself its identification with the genuine irreducible character or the two signed multiplicities at every target.

## First disjoint native block

The [first complement receipt](first-complement-native.json) covers the next 32 catalogue partitions **after the full 287-shape Work prefix**. All 32 require actual spectral tests: both numerical inequalities passed, using 69 target character reads and 17 nonzero candidate-source reads. The same receipt verifies the first 24 cache consistency equations; the complete 2,309-equation recurrence certificate and the representation-theoretic endpoint remain separately required. The released checker explicitly audits the final theorem’s axiom set before declaring success.

## First 128 disjoint shapes

The [native object-and-dependency receipt](first-128-complement-native.json) covers positions **288–415** of the literal degree-26 catalogue (one-based): 128 shapes outside the upstream prefix. The checked source and target predicates include **127 nontrivial two-sign spectral tests**, 300 target character reads and 52 nonzero proposed source values. All 140 entries in cache bucket 0 passed their defining recurrence checks. The target checks use the proposed cached evaluator; truth of the whole fitted evaluator and identification of the genuine Specht character are separate proof gates.

The actual checked sources for these four blocks, their data and their complete bucket-0 consistency proof are provided under [the S0047 module directory](../../../KiwiLean/S0047). The generator still reproduces all 195 planned suffix modules, including those not yet claimed as checked here. The full aggregate explicitly parenthesizes its dropped catalogue before taking `List.all`; this only changes the uncompiled join source, not a single checked input row.
