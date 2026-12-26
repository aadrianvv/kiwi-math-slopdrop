# Fixed degree 26: source-character checkpoints

**Current:** [The complete source character on all 2,436 classes, with the downloadable table and replay receipt](FULL-SOURCE.md).

## Earlier checkpoint: 484 nonzero entries

This is progress on S0047, not a proof of the whole ranked statement or even all of degree 26.

The prescribed source has Young diagram `[7,6,4,4,2,2,1]`. In the standard partition order, the last 2,149 of the 2,436 conjugacy classes contain **484 of the proposed 610 nonzero source values**. Each of these 484 integers has now been identified with the **actual complex character** of that Specht module, for every permutation in its class and every tableau indexing this source. This does not yet assert that any of the omitted entries is zero. The first 287 classes, with the other 126 proposed nonzero entries, are deliberately outside this claim.

* [`SourceTrace.suffix_nonzero`](../../../KiwiLean/S0047/Finite26SourceTraceSuffix.lean) is the native theorem. It combines the checked canonical character evaluator with the certified suffix predicates, not an unchecked character table. The integers 484 and 126 count entries in the concrete table; Lean quantifies over every qualifying permutation rather than trusting that count.
* [`SourceTrace.norm`, `energy_checked` and `genuine_of_rows`](../../../KiwiLean/S0047/Finite26SourceTrace.lean) connect the concrete classical class sizes to the source norm, the two signed candidate energies and the exact missing premise. The source norm is `26!`. The positive and negative signed candidate energies are respectively `4548152241061651982837811800191685384208384000000` and `4548152241036596391284693071097124033134592000000`. These identities alone are not positivity of either target multiplicity.
* The remaining source test has a clear payoff: once the 126 remaining nonzero values are authenticated, row orthogonality and the positive sizes of the classes force zero at every omitted position. The target inequalities and structural boundary are separate requirements for a complete degree theorem.

## Replay

Check out the immutable commit containing this directory. Use Lean 4.35.0 and the pinned Mathlib. The previously pinned S0047 OAI and TauCeti source providers must be reconstructed as described in the finite-work checkpoint. All KiwiLean sources for this slice are ordinary tracked files.

From this directory, verify every non-Mathlib source hash and dependency before compiling:

```sh
python3 replay-source-trace26.py native-484-source-values.json.gz \
  --formalization ../../.. --saxl /path/to/saxl-source-root --tau /path/to/tauceti-source-root
```

Add `--objects /path/to/new-empty-object-dir` to recompile each non-Mathlib proof and enforce the three-axiom allowlist. Add `--fresh-kernel` for Lean's additional declaration check; it is optional and is not part of the reported run. The two compressed receipts preserve the exact source SHA-256, imports and local native object hashes; the replay checks source hashes, not cross-machine identity of compiled objects.

The larger receipt covers **588 non-Mathlib modules** (323 KiwiLean, 217 TauCeti and 48 OAI), plus 352 external package leaves. Its uncompressed SHA-256 is `08fc4594ad055627786eb49638e0fadf7b235e675f049bac76df9e43ee00bbb4`. The actual endpoint passed native compilation with warnings and `sorry` as errors and only `propext`, `Classical.choice` and `Quot.sound`.
