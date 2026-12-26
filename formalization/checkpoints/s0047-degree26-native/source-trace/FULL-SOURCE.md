# Complete character of the prescribed degree-26 source

For the Young diagram **(7,6,4,4,2,2,1)**, the fixed table now gives the actual complex Specht character on **every permutation of 26 letters**. The 2,436 conjugacy classes include **610 nonzero values and 1,826 genuine zeros**. The identity value, hence the representation dimension, is **1,460,244,240,000**.

**What changed.** The [earlier checkpoint](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/4d67e3b4c42a95c9c0ce281bdbef18cf44053a8a/formalization/checkpoints/s0047-degree26-native/source-trace) proved 484 of the proposed nonzero values. The remaining 126 have now been verified using the same canonical character recurrence. The nonzero entries already exhaust the irreducible row norm, 26!. Every class has positive size, so there is no norm left for a nonzero entry anywhere else. This last step is part of the theorem, not an extrapolation from the explicit entries.

**Strict Lean endpoint:** [`SourceTrace.full_source_row`](../../../KiwiLean/S0047/Finite26SourceTraceComplete.lean). It quantifies over every tableau indexing this source and every permutation of `Fin 26`. It compiles with warnings and `sorry` treated as errors, using only `propext`, `Classical.choice` and `Quot.sound`. This is a fixed-degree source-character theorem. It does **not** by itself prove the required positivity for all target partitions, the whole degree-26 case, or the ranked all-degree theorem.

## The table

[Download the compressed CSV](fixed26-character.csv.gz) or [regenerate it with Python](export-fixed26.py) from the exact Lean weights file:

```sh
python3 export-fixed26.py ../../../KiwiLean/S0047/FiniteOracle26NativeWeights.lean > character26.csv
```

The `partition` column gives all cycle lengths, including fixed points. The `class_size` column is the number of permutations of that type. The final three columns are the source character χ and the characters of its symmetric and exterior square. The two derived columns are computed as (χ(g)² ± χ(g²))/2. They are **traces on classes, not irreducible multiplicities**. The exporter separately checks the group order, row norm, both signed energies, and the trivial/sign projections. The uncompressed CSV SHA-256 is `ed916754835395bd9bdf89239879c1fa6a7d52c0047071ab14ebe9e1de097343`.

## Reproduce the proof

From this directory, with Lean 4.35.0, the pinned Mathlib and the project's pinned S0047 OAI / TauCeti sources:

```sh
python3 replay-source-trace26.py full-source-native.json.gz \
  --formalization ../../.. --saxl /path/to/saxl-source-root --tau /path/to/tauceti-source-root
```

This checks all source hashes and the exact import graph. Add `--objects /path/to/new-empty-directory` to recompile the full project closure and inspect the endpoint's axiom list. The [native receipt](full-source-native.json.gz) names **670** non-Mathlib inputs: 405 KiwiLean, 217 TauCeti and 48 OAI. It also names 352 external package leaves. Its uncompressed SHA-256 is `638932e6275b13f6947a22f7913e0a376ad45a85ab43a66db21edc85004a3e39`.
