# The finite strip data: a bounded replay of the original 49 witnesses

The original `FiniteStripReconstructionTable.lean` checks all 49 donor choices, gaps, transposed rows and permutations in one kernel computation. This replacement distinguishes a memory limit reached by that computation from a mathematical failure. Every original row, definition, public theorem name and statement is retained.

* `Middle27StripData.lean` copies the exact original finite table into a disjoint namespace, including the same `Fin 49` indexing, `Fin 55` donor, gap and `StripOK` predicate.
* `Middle27StripRows00.lean` through `08.lean` prove the literal `StripOK j` row by row. Lean's definitional reduction identifies both row lists with the genuine sources from `finiteSourceRows`; each comparison includes the strict donor inequality, both nonzero strips, the exact box count, the complete conjugate-table identity, and a permutation of the resulting row lengths. The transposition proof calls the existing `FiniteCore.short_turn` theorem. No data are inferred from numerical testing alone.
* `Middle27StripAll.lean` eliminates all 49 possible indices, then identifies the original Boolean table check. The compatibility source is the original module with only its import and one proof body changed. In a separate object tree it proves the original `KiwiLean.S0047.FiniteCore.strip_data_ok` for every `a : Fin 49`.

To reproduce the source transformation, run:

```sh
python3 make-bounded-strip49.py --formalization formalization --output-root build/strip49
```

All inputs to this command are read-only. The nine proof files are in the output tree and the canonical-name source is in its separate `strip49-compat` subdirectory. Verify the input and output hashes in `strip49-provenance.json` before using the compatibility file in another checkout. The repair neither changes multiplicities nor proves completeness of any degree by itself.
