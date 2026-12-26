# Degree 27: reproducible finite proof with bounded replay units

This supplements the [original reduced graph](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/9f90b8ee7422c540cb2161abb92c663c45d1d95e). It does not announce a completed degree or change the ranked statement. The two difficult individual 27-box targets have now passed native Lean, with both signs and the prescribed original source: [(2¹³,1)](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/86ff0dc3975fdb5372a003f8d01ce05cb56dd3f0) and [(4⁶,3)](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/362b5e7e039d3485cf59ab291e33d462aedd25f9).

## Why a second version?

The first isolated graph retained one file for all 55 small representation factors. Its ordinary compilation exceeded the memory budget; that is a build failure, not a proof status. This version divides exactly those 55 statements (79 prescribed signs, all in degrees at most 12) into 30 files. Each still refers to genuine symmetric/exterior constituents. The 39 compact targets combine these factors by the original transfer lemmas, including the separately certified S21 rectangle. No new positivity assumption is used.

A separate purely decidable scan checks all 1,398 tall targets needing the narrow-width branch: the original list has 912 rank witnesses, 446 earlier-source routes, 39 listed compacts, and one two-column edge. The rank-witness predicate is definitionally the same one used by the semantic proof. The scan proves only that the data satisfy the predicates; the eventual original all-tableaux endpoint also needs every mathematical soundness and donor application in the graph.

| Source-graph scope | Original | Narrow, bounded units | Uncached at this snapshot |
|---|---:|---:|---:|
| Kiwi S0047 modules | 1,680 | 764 | 1,210 → 312 |
| All locally replayable modules, including pinned external representations | 1,961 | 1,043 | 1,222 → 322 |

The reduced S0047 graph shares 704 modules with the original, removes 976, and adds 60 modules, including the terminal theorem. The 35 extra units over the original reduced graph are mostly small independent certificates. Unlike the mathematical graph counts, the cache snapshot depends on the time of measurement. **Neither count is an estimate of correctness or a verified percentage.**

## Reproduction

In a checkout containing the cited strict endpoints, from the repository root:

```sh
python3 make-slim-degree27.py --formalization formalization --output-root build/degree27 --broad-source Middle27SparseComplete.lean --verify-provenance slim27-provenance.json
```

This checks input and generated-source SHA-256 values against the manifest. The compressed graph companion records direct imports and local recursive dependency signatures. The final target is `KiwiLean.S0047.Middle27OriginalComplete.degree_27_optimal`. A generated `.lean` file, a numerical certificate, and a strictly compiled theorem are distinct things.
