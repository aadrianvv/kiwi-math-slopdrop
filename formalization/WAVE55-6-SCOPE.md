# Wave 55.6 scope: arbitrary integer sumset-intersection spectra

Status: ✅ `KiwiLean.Wave55_6.wave55_6_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with 8 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks for every `X ⊆ ℕ` with `1 ∈ X` to be the sumset-intersection spectrum of a strictly decreasing sequence of sets of integers, using cancellation packets and positional coding.

`wave55_6_ranked_closure` takes an arbitrary `X : Set ℕ` and `h1 : 1 ∈ X`, and constructs `A : ℕ → Set ℤ` with:

```text
StrictAnti A
(⋂ q, A q).Nonempty
∀ k, 1 ≤ k → (sumset k (⋂ q, A q) = ⋂ q, sumset k (A q)) ↔ k ∈ X.
```

`sumset k B` is the actual order-`k` iterated sumset: there is a function `Fin k → ℤ` with every value in `B`, and the sum of all `k` values is the result. Repeated summands are therefore allowed, as required. The positive-order hypothesis `1 ≤ k` is explicit in every spectrum quantifier. Lean also permits `0 ∈ X`; this has no effect on the positive-order spectrum and makes the theorem marginally more general, not weaker.

The sequence is indexed by all `q : ℕ` and is strictly decreasing at every index. Reindexing by `q+1` gives the manuscript's positive-index sequence with the same intersection and spectrum. The ambient set at every stage is a subset of the fixed additive group `ℤ`, independent of `X`.

## Construction and premises

`Wave55_6.lean` proves the complete construction locally. It defines baseline choices, signed cancellation packets, finite-support coordinates, positional integer encoding, and the decreasing encoded stages. It proves strict descent, identifies the intersection with the baseline stage, and proves both directions at every positive order:

- included orders use packet cancellation, baseline absorption, and reconstruction of a representation in the intersection;
- excluded orders use an explicit obstruction present in every stage's order-`h` sumset but absent from the baseline order-`h` sumset.

The signed-digit separation and support-cutoff lemmas are proved in Lean. No external computation, published realization theorem, or additional spectrum hypothesis is a premise. The optional Python sanity check is not used by the proof.

## Ranked boundary

The result concerns sumset-intersection spectra in the fixed group `ℤ`. It does not claim the separate product-set semigroup classification, affine-invariance variants, or prescribing the intersection itself in advance. Those are outside this ranked row.

## Verification

From `formalization/` run:

```bash
./replays/check-wave55-6.sh
```

The replay checks source hashes and rebuilds `Wave55_6.lean` and `Wave55_6Closure.lean` sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires all eight named axiom reports, rejects `sorry`, `admit`, `native_decide`, and custom axioms, and confirms that every report uses only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
