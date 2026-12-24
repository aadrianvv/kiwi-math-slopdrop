# Wave 27.8 scope: K2,3-free medico graphs are partial cubes

Status: ✅ `KiwiLean.Wave27_8.wave27_8_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with 4 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks whether every finite `K_{2,3}`-free graph with a medico vertex embeds isometrically into a hypercube.

`NoK23 G` excludes two distinct vertices with three distinct common neighbors. `RootMedian G o x y m` is the literal three-distance median system, and the hypothesis `∀ x y, ∃! m, RootMedian G o x y m` says that `o` is a medico vertex with unique rooted medians.

The final theorem needs no separate connectivity assumption. `connected_of_rootMedian` proves `G.Connected` from that uniqueness: mathlib assigns junk distance zero to unreachable pairs, so an unreachable `x ≠ o` would make both `o` and `x` root medians for `(o,o,x)`, a contradiction. The root also supplies the `Nonempty` field required by mathlib's `Connected` structure.

For every finite such graph, the closure constructs an actual embedding

```text
f : V ↪ (V → Bool)
∀ x y, G.dist x y = hammingDist (f x) (f y).
```

Thus `f` is injective and preserves every graph distance exactly, which is an isometric embedding into a Boolean hypercube. The underlying layer construction also proves the finite-set symmetric-difference labeling and its cardinality formula.

## Ranked boundary

The separate regular-hypercube question and the omitted December 2026 Problem 5.2 section are outside this ranked row and are not claimed.

## Verification

From `formalization/` run:

```bash
./replays/check-wave27-8-partial-cube.sh
```

The replay checks source hashes and rebuilds `Wave27_8PartialCube.lean` and `Wave27_8Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All four reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected. No ranked obligation or hidden connectivity premise remains.
