# R513 scope: degree-sequence hole in dimension ten

Status: ✅ `KiwiLean.R513.r513_ranked_closure` proves the complete ranked ten-vertex statement and passes the strict two-module cold replay with 12 allowed-axiom reports.

## Exact Lean statement

`Basic.lean` defines an edge as a `Finset (Fin 10)` and `edges` as all edges except the empty edge. For `H ⊆ edges`,

```lean
degreeSeq H i = (H.filter (fun e => i ∈ e)).card.
```

`Closure.lean` defines `degreeSequences` as the real casts of these degree sequences and

```lean
degreeSequencePolytope = convexHull ℝ degreeSequences.
```

The final theorem has the form

```lean
exists z : Fin 10 → ℤ,
  (fun i => (z i : ℝ)) ∈ degreeSequencePolytope ∧
  ∀ H : Finset Edge, H ⊆ edges → ¬(∀ i, (degreeSeq H i : ℤ) = z i).
```

The witness is

```text
z = (162, 171, 126, 102, 228, 58, 211, 266, 129, 196).
```

Thus an actual integer lattice point belongs to the actual convex hull of all simple-hypergraph degree sequences on ten vertices, but is not itself a degree sequence. Empty edges are excluded explicitly; including or excluding them would not change any degree sequence.

## Polytope membership

The exposing weight is

```text
w = (-4, -1, -16, -24, 18, -36, 13, 30, -15, 8).
```

`hole_certificate` kernel-checks the integer identity `2 * hole i = ∑ e ∈ edges, coeffNum e * indicator i e`, where `coeffNum` is `2` on positive-weight edges, `1` on zero-weight edges, and `0` on negative-weight edges. Division by two gives the real coefficient function `certCoeff`, with every coefficient in `[0,1]`.

`certCoeff_mem_hull` applies mathlib's product convex-hull theorem to the product of the sets `{0,1}`. The linear edge-incidence map and `LinearMap.image_convexHull` identify its image with `degreeSequencePolytope`; `image_edgeLinearMap_coeffVertices` proves that the Boolean coefficient vertices map exactly to the hypergraph degree sequences. Consequently `hole_mem_polytope` is membership in the genuine convex hull, not merely in an auxiliary coefficient set.

## Nonrealizability

The finite kernel certificates prove

```text
∑ e ∈ edges, max (weight e) 0 = 7089
∑ i, w i * hole i = 7089.
```

For a putative realization, `weighted_degree` identifies the weighted degree sum with the sum of its edge weights. Termwise comparison with `max (weight e) 0` and `Finset.sum_eq_sum_iff_of_le` then force every positive-weight edge to occur and every negative-weight edge to be absent. Hence a realization consists of all positive-weight edges plus an arbitrary subset of zero-weight edges.

`zeroEdges_eq` kernel-checks that there are exactly the nine displayed zero-weight edges. On coordinates `{2,5,7,8,9}` (zero-based, corresponding to `{3,6,8,9,10}` in the manuscript), the sum over all positive edges is even and every zero-weight edge has even incidence. Every realization therefore has even parity on these coordinates. `not_even_holeParity` kernel-checks that the witness has odd parity, yielding `not_realizable`.

The explicit nine-edge classification is intentional: it avoids a memory-intensive universally quantified decidable parity proposition over all 1,024 edge sets. All finite computations use `decide +kernel`; `native_decide` is not used.

## Ranked boundary and verification

The ranked row asks for the ten-vertex hole. The manuscript's append-zero extension to every `d ≥ 10`, minimality of dimension ten, and uniform-hypergraph variants are not needed for this badge and are not claimed here.

From `formalization/` run:

```bash
./replays/check-r513.sh
```

The replay checks source hashes and rebuilds `Basic` and `Closure` sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires all 12 axiom reports, rejects forbidden placeholders/custom axioms, and confirms that every report uses only `propext`, `Classical.choice`, and `Quot.sound`. No ranked ten-vertex obligation remains.
