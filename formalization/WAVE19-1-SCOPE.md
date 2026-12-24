# Wave 19.1 scope: exact invariant triangulation denominator

Status: ✅ `KiwiLean.Wave19_1.wave19_1_ranked_closure` proves the complete ranked statement and passes the strict eight-module cold replay with 21 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row asks for the exact invariant triangulation denominator for products of two regular simplices and an unbounded gap over the group exponent. It refutes only the first clause of Stapledon's question, not the separate effectiveness clause.

For every finite group `H` and both `regular = false` and `regular = true`, `TriangulationDenominators H regular` contains exactly the positive `N` divisible by `Fintype.card H`. A member is witnessed by an actual `Geometry.SimplicialComplex ℝ (PairSpace H)` with:

- finite face set and `K.space = productSimplex H`;
- invariance under both independent actions `shiftPair g h` for all `g h : H`;
- every vertex coordinate in both factors of the form `z / N` for some integer `z`; and
- when `regular = true`, a genuine lifting height function whose exposed lower faces are exactly the complex faces through `RegularByLifting`.

Membership in `productSimplex` supplies nonnegativity and coordinate sum one in each factor, so the coordinate condition is the stated affine integer lattice, not an unrelated ambient lattice. The closure theorem proves the membership iff and `IsLeast (TriangulationDenominators H regular) (Fintype.card H)` for every finite group and both modes.

For every proposed factor `B`, `stapledon_unbounded_denominator_ratio` chooses `r = B+1` and proves that the exponent of `ElementaryRegular 2 r × ElementaryRegular 2 r` is exactly two, the regular denominator `2^r` is attained, and every ordinary invariant triangulation denominator `N` satisfies `B * 2 < N`. Thus the required denominator/exponent ratio is unbounded even though a regular triangulation exists at the exact minimum.

## Local mathematical inputs

The necessity argument, equivariant face centers, chain complex, product-simplex coverage, ordinary denominator construction, and regular lifting are all proved in the eight local modules. Stapledon's theorems are credit and context, not unstated Lean premises. The abelian Ehrhart-effectiveness companion is not used.

## Ranked boundary

The separate effectiveness of `h^*_N` at the exponent, including its abelian companion, is outside this ranked row and is not claimed as formalized here.

## Verification

From `formalization/` run:

```bash
./replays/check-wave19-1.sh
```

The replay checks source hashes and rebuilds eight local modules sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires the necessity, ordinary and regular denominator, least-denominator, exponent, unbounded-ratio, and final-closure axiom reports; rejects `sorry`, `admit`, `native_decide`, and custom axioms; and confirms that all 21 reports use only `propext`, `Classical.choice`, and `Quot.sound`. No ranked obligation remains.
