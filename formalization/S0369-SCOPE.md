# S0369: distinct-summands Balog–Szemerédi counterexample — full ranked closure

Status: ✅ `KiwiLean.S0369.s0369_ranked_closure` packages the complete ranked scope and passes the strict three-module cold replay with 33 allowed-axiom reports.

The closure structure has four components: `minimax`, `negative`, and `aspect`, with `minimax` further containing `lower`, `upper`, and `upperRectangles`. Thus the quantitative minimax statement, the unqualified negative answer, and failure at arbitrarily slowly diverging aspect ratio are all explicit Lean objects, not just comments.

## Ranked lower examples for every `n ≥ 1`

`Main.lean` now proves `lower_bound_strong`, the strengthened digit-box estimate

```text
(c^3/16)(1+n/q)q^n ≤ |A'+B_I|.
```

The original `lower_bound` interface with constant `c^3/32` is retained as a wrapper, so all aspect-ratio proofs are unchanged. For `q = ⌈1/ε⌉`, the proof establishes `1 ≤ εq ≤ 2`. Consequently `1+εn ≤ 2(1+n/q)`, and the strengthened estimate implies the exact ranked lower scale `(c^3/32)(1+εn)|A|`.

`ranked_lower_example` packages this for dimensions `n = m+2`. `ranked_lower_example_one` handles `n = 1` separately: every retained coordinate set is the whole one-element basis, and `fullSum` is an injective translate of `A`, so the bound follows from `|A'| ≥ c|A|` and `c²(1+ε) ≤ 32`. `ranked_lower_example_all` combines the cases into one theorem for every `n ≥ 1`.

Each lower example includes all required admissibility data: `2 ≤ q`, `1 ≤ εq ≤ 2`, density at least `1-ε`, strict restricted sumset `< |A|`, `|B| ≤ |A|`, and the exact lower bound for every retained `A'` and basis subset `B'`.

## Arbitrary-triple upper bound and rectangle witness

`Closure.lean` defines `genericFullSum` and `genericRestrictedSum` in any additive type with decidable equality. `genericFullSum_card_le` proves inclusion–exclusion for arbitrary `G ⊆ A×B`. `s0369_arbitrary_triple_upper` proves

```text
(1-ε)|A||B| ≤ |G|  and  |A+_G B| < |A|
    →  |A+B| ≤ (1+ε|B|)|A|,
```

with `|B| ≤ |A|`. `s0369_arbitrary_triple_upper_rectangles` additionally returns explicit retained subsets `A' ⊆ A` and `B' ⊆ B` satisfying the relative-size hypotheses and the upper bound; the proof takes the whole sets. This is the exact upper witness needed for the ranked minimum over rectangles.

## Negative answers and genuine aspect divergence

`no_uniform_constants_density` proves the unqualified negative answer with density `δ` directly for every `0<δ<1`, `0<c≤1`, and proposed `C`.

`aspect_ratio_failure_divergent` strengthens the imported aspect theorem with an arbitrary natural `K`. It proves all the previous density, strict restricted-sumset, retained-rectangle, and `ratio ≤ ω(|B|)` conclusions, and additionally `K|B| < |A|`. The proof chooses `H ≥ K` and uses `N < 2^N ≤ q^N`, hence

```text
K·N·L ≤ H·N·L < q^N·H·L.
```

Thus the aspect ratio itself is arbitrarily large while remaining below any prescribed diverging `ω`; the conclusion is not merely an upper bound on a possibly bounded ratio. The original `aspect_ratio_failure` remains available as a wrapper.

## Strict replay

From `formalization/` run `./replays/check-s0369.sh`. The script checks source hashes and recompiles `Main`, `Aspect`, and `Closure` sequentially from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires reports for the final closure structure and all new lower/upper/divergence theorems. All 33 reports contain only `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`, `native_decide`, or custom axiom in the S0369 sources. No ranked obligation remains.
