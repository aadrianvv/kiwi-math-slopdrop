# S0369: distinct-summands Balog–Szemerédi counterexample — partial

Status: 🟡 substantial verified constructions and a new arbitrary-triple upper bound, but **not a full ranked closure**. The imported claim of complete minimax scope was audited and rejected.

## Verified digit-box development

`KiwiLean/S0369/Main.lean` works with `A₀ = {0,…,q-1}^n`, the standard-basis second summand, and the graph retaining pairs whose selected digit is at most `q-2`.

- Exact box, fibre, graph, overflow, and restricted-sum cardinalities are proved, including `card_graphPairs_univ` and `graphSum_card_lt`.
- `sum_XI`, `sum_XI_sq`, and `variance_bound` prove the first/second moments and centered variance estimate over an arbitrary coordinate set.
- `bad_card_bound`, `good_lower`, and `lower_bound` prove the Chebyshev split and the explicit lower estimate `(c^3/32)(1+n/q)q^n ≤ |A'+B_I|` for the stated rectangle hypotheses.
- `fullSum_card_le` proves inclusion–exclusion for the digit construction, and `fullSum_univ_card_le` proves the matching upper estimate for the whole digit box and basis.
- `no_uniform_constants_density` in `Closure.lean` gives the unqualified negative answer with density `δ` directly: for every `0<δ<1`, `0<c≤1`, and proposed `C`, some digit-box graph is `δ`-dense, has restricted sumset strictly smaller than `|A|`, and makes every retained rectangle have full sumset larger than `C|A|`.

## Verified aspect-ratio refinement

`KiwiLean/S0369/Aspect.lean` multiplies the digit example by an interval.

- `card_allA`, `card_allB`, `card_edges_ge`, `density_ge`, `card_prodSum`, and `prodSum_card_lt` verify the product sets, density, and strict restricted-sum obstruction.
- The fibre decomposition through `fullRect_lower` proves every retained rectangle has full sumset at least `(c^4/512)(1+N/q)|A|`, uniformly in interval length.
- `aspect_ratio_failure` proves the negative answer for every diverging `ω : ℕ → ℕ`: the resulting examples satisfy `|A| ≤ ω(|B|)|B|` and `|B| ≤ |A|`, with density `δ` directly and every retained rectangle larger than `C|A|`.

## New arbitrary-triple upper bound

`KiwiLean/S0369/Closure.lean` defines `genericFullSum` and `genericRestrictedSum` in any additive type with decidable equality. `genericFullSum_card_le` proves inclusion–exclusion for an arbitrary `G ⊆ A×B`. `s0369_arbitrary_triple_upper` then proves, for arbitrary finite `A,B,G` with `B.card ≤ A.card`,

```text
(1-ε)|A||B| ≤ |G|  and  |A+_G B| < |A|
    →  |A+B| ≤ (1+ε|B|)|A|.
```

This is the general upper half of the ranked minimax estimate, not merely the digit-box special case.

## Outstanding ranked obligation

The general lower half at the ranked density is still open. In particular, `example_rectangle_lower` assumes `εq ≤ 1`, while the digit graph has density `1-1/q`, so admissibility at density at least `1-ε` requires `1-1/q ≥ 1-ε`, equivalently `εq ≥ 1`. Those hypotheses align only in the reciprocal case `εq = 1`; the imported claim that the two theorems covered arbitrary `ε` was incorrect.

A full closure still requires the ranked lower estimate at density `1-ε` for every `0<ε<1`, with the manuscript's exact `(c^3/32)(1+εn)` scale and all rectangle quantifiers, or a correctly justified equivalent formulation. The existing `lower_bound` in terms of `n/q` is verified, but it has not been correctly instantiated to that complete ranked statement. No ✅ badge is claimed.

## Strict replay

From `formalization/` run `./replays/check-s0369.sh`. The script checks source hashes and recompiles `Main`, `Aspect`, and `Closure` sequentially from an empty local olean directory with warnings as errors and `--error=hasSorry`. All 25 reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The replay name and output deliberately describe the proved examples, aspect refinement, and arbitrary-triple upper bound, not a full closure.
