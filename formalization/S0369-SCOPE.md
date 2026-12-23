# S0369: distinct-summands Balog–Szemerédi counterexample

The Lean development has two files and covers the whole ranked scope of
[Croot–Lev (2007), §4.9](../results/number-theory-and-additive/s0369-tao-distinct-summands-balog-szemeredi/PROOF.md),
including the negative answer at an arbitrarily slowly unbounded aspect ratio.

## The digit-box example (`KiwiLean/S0369/Main.lean`)

Work in the digit box `A₀ = {0,…,q-1}^n` with second summand the standard basis `e_1,…,e_n` and the
graph `G` keeping the pairs `(a, e_i)` whose digit `a_i` is at most `q - 2`.

- `card_box`, `card_fiber`, `removeNth_fiber_image`, `card_fiber2`: the box and its one- and
  two-coordinate fibres have `q^n`, `q^(n-1)` and `q^(n-2)` points.
- `addE_inj_core`: `a + e_i` determines the pair whenever the `i`-th digit is maximal — the pairs the
  graph drops, whose sums leave the box.
- `pow_succ_sub`, `card_fiber_le`, `card_graphPairs_univ`: the graph has
  `n (q-1) q^(n-1)` edges, i.e. density `1 - 1/q`; `card_graphPairs_ge` converts this into
  `(1 - δ) q^n n ≤ |G|` whenever `1 ≤ δ q`.
- `graphSum_card_lt`: the restricted sumset is strictly smaller than the box, so the
  `K = 1` case of the question applies strictly.
- `sum_XI`, `sum_XI_sq`, `sum_XI_cast`, `sum_XI_sq_cast`, `variance_bound`: the first and second
  moments of the number of maximal digits over any coordinate set `I`, and the centred second moment
  bound `∑ (X - |I|/q)^2 ≤ (|I|/q) q^n`.
- `bad_card_bound`, `good_lower`: the Chebyshev split. The rows with fewer than `|I|/(2q)` maximal
  digits contribute at most `4 q^(n+1)/|I|`, and the remaining rows alone force
  `|A' + B'| ≥ (|A'| - |bad|) |I|/(2q)`.
- `lower_bound`: for every `A'` with `|A'| ≥ c q^n` and every `I` with `|I| ≥ c n`,
  `(c^3/32)(1 + n/q) q^n ≤ |A' + B_I|`. `example_rectangle_lower` is the same statement in the
  ranked `ε` form, `(c^3/32)(1 + ε n) q^n ≤ |A' + B_I|` under `ε q ≤ 1`.
- `fullSum_card_le`: inclusion–exclusion, `|A + B| ≤ |A +_G B| + (|A||B| - |G|)`.
- `fullSum_univ_card_le`: the matching upper bound `|A₀ + B₀| ≤ (1 + ε n) q^n` under `1 ≤ ε q`.
- `no_uniform_constants`: for every `0 < δ < 1`, every `c ∈ (0,1]` and every proposed `C` there are
  `m, q` with a `δ`-dense graph whose restricted sumset is strictly smaller than `|A|`, and for which
  **every** rectangle with `|A'| ≥ c|A|`, `|B'| ≥ c|B|` has full sumset larger than `C|A|`.

This covers both halves of the ranked minimax `Θ_c(1 + ε n)`: the lower bound on the example and the
upper bound for arbitrary triples.

## The aspect-ratio refinement (`KiwiLean/S0369/Aspect.lean`)

The product of the digit example with an interval.  For `N = m + 1 + 1`, `H, L ≥ 1`, the first set
is `A = A₀ × {0,…,HL-1}`, the second `B = B₀ × {0,…,L-1}`, and the graph keeps the pairs whose digit
is at most `q - 2` whose last coordinates sum to at most `HL - 1`.

- `card_allA`, `card_allB`: `|A| = q^N (HL)` and `|B| = N L`.
- `lastSmall`, `card_lastSmall`, `card_edges_ge`: the graph has at least
  `N (q-1) q^(N-1) ((HL - L) L)` edges.
- `density_ge`: hence `δ |A| |B| ≤ |G|` whenever `δ ≤ (1 - 1/q)(1 - 1/H)`.
- `prodSum_eq_imageSet`, `card_prodSum`: the restricted sumset is exactly
  `(A₀ \ {0}) × {0,…,HL-1}`, so `|A +_G B| = (q^N - 1)(HL)`; `prodSum_card_lt` is the strict
  inequality at `K = 1`.
- `card_eq_sum_slice`, `fibA`, `fibB`, `card_eq_sum_fibA`: the fibre decomposition of a rectangle
  over its digit row.
- `bigRows`, `bigCols`, `bigRows_card`, `bigCols_card`: the rows and indices carrying a fibre of
  length at least `c/2` of the maximum still have relative size at least `c/2`.
- `slice_lower`: every slice of the full sumset over a digit sum in `P + Q` has at least `c/2 (HL)`
  points, because the last coordinates contain a translate of a large fibre.
- `fullRect_lower`: for every rectangle with `|A'| ≥ c|A|`, `|B'| ≥ c|B|`,
  `(c^4/512)(1 + N/q) |A| ≤ |A' + B'|`, uniformly in `L`.  This is `≫_c (1 + N/q)|A|` in the
  manuscript's notation.
- `card_allB_le_allA`: the aspect ratio obeys `|B| ≤ |A|`.
- `aspect_ratio_failure`: for every `0 < δ < 1`, every `c ∈ (0,1]`, every proposed `C` and every
  function `ω` diverging to infinity there are `m, q, H, L` such that the graph is `δ`-dense, its
  restricted sumset is strictly smaller than `|A|`, every rectangle of relative sizes at least `c`
  has full sumset larger than `C|A|`, and `|A| ≤ ω(|B|) |B|`.  Since `|A|/|B| = q^N H/N` does not
  depend on `L` while `|B| = N L` grows, this is failure at an arbitrarily slowly unbounded aspect
  ratio.

## Replay

From `formalization/`, with its pinned Lean and Mathlib:

```sh
bash replays/check-s0369.sh
```

The theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
