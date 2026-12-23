# R229: type-two pure `O`-sequences — partial scope

The ranked statement (Theorem 1 of the [manuscript](../results/enumerative-combinatorics/r229-pure-o-type-two/PROOF.md))
is that **every pure `O`-sequence of type two is unimodal**, in arbitrary codimension and socle degree.
Two maximal monomials of common degree `e` give the rank numbers

    h k = # { v : v ≤ A or v ≤ B,  |v| = k } = rank A k + rank B k - rank (A ⊓ B) k,

where `rank V k` counts the exponent vectors below `V` of total degree `k`.

## What is checked (`KiwiLean/R229/Basic.lean`)

- `box V` is the exponent box `{v : ∀ i, v i ≤ V i}` of an exponent vector `V`, with membership
  `mem_box` and cardinality `card_box : |box V| = ∏ i, (V i + 1)`.
- `deg V` is the total degree and `rank V k` the number of box points of total degree `k`.
- `rank_eq_zero_of_lt`: `rank V k = 0` above the total degree.
- `compl`, `compl_mem`, `sum_compl`, `compl_involutive` and `rank_compl`: the complement
  `v ↦ V - v` is an involution of the box sending degree `k` to degree `deg V - k`, so
  `rank V k = rank V (deg V - k)` for every `k ≤ deg V`.

Replay: `bash replays/check-r229.sh`.

## Not claimed

The ranked unimodality theorem itself. The remaining obligations are exactly the manuscript's:

1. The truncated drops `D_V k = rank V k - rank V (k+1)` for `2k ≥ deg V`, the recursion
   `D_(R,a) k = F(max{k-a, n+a-k}, k)` of §2 equation (1), and Lemma 3: `D_V` is nonnegative,
   log-concave, and positive exactly on `[B_V, deg V]` with `B_V = max{⌈deg V/2⌉, max_i V_i}`.
2. Lemma 4: for `C ≤ A` coordinatewise with `d = deg A - deg C`, `D_A (k+d) ≥ D_C k` and the
   ratio `D_C k / D_A k` is nonincreasing.
3. The assembly of §4: with `S = p_A + p_B`, `h = S - p_C` is strictly increasing, then flat, then
   strictly decreasing, including the odd middle-degree case analysis.

These are not formalized. Steps 1 and 2 are the technically delicate part: both rest on the
log-concavity of the truncated drops, which the manuscript proves by induction on the number of
coordinates using a two-case interval-sum comparison. No `sorry`, `admit` or added axiom appears in
the checked file; the four reported theorems use only `propext`, `Classical.choice` and `Quot.sound`.
