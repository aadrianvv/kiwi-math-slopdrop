# R200 formalization scope

Status: ✅ full ranked closure for every `n ≥ 1`, with absolute constant `C = 272`.

## Final ranked statement

`KiwiLean/R200/Minimum.lean` proves:

```lean
theorem minimumExpectedLCS_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ minimumExpectedLCS n ∧
      minimumExpectedLCS n ≤ 272 * (n : ℝ) ^ (1 / 3 : ℝ)
```

The definitions are the literal finite-probability formulation of the ranked row:

- `Order n` is `Equiv.Perm (Fin n)`.
- `wordLCS σ τ` is `commonOrderLength σ.symm τ.symm`. The inverse permutation assigns each letter its position in the word `σ`, so this is the usual LCS of the two permutation words, using the repository’s verified `commonOrderLength` semantics for injective order keys.
- `FinLaw (Order n)` consists of all nonnegative real weights on permutations summing to one, hence all probability laws on the finite symmetric group.
- `pairExpectation μ f` is `∑ σ, ∑ τ, μ.weight σ * μ.weight τ * f σ τ`, exactly expectation for two independent draws from the same law.
- `minimumExpectedLCS n` is the real `sInf` of the range of these pair expectations over **all** `FinLaw (Order n)`, exactly the ranked infimum `F(n)`.

The upper constant is explicit but not claimed optimal, as permitted by the ranked statement. The `n = 1` case is included.

## Proof architecture

`OrderMean.lean` proves a uniform-order mean bound `≤ 8√p` for every `p` using the exact forbidden-permutation count, a layer-cake sum, and a geometric tail. `Draw.lean` reuses R209’s exact same-index product and distinct-index `<4p` formulas to bound independent field draws by `68p`.

`Ending.lean` and `LowerBound.lean` prove the exact three-permutation inequality `p ≤ L₁₂L₁₃L₂₃` using ending-LCS subsets and orientation pigeonhole. `Probability.lean` defines arbitrary finite laws and proves the `p^(1/3)` lower bound for every law using weighted AM–GM and all three IID marginal identities.

`Rank.lean` constructs order-preserving permutation ranks with `Finset.orderIsoOfFin`. `Pushforward.lean` defines map and product laws and proves expectation preservation. `PermutationLaw.lean` obtains the two-sided bound for an actual law when `n = p³`.

`Restricted.lean` constructs an actual law on `S_n` for every embedding `Fin n ↪ Letter (ZMod p)`, with lower bound `n^(1/3)` and upper bound `68p`. `Prime.lean` uses Bertrand’s postulate with `m = max 2 ⌈n^(1/3)⌉` to obtain `n ≤ p³` and `p ≤ 4n^(1/3)`, giving the absolute constant `272`; it also handles `n = 1` separately.

Finally, `Minimum.lean` transfers between rank keys and literal words by inversion and proves the two `sInf` bounds for every `n ≥ 1`.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-r200.sh
```

The script builds the pinned Bertrand dependency, checks all source hashes, recompiles all 20 local R209/R200 modules from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and prints the main axiom reports. Every report, including `minimumExpectedLCS_bounds`, contains only `propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry`, `admit`, custom axioms, or `native_decide` proofs in the development.

## Outstanding ranked scope

None. The complete ranked order statement and its claimed `n ≥ 1` scope are proved. No optimal constant or stronger support-maximum assertion is claimed.
