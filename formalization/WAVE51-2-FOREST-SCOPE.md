# Wave 51.2: exact singleton law and zero-radius forests

Status: ✅ `KiwiLean.Wave51_2.wave51_2_ranked_closure` proves the complete ranked statement and passes the strict 16-module cold replay with 15 allowed-axiom reports.

Replay from `formalization/`: `./replays/check-wave51-2-cold.sh`.

The closure has two components. First, for every admissible histogram `h`, positive `m < h.length`, and `j < m`, `forestPmf h m j` equals `hypergeomPmf (h.length-1) (h.count (-1)) (m-1) j`. Second, for nonnegative degree weights with positive leaf weight and nonsummable weight series at every positive radius, every fixed positive `m`, every size sequence tending to infinity, and every size with positive partition function, the actual recursive plane-forest probability of exactly `m-1` singleton components and one remaining component of size `n-m+1` tends to one. The positive-partition-function premise is exactly the source's restriction to admissible sizes, including weight supports with gaps.

For a fixed histogram on `n > m > 0` vertices and ordered components,
the proportion of forests with exactly `j` singleton components equals
the hypergeometric probability for drawing `m-1` objects from `n-1`,
of which `L` are marked, where `L` is the histogram's number of leaves.
The formal model is an ordered list of valid preorder tree-degree
blocks, with outdegree minus one written at each position. The
partition of a valid forest word into these blocks is proved to exist
and be unique, and the encoding uses no supplementary computational
premise. The theorem is stated as a finite cardinality ratio:
on a fixed histogram all the simply generated weights coincide.

- A sliding minimum of the preceding full period drops by one exactly
  at good cyclic endpoints. Its net drop proves the classical cycle
  lemma with indexed rotations, even for periodic words.
- Deletion and insertion at prescribed singleton component positions
  give inverse operations. Marking and deleting a leaf in a general
  word counts the histogram ratios without invoking a multinomial
  formula.
- Binomial moments and Vandermonde's identity identify the point
  probabilities. In particular the conditional probability of exactly
  one nonsingleton is `choose L (m-1) / choose (n-1) (m-1)`; its
  length is necessarily `n-m+1`.

The conditional probability tends to one along every admissible family
of histograms with `n-1 → ∞` and `L/(n-1) → 1`. The proof checks the
binomial ratio limit for each fixed number of components. It also checks
the finite-mixture step: for any normalized distribution on admissible
histograms with leaf-fraction concentration in probability, the
mixture probability of exactly one nonsingleton tends to one. The
conditional failure probability is bounded by the conditional expected
number of nonsingletons minus one.

## Zero-radius theorem

The probabilistic input is now also proved in Lean. Nonsummability at
every positive argument forces arbitrarily large degree weights.
Batch replacement bounds positive-degree frequencies, the composition
count bounds the word space by `4^n`, and the degree tail estimate gives
leaf-fraction concentration. The finite histogram averaging identity
connects this with the actual weighted model. Positive leaf weight is
normalized by a proved probability-preserving scaling.

The final theorem `zeroRadius_plane_forest_vertices` is stated for
recursive ordered rooted trees and their vertex counts, with weight
equal to the product of the vertex outdegree weights. The preorder
bijection and weight preservation are checked. For any fixed positive
number of components, along every sequence of admissible sizes tending
to infinity, exactly one component is nonsingleton and its size is
`n-m+1` with probability tending to one. The premises are nonnegative
degree weights, positive leaf weight, zero radius (nonsummable weight
series at every positive argument), and positive partition functions.

The cycle lemma and zero-radius leaf concentration are not claimed
as new mathematical results. The exact conditional singleton law and
its stronger forest consequence are the contributions verified here.
## Strict verification

The cold replay checks all 16 source hashes and rebuilds every local module from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 15 reports use only `propext`, `Classical.choice`, and `Quot.sound`; the script rejects `sorry`, `admit`, `native_decide`, and custom axioms. No external theorem or computation is a premise. The older Python forest enumeration remains sanity-only.
