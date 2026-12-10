# Wave 51.2: exact finite singleton law

Replay: `bash formalization/replays/check-wave51-2-forest.sh`.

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

The remaining external probabilistic input is leaf-fraction concentration
for the zero-radius weighted forest model. The prose proof of that input
in the wave or Janson's published allocation theorem can supply it;
neither is formalized here.
It does not change ranks, badges, or existing proof text.
