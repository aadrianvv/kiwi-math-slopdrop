# Paving deletion and structured short circuits

Throughout, a **short circuit** is a circuit of size less than the matroid's rank. The attached proofs establish the following results at their precise stated scopes.

| Result | Full proof |
|---|---|
| If both marked minors are connected and nontrivial and the deletion is paving, $`g_M\ge_{\mathrm{coeff}}g_{M\setminus e}+g_{M/e}`$ | [Paving-deletion inequality](paving-deletion.md) |
| The full polynomial is nonnegative when the short-circuit intersection graph is a forest, including at most two short circuits and any number of pairwise disjoint short circuits | [Forest](forest.md) |
| The full polynomial is nonnegative when its short-circuit union induces a uniform matroid, with no bound on its nullity | [Uniform core](uniform-core.md) |
| The full polynomial is nonnegative when the short-circuit union has nullity at most two, whether or not its restriction is uniform | [Nullity-two core](nullity-two-core.md) |
| The full polynomial is nonnegative when the short-circuit closures form a laminar family, or with the stated broader disjoint laminar blocks containing every short circuit | [Laminar closures](laminar-closures.md) |

As a consequence of the laminar-block statement, the positivity conclusion also holds for disjoint uniform or nested blocks of rank at most $`r-2`$ containing every short circuit, with no bound on their rank sum: each uniform block has just one short-circuit closure, and circuit closures in a nested restriction are cyclic flats in a chain.

## What the proof audit checked

* **Paving deletion.** The signed terminal formula leaves a rank-two, defect-one exception only in the cubic; the lower intervals of a paving deletion are then free. The explicit two-shore set choice produces a spanning circuit or circuit-hyperplane. In the latter case the old quotient on the hyperplane has one root $`\alpha`$, giving the mixed ray's lower degree one even when the contraction on that hyperplane disconnects. The positive exterior ray follows from connectivity, via two parallelism relations, and the strict spanning-circuit certificate for the mixed beta degree. The top-monotonicity and mixed-flag inputs are given separately in [the signed terminal proof](mixed-terminals.md).
* **Forest, uniform and laminar.** The reductions preserve the hypotheses; a chosen mark makes every defect-zero risk impossible. The common partition of the lower intervals then gives vanishing of every mixed-part step [by the quotient-Chern and relative-lineality argument](aligned-intervals.md). One displacement per mark simultaneously suppresses the negative cones in every coefficient degree, including a single nested displacement in the laminar case. The forest proof uses a leaf; it does not extend to an arbitrary triangle-free intersection graph. The laminar proof here assumes every short circuit lies in the prescribed blocks; it does not claim the additional exterior-peeling variant.
* **Nullity two.** For a connected core, the dual rank-two parallel classes ensure the deletion has a unique short circuit and that any negative quartic terminal contains the fixed old core. The cubic proof explicitly covers the exceptional three-point shore by a fractional flat bound, rather than assuming every one-short deletion admits an integral certificate. Rank at most four uses the already proved low-rank result, so the fractional estimate is used only at $`r\ge5`$.

Fresh exact replays passed the 12 paving-deletion cubic examples in ranks four through six, the 56 live circuit-hyperplane fixtures (24 with disconnected restriction after contraction), and the structural rank-table checks of the uniform-core, nullity-two and laminar examples. The latter runs verify their example hypotheses and are not proofs that the infinite classes are exhaustive. The ordinary positivity of a matroid with a paving deletion also follows from the corrected known criterion on its dual. The first result is the **stronger deletion–contraction inequality**, not a claim of new coverage of paving-deletion positivity. None of the audit claims determines publication priority.

[At most three short circuits](three-short-circuits.md) · [Spanning-overlap peeling](spanning-overlap-peeling.md) · [Uniform block plus peelable overlaps](uniform-peeling-hybrid.md)
