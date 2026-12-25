# Split squares: all large-sum nonhooks at indices 11 and 14

For every degree $n\ge65$ with the specified parity-compatible index $m=11$ or $14$, and every complex Specht target with at least three rows, second row at least two, and first-four-row sum at least $2m+4$, **both** eigenspaces of the square of the prescribed self-conjugate source contain the target. There are no additional radius, capacity, seed, or character hypotheses. These are parts of S0047, not a verification of the full entry.

* [Index 11 theorem](../KiwiLean/S0047/EnlargedAdaptiveElevenActual.lean): two independent row-sum crossings, followed in the sole remaining degree-76 corner by either a marked band using a fourth tall column or the five-cell short allocation.
* [Index 14 theorem](../KiwiLean/S0047/EnlargedAdaptiveFourteenActual.lean): two row-sum crossings followed by six disjoint active columns and an explicitly placed seventh/eighth-column nonhook reserve.

The [native manifest](S0047-EnlargedAdaptiveElevenActual-EnlargedAdaptiveFourteenActual-native.tsv) covers all 1,046 project and donor modules in the union of the two theorem dependency graphs, with source, object, and direct-dependency hashes. Both endpoints passed Lean's standard three axioms audit (propext, Classical.choice, Quot.sound), with no placeholders or native-decision axioms. The fixed external donor manifest and 4.35 transport were already recorded in the preceding checkpoint. No ranked badge is changed here.
