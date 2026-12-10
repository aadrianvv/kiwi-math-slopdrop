# Wave 45.3: positions of the unique Erdős–Szekeres subsequence

[WangYao, MathOverflow 91959 (2012)](https://mathoverflow.net/q/91959) asks
how many position sets can form the unique monotone subsequence of length
n+1 in a permutation of length n²+1. The checked theorem
`monotone_position_characterization` gives the exact criterion, with indices
starting at zero, for every positive n. It includes both the necessity proof
via increasing/decreasing ending ranks and the explicit realizing permutations.
Complementing the values handles either monotone orientation.

The checked theorem `count_unique_positions` proves the exact count of
position sets (not realizing permutations). It uses the interval of feasible
columns to subtract only consecutive overlaps. `dp_correct` proves the
prefix recurrence actually counts weakly increasing gap sequences, and
`fset_eq_dp` proves that those sequences enumerate the required position
embeddings. The executable `countRolling`
builds each row with a single prefix scan and an interval mask. It counts
diagonal bands and adjacent overlaps only. `countRolling_correct` proves that
this executable returns the exact cardinality for every positive n.

`countArithmetic_quartic` bounds its scalar-arithmetic cost model by 47 n⁴:
each noninitial prefix scan adds once per previous-row entry, the final row
is summed once, and the budget covers evaluating the row bounds and the
outer loop’s count arithmetic. The model counts unit-cost arithmetic on the
bounds and counts, not bit operations, comparisons, control, or allocation.
No machine time or peak-space bound is claimed. The rectangular extension
and the asymptotic density are separate companions outside this Lean proof.

Replay from any working directory:
`bash formalization/replays/check-wave45-3-unique-positions.sh`.
These proofs use no external certificate and rely only on Lean's standard axioms.
