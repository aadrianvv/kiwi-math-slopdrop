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
embeddings. The recurrence permits linear-time prefix summation per
tabulated row; a runtime model or benchmark is not formalized.

Replay from any working directory:
`bash formalization/replays/check-wave45-3-unique-positions.sh`.
These proofs use no external certificate and rely only on Lean's standard axioms.
