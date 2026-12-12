# Replay (verification campaign, 2026-12)

`count_theta2_fixed.cpp` counts the permutations fixed by θ² and lists the direct-sum
indecomposable ones, by exhaustive search (see the comment at the top of the file).
It was written in the review, independently of the Lean files.

```
g++ -O2 -o count_theta2_fixed checks/count_theta2_fixed.cpp
for n in 1 2 3 4 5 6 7 8 9 10 11 12; do ./count_theta2_fixed $n | tail -1; done
./count_theta2_fixed 13
```

Expected (one core; n = 12 about 15 s, n = 13 about 3 min):

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| f_n | 1 | 2 | 3 | 7 | 12 | 23 | 41 | 78 | 145 | 271 | 502 | 937 | 1747 |
| indecomposable | 1 | 1 | 0 | 2 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 2 | 2 |

with indecomposable solutions `3 6 11 9 7 10 4 12 8 5 2 1`, `12 1 3 11 2 6 10 5 7 4 9 8`
(n = 12) and `9 3 10 12 7 13 6 4 11 5 8 2 1`, `13 1 9 11 8 4 12 2 3 10 5 7 6` (n = 13).
The values for n ≤ 11 agree with the source's table. The n = 12 run was also repeated with
a plain enumeration of all 12! permutations (no pruning), with the same result (about 70 s).

Role: the headline (the recurrence of Proposition 6.2 is not sharp, strictly for every
n ≥ 12) needs only the two displayed atoms and is certified by hand and in Lean. The
exact values f₁₂ = 937, f₁₃ = 1747 and "exactly one pair of atoms at 12 and at 13" rest on
this computation.
