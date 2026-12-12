# Replay: loopless quartic residual graphs (P3e)

Files: [`mixed-sign-quartic-loopless-88-and-eight-cycles.md`](../mixed-sign-quartic-loopless-88-and-eight-cycles.md),
[`quartic-loopless-structural-proof.md`](../quartic-loopless-structural-proof.md).
Environment used in the verification campaign: Linux x86-64, Python 3.13, standard library only.

The proofs are purely mathematical (computation role: SANITY-ONLY); the eight-cycle
classification is a hand enumeration. The root scripts `verify_125.py`, `verify_fillers.py`,
`verify_finite_quartics.py` do not concern these files.

| Command (from `projects/sarkozy-sos-problem-7-1/`) | Role | Runtime |
|---|---|---|
| `python3 checks/p3e_eight_cycle_check.py` | SANITY-ONLY | under 1 s |

Expected stdout (exit status 0, deterministic); sha256 of stdout
`85e38e1bdf404ccae155111cb765c172521658a8d47449b5c32f70930ee183a1`:

```
Part 1: words and Delta: {'01010212': [3, -1, -2], '01012012': [1, -1, 0], '01012102': [3, -3, 0], '01021012': [1, 1, -2]}
Part 2: eight-edge shapes up to scaling: [((0, 1, 2, 4), (0, 1, 2, 4), (2, 4, 5)), ((0, 2, 3, 4), (0, 2, 3, 4), (3, 4, 6))]
Part 3: walk rows: {'01010212': ([0, -2, -4, -3], [0, 2, 4, 1], 8), '01021012': ([0, -2, -3, -1], [0, 2, 1, -1], 10)}
ALL PASS
```

What is checked:

1. The proper cyclic words of length 8 with colour counts 3, 3, 2 (colour 2 twice), up to
   rotation, reversal and exchange of colours 0 and 1, are exactly the four listed in the note;
   their alternating counts $`\Delta_j`$ force $`L_0=L_1`$ for the middle two.
2. Brute force over two four-element sides with minimum 0 and entries at most 14, three allowed
   sums, and the graph of **all** cross pairs with an allowed sum: the only single eight-cycles
   with sum multiplicities 3, 3, 2 are $`\{0,1,2,4\}`$ with sums $`\{2,4,5\}`$ and the reflection
   $`\{0,2,3,4\}`$ with sums $`\{3,4,6\}`$, up to scaling. (Finite range only; the note's argument
   is general.)
3. The two rows of the walk table (first-side and second-side vertices, and the number of cross
   pairs with an allowed sum: 8 and 10).
