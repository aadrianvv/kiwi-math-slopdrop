# Replay: tree diameter with distance queries

Run from the entry directory. Python checks use only the standard library; the independent seven-vertex check uses a C++17 compiler.

```bash
python3 checks/tree-diameter-prufer.py 6
python3 checks/tree-diameter-edge-replay.py
g++ -std=c++17 -O3 checks/tree-diameter-n7-without-symmetry.cpp -o /tmp/tree-diameter-n7-replay
/tmp/tree-diameter-n7-replay
```

The Prüfer checker requires the vertex count as an argument. For six vertices, budgets 5 and 6 are false and budget 7 is true. The strategy replay checks the bundled JSON directly. In the independent seven-vertex run, first-distance classes 1 and 2 fail at budget 8, and all six classes pass at budget 9. The seven-vertex run was the slowest of these checks (seconds to a minute depending on CPU). These finite checks support the stated six- and seven-vertex thresholds, not a general formula.

This command uses the implementation without symmetry pruning after the first query. The original implementation, `checks/tree-diameter-n7.cpp`, is also bundled.

## Expected output (verification campaign, 2026-12)

Replayed from a clean checkout (Python 3.13, g++ C++17, one core):

| Command | Runtime | Key output |
|---|---|---|
| `python3 checks/tree-diameter-prufer.py 6` | 1.6 s | `6 5 False`, `6 6 False`, `6 7 True`; rewrites `tree-diameter-n6-strategy.json` byte-identically |
| `python3 checks/tree-diameter-edge-replay.py` | 0.4 s | first-distance classes `1 432 False True` … `5 24 True True`; `independently replayed upper strategy, worst case 7` |
| `/tmp/tree-diameter-n7-replay` (without symmetry) | 61 s | budget 8: classes 1, 2 → `0`, classes 3–6 → `1`; budget 9: all six classes → `1` |

Running `tree-diameter-prufer.py` with no argument raises `IndexError` (the vertex count is required). `python3 checks/tree-diameter-prufer.py 4` and `… 5` give exact costs 4 and 6 (= 2n−4) in under a second.

Role: theorem-critical. The six-vertex Prüfer run decides the full game without any symmetry reduction; the edge replay and the seven-vertex programs fix the first query to {0,1} (justified by relabelling symmetry). Lean (`KiwiLean/Wave59_7.lean`) proves that the recurrence is equivalent to the existence of a deterministic adaptive strategy and takes the two finite evaluations as premises.
