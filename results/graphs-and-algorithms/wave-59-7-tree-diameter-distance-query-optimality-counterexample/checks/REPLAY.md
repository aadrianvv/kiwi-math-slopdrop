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
