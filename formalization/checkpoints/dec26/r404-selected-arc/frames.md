# Selected boundary arcs: stable frames

Lean 4.35.0, exact sources at the parent snapshot 53bbc4553b900fb20db009d9fdcb1aa7691473f6. The final printed axioms for both files were `propext`, `Classical.choice`, and `Quot.sound`. Strict native replay used `-DwarningAsError=true --error=hasSorry`.

* `ArcRead.rotated_in` and `ArcRead.rotate_uniform` transport positive-aperture containment and uniform chart limits to a moving unit frame (2.82 s).
* `ArcRead.minor_from_unordered` reconstructs the oriented first mark and limiting width from unordered endpoint limits, on a uniformly short arc of width at most C < π (2.85 s). No lower bound on the width or on endpoint separation is needed, including a collapsing arc.

This is a piece of the original single-selected-wall problem, not the full rank-7 theorem, and not a standalone new percolation result.

Source and direct import receipts:
```json
{"imports": {"Mathlib.Analysis.Complex.Basic": "external", "Mathlib.Tactic.Linarith": "external", "Mathlib.Topology.MetricSpace.Thickening": "external"}, "source": "4f651977892b5aa076a3e07e952f13b16e6461bde966c85c0088af9414c79c90"}
{"imports": {"Mathlib.Analysis.SpecialFunctions.Complex.Circle": "external", "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse": "external", "Mathlib.Tactic.Linarith": "external"}, "source": "9a2840b6bcde1ba586b2ebb03d852ccae5a68049e69f1c8986241286c425a211"}
```
