# S0004: ellipses maximize planar convex-position probability

**Full ranked result verified in Lean 4.35.0**, including the directional inequality and its equality cases. This is the upper extremum in the [manuscript](../results/discrete-geometry-and-tilings/s0004-ellipse-convex-position/PROOF.md). It makes no claim about the triangle conjecture for the lower extremum.

## Exact public statements

* [`KiwiLean.S0004.Global.planar_ellipse_convex_position`](optional/s0004-ellipse-bridge/S0004ProbPlanarStatement.lean): for every integer `n ≥ 4` and positive-area compact convex `K ⊂ ℝ²`, the probability that `n` independent uniform samples from `K` are in convex position is at most that of the **unit disk**. Equality holds if and only if an invertible affine equivalence of `ℝ × ℝ` carries `K` onto the unit disk. The affine map includes translations and is not constrained to preserve the original area. Blaschke's `n = 4` and Marckert–Rahmani's `n = 5` cases are prior; this verifies them together with the new upper-side comparison for `n ≥ 6`.
* [`KiwiLean.S0004.Chords.every_direction_steiner`](optional/s0004-ellipse-bridge/S0004ProbDirectional.lean): for every such body, sample size and orthonormal chart, Steiner centering cannot lower the same probability. Equality occurs if and only if the section midpoints are affine on the **whole** projection, including the end faces. Equivalently, if those midpoints do not lie on one line, the improvement is strict. The fixed-chart `directional_equality_iff` and `directional_full_projection_iff` distinguish the interior and whole-projection formulations.

Here [`polygonProb`](optional/s0004-ellipse-iid/IIDDisintegration.lean) is the `Measure.pi` law of draws from normalized planar Lebesgue measure, tested on Mathlib's `ConvexIndependent ℝ` predicate. It is not a formal symbol for a model score. Positive area is required; the assertion does not apply to a uniform area law on a segment.

## Checked proof and attribution

The formal proof identifies the complementary upper/lower chain-mass sum with a polarized mixed volume, applies repeated-slot Alexandrov–Fenchel, and marginalizes the *same* two endpoint heights for both chains. A limiting sampled cluster gives strict gain when a genuine chord midpoint bends. For global equality it chooses a maximizing body in a compact window and minimizes the second moment in an affine frame; the resulting reflection symmetries force a disk. These are proved steps, not assumptions of the endpoint.

* Julius Chandler (XTT), [Alexandrov–Fenchel equality, pinned source](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5). The ordinary inequality and Blaschke-selection dependencies are ported to the project toolchain, not claimed as new here. See [exact deterministic port recipe](optional/s0004-ellipse-bridge/XTT-4.35-PORT.md), [45 external receipts](optional/s0004-ellipse-bridge/XTT-STRICT-RECEIPTS.md), and [Apache-2.0 license](optional/s0004-ellipse-bridge/XTT-LICENSE.md).
* Jonathan Ho, [pinned isoperimetric project](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f). This proof uses the existing Kiwi port of his [Prékopa–Leindler theorem](KiwiLean/ThirdParty/HoBrunnMinkowski/PrekopaLeindler.lean); [NOTICE](KiwiLean/ThirdParty/HoBrunnMinkowski/NOTICE) and [LICENSE](KiwiLean/ThirdParty/HoBrunnMinkowski/LICENSE).

[The exact dependency manifest](optional/s0004-ellipse-bridge/S0004-FULL-CLOSURE.json) covers all **105** sources: 45 XTT, 19 project, 31 optional bridge, and 10 optional iid modules. For `project`, a row's `source` is relative to `formalization/`; for `bridge`, to `formalization/optional/s0004-ellipse-bridge/`; for `iid`, to `formalization/optional/s0004-ellipse-iid/`. The `xtt` rows refer to files reconstructed from the pinned upstream revision. The 60 Kiwi-side inputs are literal `.lean` sources; no Markdown proof extraction is needed.

All 105 have source-matched strict receipts, with no missing artifacts or mismatched recorded dependencies. The [scope query](optional/s0004-ellipse-bridge/S0004ProbScopeAudit.lean) and [its eight actual axiom traces](optional/s0004-ellipse-bridge/S0004-FULL-STRICT.log) cover both global and directional conclusions. A [separate ten-theorem import query](optional/s0004-ellipse-bridge/S0004KernelEndpointAudit.lean) also checks the geometric and probabilistic bridge, with [unfiltered output and fingerprints](optional/s0004-ellipse-bridge/S0004-VERIFIED-RECEIPTS.md). Each printed theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce the exact release offline

Use Lean **4.35.0** (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), the project-pinned Mathlib **`56a005855ea17e0b0958f73ec801ae140b0a1679`** with its built package cache, Python 3 on a POSIX host, and a local checkout containing the pinned XTT revision above. The [release verifier](optional/s0004-ellipse-bridge/verify-s0004.py) reads the manifest and original XTT Git objects. It never uses older project `.olean`s or treats a stored publication receipt as a fresh local check.

```bash
# Run from the repository root, with the pinned `lean` on PATH.
F="$PWD/formalization"; XTT=/path/to/alexandrov-fenchel-equality
STAGE=/path/to/empty-s0004-stage; LOCK=/path/to/available-compiler.lock
python3 "$F/optional/s0004-ellipse-bridge/verify-s0004.py" \
  --formalization "$F" --xtt "$XTT" --stage "$STAGE" --status
# Reconstruct and strict-check all missing files sequentially, then run the independent audit:
python3 "$F/optional/s0004-ellipse-bridge/verify-s0004.py" \
  --formalization "$F" --xtt "$XTT" --stage "$STAGE" --lock "$LOCK" --all
```

For bounded runs use `--check MODULE` in place of `--all`, then `--audit` once the closure is complete. A failed stage, a missing prerequisite, or a stale receipt is not a successful check. Historical source archives on research branches are not release inputs.
