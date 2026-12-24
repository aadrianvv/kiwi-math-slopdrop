# S0004: bounded strict replay plan (not a green-badge claim)

Target is `KiwiLean.S0004.Global.planar_ellipse_convex_position`. Read the [handoff](../../S0004-ELLIPSE-AF-BRIDGE-DRAFT.md). It is **unchecked** unless a fresh run verifies its full transitive dependency closure and `#print axioms`. This page is a reproducibility aid, not a proof status report. Record compiler version, Lean/mathlib revisions, the exact source SHA-256, command, exit code and axiom output. Do not equate an extant `.olean` or a no-placeholder scan with a strict proof.

## Inputs and four roots

Use the Kiwi `formalization/` project and pinned mathlib for **Lean 4.35.0**, with its prebuilt mathlib package cache. Do not run a bulk cold project build. Add the independently maintained [iid source/status archive](../s0004-ellipse-iid/S0004-IID-SOURCE-DRAFT.md) at `optional/s0004-ellipse-iid/`, and unpack these three Kiwi Markdown archives into a **clean staging copy** of `formalization/`, never an actively edited source tree: [finite/AF](SOURCE-DRAFT.md), [physical](PHYSICAL-SOURCE-DRAFT.md), [global](GLOBAL-SOURCE-DRAFT.md). Each fenced entry is headed by its relative path. The special root for `AFEquality.*` is a separate checkout of Julius Chandler (XTT), [exact revision and license](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5). Keep its Apache-2.0 LICENSE and copyright notices. No external AF source is contained in the Kiwi archives. Use the [isolated 4.35 port recipe and evidence table](XTT-4.35-PORT.md) to reconstruct the exact staged upstream files from that original pin. This table hashes the staged 4.35 versions, including the mechanical changes in the fully checked upstream dependency closure. The recipe checks original and adapted file hashes and never adds new mathematical assumptions. Never suppress errors, disable the strict flags, or add an assumption to get through the port.

To extract our code archives in a staged project, from its formalization root (Python 3):

```python
from pathlib import Path
import re
root = Path.cwd().resolve()
archives = [root/'optional/s0004-ellipse-bridge'/(n+'.md') for n in 
            ['SOURCE-DRAFT','PHYSICAL-SOURCE-DRAFT','GLOBAL-SOURCE-DRAFT']]
archives += [root/'optional/s0004-ellipse-iid/S0004-IID-SOURCE-DRAFT.md']
for arc in archives:
    pattern = r'^#{2,3} `([^`]+\.lean)`\n(?:\n`SHA-256 [0-9a-f]{64}`\n)?\n```lean\n(.*?)\n```$'
    files = re.findall(pattern, arc.read_text(), re.M|re.S)
    assert files, arc
    for rel,src in files:
        path = (root/rel).resolve()
        assert path.is_relative_to(root) and not Path(rel).is_absolute()
        path.parent.mkdir(parents=True,exist_ok=True)
        if path.exists() and path.read_text().rstrip()!=src.rstrip():
            raise RuntimeError(f'Staged source conflict at {rel}; compare before replacing')
        path.write_text(src+'\n')
```

## Offline staging shortcut

The optional [replay-s0004.py](replay-s0004.py) does **not** clone a repository, execute a Markdown snippet, overwrite checkout files, or bulk-build. Supply the original XTT Git pin, the Kiwi formalization directory, and a disjoint disposable staging directory. It reconstructs the mechanical port from literal tables, checks the relative paths and archived source hashes, and materializes all source inputs for the literal Cartesian leader. Staging by itself produces no strict receipts. Under the pinned Kiwi Lean environment:

```bash
python3 "$F/optional/s0004-ellipse-bridge/replay-s0004.py"   --formalization "$F" --xtt "$XTT" --stage "$STAGE" --status
# Add --check AFEquality.Support --lock "$SLOT_LOCK" to compile that one ready source.
# After every required source has its own receipt, --audit --lock "$SLOT_LOCK"
# imports the literal ellipse theorem and checks its printed axiom set.
```

At the 27/45 XTT snapshot, an independent empty staging run reconstructed all 99 distinct endpoint sources without executing Lean; asking to check the unready ordinary AF returned an explicit missing-dependency error. This is a reproducibility check only, not a bulk kernel replay.

## Replaying one module at a time

Choose `F` as the absolute staged formalization directory, `XTT` as the absolute pinned external source root, `OUT` as an absolute empty isolated object directory. Obtain the project environment matching the Lake manifest (or reuse the existing campaign environment). Put `OUT` before existing `LEAN_PATH`; do not put unverified older AF `.olean` trees ahead of it. If necessary include the built project and mathlib dependency roots: source directories alone are not importable Lean objects. Modules under `bridge` and `iid` are *unqualified local module names*; give the compiler the matching source root as working directory. `project` and `XTT` retain their namespaces.

For **one** ready module, with a reviewer-owned shared lock and a persistent log:

```bash
# Shell variables: ROOT=one of "$F", "$XTT", "$F/optional/s0004-ellipse-{bridge,iid}".
# MOD=one exact table row; dots in module names are the Lean object hierarchy.
rel=${MOD//./\/}; mkdir -p "$OUT/$(dirname "$rel")" "$OUT/log"
(cd "$ROOT" && LEAN_PATH="$OUT:$LEAN_PATH" flock "$SLOT_LOCK" \
  lean -j1 -DwarningAsError=true --error=hasSorry -o "$OUT/$rel.olean" "$rel.lean") \
  >"$OUT/log/$MOD.log" 2>&1
rc=$?; printf '%s\n' "$rc" >"$OUT/log/$MOD.exit"; test "$rc" = 0
```

An exit code alone is not an axiom audit. Once the final root is available, import `S0004ProbPlanarStatement` and run `#print axioms KiwiLean.S0004.Global.planar_ellipse_convex_position` under the same options. The acceptable project convention is the three standard axioms only. A changed input requires invalidation of all its dependents, even when they happen to have `.olean` files. Never launch parallel compilers on different locks without explicit allocation.

## Static transitive import order

The table is a dependency order for the actual `S0004ProbPlanarStatement` leader as extracted from the four portable source archives, not the directory listing or later unarchived edits. The short SHA is just for navigation; use the full SHA-256 in recorded checks. An imported module is not certified by appearing here. 

45 `XTT` modules; 26 `bridge` modules; 9 `iid` modules; 19 `project` modules (not counting Mathlib/Lean).

| # | Root | Module | Source SHA-256 prefix |
|---:|---|---|---|
| 1 | XTT | `AFEquality.Support` | `9eebc28e114a7eb9` |
| 2 | XTT | `AFEquality.Geometry` | `12f276d5f57c51d3` |
| 3 | XTT | `AFEquality.MixedVolume` | `3ce1e700e3e1c132` |
| 4 | XTT | `AFEquality.Continuity` | `92b48ccf69126521` |
| 5 | XTT | `AFEquality.BlaschkeSelection` | `44a0d3d40967655c` |
| 6 | bridge | `S0004ProbGlobalCompact` | `5898e24368e4c841` |
| 7 | bridge | `S0004ProbOrbit` | `fbb534a5526e3606` |
| 8 | bridge | `S0004ProbFrameRigidity` | `a3c825c9b01105fd` |
| 9 | iid | `IIDDisintegration` | `53d19f7c9c39430a` |
| 10 | iid | `OrientedHull` | `e6ddc74268aec5c8` |
| 11 | project | `KiwiLean.S0004.ClusterVolume` | `15dccb3b5d7c68f8` |
| 12 | project | `KiwiLean.S0004.GreenDeterminant` | `2284453cff01b697` |
| 13 | project | `KiwiLean.S0004.MinkowskiChains` | `5344d2ec03df910e` |
| 14 | project | `KiwiLean.S0004.ChainGeometry` | `91f8a20355b6d606` |
| 15 | project | `KiwiLean.S0004.GreenChains` | `ec8043bb548a8469` |
| 16 | project | `KiwiLean.S0004.Projection` | `6f2ba6f7ee27760e` |
| 17 | project | `KiwiLean.S0004.OrderedSubset` | `1b7b39595237c983` |
| 18 | project | `KiwiLean.S0004.PolygonalCluster` | `0e29bb7b98c92255` |
| 19 | project | `KiwiLean.S0004.ClusterAveraging` | `c44f4c26b0ff4647` |
| 20 | iid | `ConditionalChains` | `a5a6c075b0de3a89` |
| 21 | iid | `ConditionalMass` | `5e92799bd9bd220f` |
| 22 | iid | `MovingAxis` | `1f3cbdb132fedf82` |
| 23 | bridge | `S0004FibreData` | `9c77f4c32180dab5` |
| 24 | bridge | `S0004PhysicalCeilings` | `4f4dad7dfab894fd` |
| 25 | iid | `PhysicalIntegral` | `6de60e2653e4746b` |
| 26 | bridge | `S0004ProbChordProfiles` | `20f073c864147985` |
| 27 | project | `KiwiLean.S0004.SubsetVolume` | `1e2136514fab52ca` |
| 28 | XTT | `AFEquality.Extrusion` | `e5ededcf61514923` |
| 29 | bridge | `S0004BoxAxis` | `149a1c0c5361cd8e` |
| 30 | project | `KiwiLean.S0004.SquareCoefficient` | `8bbe013f6a6a057a` |
| 31 | bridge | `S0004BoxPolynomial` | `6d7a18eb1826a20a` |
| 32 | bridge | `S0004DoubleBody` | `dc6c3f0fa5b415bb` |
| 33 | bridge | `S0004SquarePolarization` | `a31f6b8f47c827a9` |
| 34 | project | `KiwiLean.S0004.ConvexChainBody` | `6843d5799f6d72bd` |
| 35 | bridge | `S0004PolarizedProduct` | `10ddb6650c954756` |
| 36 | XTT | `AFEquality.Statements` | `5ed7e090d6749332` |
| 37 | XTT | `AFEquality.MeasureUniqueness` | `3463cbdda97f852a` |
| 38 | XTT | `AFEquality.Approximation` | `e26dbeb906bab9a6` |
| 39 | XTT | `AFEquality.PolytopeFormula` | `86ad59904c1584e0` |
| 40 | XTT | `AFEquality.SimpleSupportFan` | `cb76efff61939939` |
| 41 | XTT | `AFEquality.Auxiliary` | `c42f6739f473fca5` |
| 42 | XTT | `AFEquality.SupportDetermination` | `15a51f51c2f8c5f5` |
| 43 | XTT | `AFEquality.SupportPerturbation` | `694db64f44093eb5` |
| 44 | XTT | `AFEquality.SupportLinear` | `500ea8f59f05647c` |
| 45 | XTT | `AFEquality.PolytopalDifferences` | `ab933cf73f84fed8` |
| 46 | XTT | `AFEquality.Translations` | `e950e962a6c5cd6a` |
| 47 | XTT | `AFEquality.CenteredTests` | `b855835354f0fe36` |
| 48 | XTT | `AFEquality.FixedPencil` | `e5560df271b9a68d` |
| 49 | XTT | `AFEquality.LineMeasure` | `c2d42a4973e45549` |
| 50 | XTT | `AFEquality.FacetInduction` | `50bb221eaa965452` |
| 51 | XTT | `AFEquality.FacetChart` | `5ff7e23b876feea6` |
| 52 | XTT | `AFEquality.FacetWeightsAll` | `1773e086da156a9c` |
| 53 | XTT | `AFEquality.FacetNormals` | `47e1f89dd6940cce` |
| 54 | XTT | `AFEquality.FacetReindexing` | `434da76450e354bd` |
| 55 | XTT | `AFEquality.EqualityCriterion` | `93188f3d04078676` |
| 56 | XTT | `AFEquality.Degenerate` | `83372684d6af3012` |
| 57 | XTT | `AFEquality.PolytopalInequality` | `18f3e886cc694ef9` |
| 58 | XTT | `AFEquality.SignedFacetMatrix` | `5dbc38653ab37e62` |
| 59 | XTT | `AFEquality.FacetMatrixRows` | `679f590e9792ffd3` |
| 60 | XTT | `AFEquality.FacetInterior` | `1fb6e699af46fb40` |
| 61 | XTT | `AFEquality.RadialApproximation` | `68cc834d81cd3de1` |
| 62 | XTT | `AFEquality.Sufficiency` | `a0109a694499cff8` |
| 63 | XTT | `AFEquality.PolytopeReduction` | `cdf7d330823d106e` |
| 64 | XTT | `AFEquality.PolytopalFacetChart` | `d0b152011c430859` |
| 65 | XTT | `AFEquality.FacetVariation` | `97a4de82988a5c3f` |
| 66 | XTT | `AFEquality.UpperAreaComparison` | `f642d52ce81ca3f1` |
| 67 | XTT | `AFEquality.StrictMixedMonotonicity` | `7044cead27f13b18` |
| 68 | XTT | `AFEquality.PositiveFacetMatrix` | `a4993d6c27bd2572` |
| 69 | XTT | `AFEquality.TightPresentation` | `b7d5ac01aa4502c9` |
| 70 | XTT | `AFEquality.SimpleFacetChart` | `875995a04eb11b19` |
| 71 | XTT | `AFEquality.FacetConnectivity` | `546114d915f8a0fe` |
| 72 | XTT | `AFEquality.SimpleChartInequality` | `34b42aaa777a9e6b` |
| 73 | XTT | `AFEquality.PlanarInequality` | `2785dec4b607be89` |
| 74 | XTT | `AFEquality.OrdinaryInequality` | `727f1cb2fc4c0586` |
| 75 | project | `KiwiLean.S0004.AFInterpolation` | `8ce68b51f4822d0c` |
| 76 | bridge | `S0004MixedBrunn` | `abb85e89dfc14695` |
| 77 | bridge | `S0004FibreComparison` | `7eedc2b90a0032f7` |
| 78 | project | `KiwiLean.ThirdParty.HoBrunnMinkowski.Basic` | `998c3ef5f416a5c0` |
| 79 | project | `KiwiLean.ThirdParty.HoBrunnMinkowski.PrekopaLeindler` | `f74af0bfb413d21c` |
| 80 | bridge | `S0004EndpointMarginal` | `01b1accb5228e4f8` |
| 81 | project | `KiwiLean.S0004.Strictness` | `1134d4f2615e70f5` |
| 82 | bridge | `S0004QuasiconcaveLimit` | `f2a8627574fdc286` |
| 83 | bridge | `S0004SteinerFibre` | `723aee6672c56762` |
| 84 | iid | `SteinerIID` | `8b7748b1be8b7d59` |
| 85 | bridge | `S0004ProbSymmetral` | `0e5d7c5a42c9d71b` |
| 86 | bridge | `S0004ProbChartAlgebra` | `5f8b86d8efbd4823` |
| 87 | bridge | `S0004ProbContinuity` | `55ab6b249e32506d` |
| 88 | iid | `OrderTypeLaw` | `bc1f4269024f26ed` |
| 89 | project | `KiwiLean.S0004.SelectedCluster` | `6caf6d57db46b4be` |
| 90 | project | `KiwiLean.S0004.ShiftedAverage` | `6c61230509a62aa7` |
| 91 | project | `KiwiLean.S0004.ClusterPolynomial` | `cbbaf544ca5eaa4b` |
| 92 | bridge | `S0004StrictAverage` | `08a55aeb50f808cb` |
| 93 | bridge | `S0004StrictPhysical` | `98a065aadd8e63d4` |
| 94 | iid | `StrictTransfer` | `db55177395583e14` |
| 95 | bridge | `S0004ProbNoGain` | `9919406de80626de` |
| 96 | bridge | `S0004ProbScore` | `e730faafd3df0b54` |
| 97 | bridge | `S0004ProbEndpoint` | `1c788954adf05590` |
| 98 | bridge | `S0004ProbUnitDisk` | `e22aa6f1abe68464` |
| 99 | bridge | `S0004ProbPlanarStatement` | `9119645e4465cd31` |
