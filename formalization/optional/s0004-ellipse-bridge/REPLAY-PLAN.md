# S0004: bounded strict replay plan (not a green-badge claim)

Target is `KiwiLean.S0004.Global.planar_ellipse_convex_position`. Read the [handoff](../../S0004-ELLIPSE-AF-BRIDGE-DRAFT.md). It is **unchecked** unless a fresh run verifies its full transitive dependency closure and `#print axioms`. This page is a reproducibility aid, not a proof status report. Record compiler version, Lean/mathlib revisions, the exact source SHA-256, command, exit code and axiom output. Do not equate an extant `.olean` or a no-placeholder scan with a strict proof.

## Inputs and four roots

Use the Kiwi `formalization/` project and pinned mathlib for **Lean 4.35.0**, with its prebuilt mathlib package cache. Do not run a bulk cold project build. Add the independently maintained [iid continuation](../s0004-ellipse-iid/README.md) at `optional/s0004-ellipse-iid/`, and unpack these three Kiwi Markdown archives into a **clean staging copy** of `formalization/`, never an actively edited source tree: [finite/AF](SOURCE-DRAFT.md), [physical](PHYSICAL-SOURCE-DRAFT.md), [global](GLOBAL-SOURCE-DRAFT.md). Each fenced entry is headed by its relative path. The special root for `AFEquality.*` is a separate checkout of Julius Chandler (XTT), [exact revision and license](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5). Keep its Apache-2.0 LICENSE and copyright notices. No external AF source is contained in the Kiwi archives. The following three source-only portability changes describe the current working tree relative to the pin: at the `hullPair` proof in `AFEquality/MeasureUniqueness.lean`, apply `totallyBounded_convexHull.mpr` to the boundedness proof instead of passing the set to the older lemma; in `IsMixedAreaMeasure.unique`, replace the two local `letI :=` (the finiteness fields of the two measures) with `let :=`. No other tracked upstream source had been changed at this snapshot; additional port work may be necessary. Never suppress errors, disable the strict flags, or add an assumption to get through the port.

To extract our code archives in a staged project, from its formalization root (Python 3):

```python
from pathlib import Path
import re
root = Path.cwd().resolve()
for name in ['SOURCE-DRAFT','PHYSICAL-SOURCE-DRAFT','GLOBAL-SOURCE-DRAFT']:
    arc = root/'optional/s0004-ellipse-bridge'/(name+'.md')
    for rel,src in re.findall(r'^## `([^`]+\.lean)`\n\n```lean\n(.*?)\n```$', arc.read_text(), re.M|re.S):
        path = (root/rel).resolve()
        assert path.is_relative_to(root) and not Path(rel).is_absolute()
        path.parent.mkdir(parents=True,exist_ok=True)
        if path.exists() and path.read_text().rstrip()!=src.rstrip():
            raise RuntimeError(f'Staged source conflict at {rel}; compare before replacing')
        path.write_text(src+'\n')
```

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

The table is a dependency order for the actual `S0004ProbPlanarStatement` leader, not the directory listing. The short SHA is just for navigation; use the full SHA-256 in recorded checks. An imported module is not certified by appearing here. 

45 `XTT` modules; 26 `bridge` modules; 8 `iid` modules; 19 `project` modules (not counting Mathlib/Lean).

| # | Root | Module | Source SHA-256 prefix |
|---:|---|---|---|
| 1 | XTT | `AFEquality.Support` | `9eebc28e114a7eb9` |
| 2 | XTT | `AFEquality.Geometry` | `12f276d5f57c51d3` |
| 3 | XTT | `AFEquality.MixedVolume` | `3ce1e700e3e1c132` |
| 4 | XTT | `AFEquality.Continuity` | `92b48ccf69126521` |
| 5 | XTT | `AFEquality.BlaschkeSelection` | `4eeff62a51b93052` |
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
| 22 | project | `KiwiLean.S0004.SubsetVolume` | `c3a8adeda0421e13` |
| 23 | XTT | `AFEquality.Extrusion` | `aa8b77af1da4aaa5` |
| 24 | bridge | `S0004BoxAxis` | `511ff5e199d90110` |
| 25 | project | `KiwiLean.S0004.SquareCoefficient` | `8bbe013f6a6a057a` |
| 26 | bridge | `S0004BoxPolynomial` | `133618bab984c69a` |
| 27 | bridge | `S0004DoubleBody` | `704d12731894f8ad` |
| 28 | bridge | `S0004SquarePolarization` | `7d8bc8799666f989` |
| 29 | project | `KiwiLean.S0004.ConvexChainBody` | `c6cfda2dc26e80d1` |
| 30 | bridge | `S0004PolarizedProduct` | `72716e33f72847d4` |
| 31 | XTT | `AFEquality.Statements` | `5ed7e090d6749332` |
| 32 | XTT | `AFEquality.MeasureUniqueness` | `3463cbdda97f852a` |
| 33 | XTT | `AFEquality.Approximation` | `21ae11ae98c26ee5` |
| 34 | XTT | `AFEquality.PolytopeFormula` | `40668d7b6cb280bc` |
| 35 | XTT | `AFEquality.SimpleSupportFan` | `1ffa1f51498515f9` |
| 36 | XTT | `AFEquality.Auxiliary` | `c42f6739f473fca5` |
| 37 | XTT | `AFEquality.SupportDetermination` | `a8893e849024c453` |
| 38 | XTT | `AFEquality.SupportPerturbation` | `34a2d6c64e1419d1` |
| 39 | XTT | `AFEquality.SupportLinear` | `bec21608febd3c19` |
| 40 | XTT | `AFEquality.PolytopalDifferences` | `526daf5f66f6a316` |
| 41 | XTT | `AFEquality.Translations` | `e950e962a6c5cd6a` |
| 42 | XTT | `AFEquality.CenteredTests` | `b855835354f0fe36` |
| 43 | XTT | `AFEquality.FixedPencil` | `e5560df271b9a68d` |
| 44 | XTT | `AFEquality.LineMeasure` | `c2d42a4973e45549` |
| 45 | XTT | `AFEquality.FacetInduction` | `50bb221eaa965452` |
| 46 | XTT | `AFEquality.FacetChart` | `5ff7e23b876feea6` |
| 47 | XTT | `AFEquality.FacetWeightsAll` | `1773e086da156a9c` |
| 48 | XTT | `AFEquality.FacetNormals` | `47e1f89dd6940cce` |
| 49 | XTT | `AFEquality.FacetReindexing` | `82b6a7e17b62bdf5` |
| 50 | XTT | `AFEquality.EqualityCriterion` | `51be859a27858aca` |
| 51 | XTT | `AFEquality.Degenerate` | `7481f66f9e29c63f` |
| 52 | XTT | `AFEquality.PolytopalInequality` | `6e9a0c133786bcfd` |
| 53 | XTT | `AFEquality.SignedFacetMatrix` | `e4590b6f8d7c63c5` |
| 54 | XTT | `AFEquality.FacetMatrixRows` | `b2c1bb54c09f5c71` |
| 55 | XTT | `AFEquality.FacetInterior` | `c23d78ac7e9bbfc4` |
| 56 | XTT | `AFEquality.RadialApproximation` | `77d7d14f0d75a16c` |
| 57 | XTT | `AFEquality.Sufficiency` | `c5a093c48122334e` |
| 58 | XTT | `AFEquality.PolytopeReduction` | `cdf7d330823d106e` |
| 59 | XTT | `AFEquality.PolytopalFacetChart` | `5dd604ae1328d63f` |
| 60 | XTT | `AFEquality.FacetVariation` | `bc20f7215d3e4684` |
| 61 | XTT | `AFEquality.UpperAreaComparison` | `339352611089da3d` |
| 62 | XTT | `AFEquality.StrictMixedMonotonicity` | `3ad77da0b7093028` |
| 63 | XTT | `AFEquality.PositiveFacetMatrix` | `b97f50bd18b6603f` |
| 64 | XTT | `AFEquality.TightPresentation` | `0f6347449777275b` |
| 65 | XTT | `AFEquality.SimpleFacetChart` | `6506f3ab67e20600` |
| 66 | XTT | `AFEquality.FacetConnectivity` | `546114d915f8a0fe` |
| 67 | XTT | `AFEquality.SimpleChartInequality` | `34b42aaa777a9e6b` |
| 68 | XTT | `AFEquality.PlanarInequality` | `2785dec4b607be89` |
| 69 | XTT | `AFEquality.OrdinaryInequality` | `470418df7af82c79` |
| 70 | project | `KiwiLean.S0004.AFInterpolation` | `e2a2b29a63b55859` |
| 71 | bridge | `S0004MixedBrunn` | `abb85e89dfc14695` |
| 72 | bridge | `S0004PositiveChains` | `7ba74cb247ab4a44` |
| 73 | bridge | `S0004FibreComparison` | `a6ab800c00cafae1` |
| 74 | project | `KiwiLean.ThirdParty.HoBrunnMinkowski.Basic` | `998c3ef5f416a5c0` |
| 75 | project | `KiwiLean.ThirdParty.HoBrunnMinkowski.PrekopaLeindler` | `f74af0bfb413d21c` |
| 76 | bridge | `S0004EndpointMarginal` | `66d235a71e3892d4` |
| 77 | bridge | `S0004PhysicalCeilings` | `29b6ff579a4c7fbd` |
| 78 | project | `KiwiLean.S0004.Strictness` | `1134d4f2615e70f5` |
| 79 | bridge | `S0004QuasiconcaveLimit` | `f2a8627574fdc286` |
| 80 | bridge | `S0004SteinerFibre` | `fad2c0808642bc95` |
| 81 | bridge | `S0004ProbContinuity` | `c7f540038b0228ae` |
| 82 | iid | `PhysicalIntegral` | `94e77363d8767ac7` |
| 83 | bridge | `S0004ProbChordProfiles` | `20f073c864147985` |
| 84 | iid | `SteinerIID` | `8b0949e1e987e94a` |
| 85 | bridge | `S0004ProbSymmetral` | `0e5d7c5a42c9d71b` |
| 86 | bridge | `S0004ProbChartAlgebra` | `5f8b86d8efbd4823` |
| 87 | iid | `OrderTypeLaw` | `5d3dafa50b09ca13` |
| 88 | project | `KiwiLean.S0004.SelectedCluster` | `b47ce548037325f4` |
| 89 | project | `KiwiLean.S0004.ShiftedAverage` | `6c61230509a62aa7` |
| 90 | project | `KiwiLean.S0004.ClusterPolynomial` | `cbbaf544ca5eaa4b` |
| 91 | bridge | `S0004StrictAverage` | `08a55aeb50f808cb` |
| 92 | bridge | `S0004StrictPhysical` | `98a065aadd8e63d4` |
| 93 | iid | `StrictTransfer` | `f69f96213c44e543` |
| 94 | bridge | `S0004ProbNoGain` | `9919406de80626de` |
| 95 | bridge | `S0004ProbScore` | `e730faafd3df0b54` |
| 96 | bridge | `S0004ProbEndpoint` | `1c788954adf05590` |
| 97 | bridge | `S0004ProbUnitDisk` | `e22aa6f1abe68464` |
| 98 | bridge | `S0004ProbPlanarStatement` | `9119645e4465cd31` |
