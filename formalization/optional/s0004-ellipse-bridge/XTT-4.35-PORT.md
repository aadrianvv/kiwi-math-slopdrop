# Pinned XTT Alexandrov–Fenchel: Lean 4.35 port and strict evidence

This is a minimal, isolated dependency port, **not** a claim that the ellipse theorem has passed. Julius Chandler (XTT) owns the [original Apache-2.0 geometry formalization](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5). Retain [the LICENSE](https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/LICENSE), copyright headers and attribution when materializing the original source. Neither the third-party source tree nor an `.olean` is redistributed here. The original source reports a separate Lean 4.32 kernel verification. Its 4.32 objects cannot serve as 4.35 evidence.

## What was actually compared

* Upstream XTT `35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5`: the exact transitive import closure of `AFEquality.OrdinaryInequality` is 44 files; the requested equality file and `Extrusion` are already included. The compactness proof adds only `BlaschkeSelection`, giving 45 files / 6,628 original source lines. No import of the entire equality project.
* Upstream’s [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997) was compared directly to the [project’s 4.35.0 revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). For this check the old source archive SHA-256 was `86916f6d7a0abee5bec9565f8d1d456ecda937389464acca9f8cea8490c4797b`. The lexical index read 8,264 old Mathlib modules, current Mathlib, and current Lean core, compared declarations actually mentioned by these geometry modules and looked up canonical aliases. All 45 distinct direct Mathlib imports exist in the 4.35 tree. Names in unrelated namespaces sharing a suffix were not patched. Source checks cannot detect a change of tactic behavior, local inference or simplification.
* Each fresh replay uses a single allocated compiler lock and `lean -j1 -DwarningAsError=true --error=hasSorry`. For each result the isolated run records source, direct dependency and object SHA-256, exact version, timestamps, exit status and unfiltered compiler log. A nonzero exit never certifies a module.

## Mechanical patch queue

These substitutions preserve the mathematical statements. The first 4.35 diagnostic already confirmed both `Approximation` renames and its local-instance linter. The original cleanup in `MeasureUniqueness` has already been accepted by Lean; later comparable substitutions, even when mechanically found, are provisional until their own strict check.

|Old use|Current API / reason|
|---|---|
|`isCompact_setOf_finiteMeasure_le_of_compactSpace`|`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`; the stable finite-measure Prokhorov compactness theorem. |
|`setOf_forall`, `mem_setOf_eq`|`ofPred_forall`, `mem_ofPred_eq`; same predicate-to-set equalities. |
|`lipschitz_infDist_set x`|`NonemptyCompacts.lipschitz_infDist_const x`; the domain and Lipschitz constant 1 are unchanged. |
|`if_true`, `if_pos`, `if_neg`|Lean core `ite_true`, `ite_eq_left`, `ite_eq_right`, respectively. |
|`totallyBounded_convexHull _ h`|`totallyBounded_convexHull.mpr h`; the old one-way application became an iff. |
|`letI` in proposition tactic goals|`let`, retaining the same assigned classes and witnesses. We found 25 original occurrences of this form, including two in the already strict `MeasureUniqueness`. The 4.35 linter explicitly checks for a Prop goal. No new instance assumption is introduced. |

Exact source fingerprints (12 hex characters for navigation; the recipe below checks the full values). Line numbers refer to the unmodified upstream file.

|Module|Changed old-source lines|Pinned SHA-256 prefix|Port SHA-256 prefix|
|---|---|---|---|
|`AFEquality.BlaschkeSelection`|26, 41, 64|`4eeff62a51b9`|`44a0d3d40967`|
|`AFEquality.MeasureUniqueness`|26, 143–144|`b16e419ccd45`|`3463cbdda97f`|
|`AFEquality.Approximation`|110, 115|`21ae11ae98c2`|`e26dbeb906ba`|
|`AFEquality.PolytopeFormula`|729, 943, 957|`40668d7b6cb2`|`86ad59904c15`|
|`AFEquality.SimpleSupportFan`|127, 135, 229|`1ffa1f514985`|`7c5cab066ddb`|
|`AFEquality.SupportPerturbation`|65|`34a2d6c64e14`|`40925ab5ae12`|
|`AFEquality.PolytopalDifferences`|30, 57|`526daf5f66f6`|`ab933cf73f84`|
|`AFEquality.EqualityCriterion`|28, 108–109|`51be859a2785`|`93188f3d0407`|
|`AFEquality.Degenerate`|26, 94–95|`7481f66f9e29`|`83372684d6af`|
|`AFEquality.PolytopalInequality`|33, 48, 56|`6e9a0c133786`|`18f3e886cc69`|
|`AFEquality.FacetInterior`|36, 46|`c23d78ac7e9b`|`1fb6e699af46`|
|`AFEquality.RadialApproximation`|44, 61|`77d7d14f0d75`|`68cc834d81cd`|
|`AFEquality.Sufficiency`|31, 38–39, 89|`c5a093c48122`|`a0109a694499`|
|`AFEquality.UpperAreaComparison`|47, 112, 116|`339352611089`|`f642d52ce81c`|
|`AFEquality.StrictMixedMonotonicity`|50|`3ad77da0b709`|`7044cead27f1`|
|`AFEquality.SimpleFacetChart`|51|`6506f3ab67e2`|`875995a04eb1`|
|`AFEquality.OrdinaryInequality`|24–26|`470418df7af8`|`727f1cb2fc4c`|

17 upstream files changed / 42 original lines touched; no third-party theorem statement changes from the listed substitutions.

### Reconstruct in a separate clean checkout

Supply the unaltered pinned XTT revision as the working directory. The script refuses drift, checks both full SHA-256 values and touches only the listed files. It does not invoke Lean, disable any option, add an axiom, or alter the frozen upstream checkout if run in its own copy.

```python
from pathlib import Path
from hashlib import sha256
import re
checks = {
    'AFEquality/BlaschkeSelection.lean': ('4eeff62a51b93052f7a055ab7a23775f9e98a2ffd729980fced9bc194d7977c2', '44a0d3d40967655cff0fa03e46b6ac5ab97d41f180c2cb3487d4adf9e87f536a'),
    'AFEquality/MeasureUniqueness.lean': ('b16e419ccd455658c68f36d1fc72bb2e9756f0b4f0c84b5c5b1a27d76f4cad31', '3463cbdda97f852a93626b1193233c483c2cf625e5e1b294ec8215bebb0bf09a'),
    'AFEquality/Approximation.lean': ('21ae11ae98c26ee545e841ef39a8d0089f2f92969141c480ed72d395a8640930', 'e26dbeb906bab9a6f2df61c20ec9f15a1db2334a8bd013da2dbc18b92ec5a61e'),
    'AFEquality/PolytopeFormula.lean': ('40668d7b6cb280bcec8ce7ca9e676653f33f9facfac587c636a418bcca08baa6', '86ad59904c1584e021a2669a647714040004ff192c562d0c21066901e94610ab'),
    'AFEquality/SimpleSupportFan.lean': ('1ffa1f51498515f967acd07c46fc79be127321d2583e599645264785101edd0f', '7c5cab066ddb14f9953c0c7667f021a86231293e7dc53e67fc3cdf282eaf1f4b'),
    'AFEquality/SupportPerturbation.lean': ('34a2d6c64e1419d1caec85b36d06a0d7974b012473f94ec096f555689db0c635', '40925ab5ae12c2d1cbcc3c76855aac0dc5b22094267c794e17594d7525abe3ec'),
    'AFEquality/PolytopalDifferences.lean': ('526daf5f66f6a31619e2a7b28472c7be31b81d265617dafca0c3714768aee60d', 'ab933cf73f84fed8196d2cae71d524374f650ed150f77aa0d84f98ab6422ad57'),
    'AFEquality/EqualityCriterion.lean': ('51be859a27858acad14b25253fad4e107398bd399707588e0c5a4648a78415f7', '93188f3d04078676ce6f4d2690ed6e1f0afbbeeeeabb393647ef69ba5838f167'),
    'AFEquality/Degenerate.lean': ('7481f66f9e29c63f2e57d6657fb5db52dba716decd911054f714d65e68aeb0ca', '83372684d6af30121b2288f56960727926c6eafb9dc631e00c1ac1d801c2036a'),
    'AFEquality/PolytopalInequality.lean': ('6e9a0c133786bcfd452003f51a738754dce9af3829b29e6733abc5f3aa41a3d2', '18f3e886cc694ef966a6aee04e242b402d5b8602e246f49d068a2495861cd619'),
    'AFEquality/FacetInterior.lean': ('c23d78ac7e9bbfc4f48e26a7a98ddb0a5fef5e476a5bae4ca9014cd07d65a0ea', '1fb6e699af46fb4068f9547b052a606e3f13a93edc8788645cdf97fbcc4c7276'),
    'AFEquality/RadialApproximation.lean': ('77d7d14f0d75a16c7298e691b0c517d0baa1763dcdaecb5878220ecac54e416b', '68cc834d81cd3de1270fb9d8211120b348398d2fee51ec7ce1acea053092e832'),
    'AFEquality/Sufficiency.lean': ('c5a093c48122334ec967669f5b68220e2bc7d4ebe074e92b028625fa06ab3e09', 'a0109a694499cff865cec53544d208751da17b69d8dc65d1f03c031ffa84159d'),
    'AFEquality/UpperAreaComparison.lean': ('339352611089da3dc62fb9c98f5b95ae9e2b3b22c5079e459846708ef2844211', 'f642d52ce81ca3f1dce6ae8dccffd05ab34277a3915a386bbd46922d2b5b6b47'),
    'AFEquality/StrictMixedMonotonicity.lean': ('3ad77da0b7093028e083cce6d88ced5b537300d63b89b45858c346f3c47a0164', '7044cead27f13b18c39e1e0037b107d6e3358409502a012b0b27290bf0b378d8'),
    'AFEquality/SimpleFacetChart.lean': ('6506f3ab67e20600efd34967b8bc8054ca356bbfe5fb4e04a14794ce08a2633b', '875995a04eb11b19f5bf8a6665a0353595450d294c7f5374b9ad2ac50b53443b'),
    'AFEquality/OrdinaryInequality.lean': ('470418df7af82c79513da7b8d6bcddf8b0b5813fbf030d48bb4186b5868b2396', '727f1cb2fc4c05861d7d0cbd82a0b2bf07b2f31794cc149da2e08181cb70be23'),
}
rename = {
    'isCompact_setOf_finiteMeasure_le_of_compactSpace':'isCompact_setOfPred_finiteMeasure_le_of_compactSpace',
    'setOf_forall':'ofPred_forall', 'mem_setOf_eq':'mem_ofPred_eq',
    'lipschitz_infDist_set':'NonemptyCompacts.lipschitz_infDist_const',
    'if_true':'ite_true', 'if_pos':'ite_eq_left', 'if_neg':'ite_eq_right',
}
for rel, (old, new) in checks.items():
    path = Path(rel); src = path.read_bytes(); assert sha256(src).hexdigest()==old, rel
    s = src.decode()
    s = re.sub(r'(?m)^([ \t]*)letI\b',r'\1let',s)
    for a,b in rename.items(): s = re.sub(r'\b'+a+r'\b',lambda _: b,s)
    # The source contains exactly these old applications. No blanket change to
    # other occurrences of `totallyBounded_convexHull` or to its conclusion.
    s = s.replace('totallyBounded_convexHull _ (K.isCompact.union L.isCompact).totallyBounded','totallyBounded_convexHull.mpr (K.isCompact.union L.isCompact).totallyBounded')
    s = s.replace('totallyBounded_convexHull _ hc.totallyBounded','totallyBounded_convexHull.mpr hc.totallyBounded')
    out = s.encode(); assert sha256(out).hexdigest()==new,rel
    path.write_bytes(out)
```

## Actual dependency order and evidence

The 45 rows below are an upstream-only topological order, **not** a request to run a cold Lake build. Start only a dependency-ready module at a time in the assigned slot, stopping on any failure. A source change invalidates every transitive dependent. `Inherited` here means exact source/object bytes from the earlier isolated strict baseline; `fresh` means the new single-module runner observed exit 0. `Pending` is deliberately not a kernel claim.

|Module|Direct XTT prerequisites|State|
|---|---|---|
|`AFEquality.Support`|none|Inherited|
|`AFEquality.Geometry`|`Support`|Inherited|
|`AFEquality.MixedVolume`|`Geometry`|Inherited|
|`AFEquality.Extrusion`|`MixedVolume`|Pending|
|`AFEquality.Continuity`|`MixedVolume`|Inherited|
|`AFEquality.BlaschkeSelection`|`Continuity`|Pending|
|`AFEquality.Statements`|`MixedVolume`|Inherited|
|`AFEquality.MeasureUniqueness`|`Statements`|Inherited|
|`AFEquality.Approximation`|`MeasureUniqueness`, `Continuity`|Fresh|
|`AFEquality.PolytopeFormula`|`Approximation`|Pending|
|`AFEquality.SimpleSupportFan`|`PolytopeFormula`|Pending|
|`AFEquality.Auxiliary`|`PolytopeFormula`|Pending|
|`AFEquality.SupportDetermination`|`SimpleSupportFan`, `Auxiliary`|Pending|
|`AFEquality.SupportPerturbation`|`SimpleSupportFan`, `Auxiliary`|Pending|
|`AFEquality.SupportLinear`|`SupportDetermination`, `SupportPerturbation`|Pending|
|`AFEquality.PolytopalDifferences`|`Approximation`|Pending|
|`AFEquality.Translations`|`Statements`|Pending|
|`AFEquality.CenteredTests`|`Auxiliary`, `Translations`|Pending|
|`AFEquality.FixedPencil`|`Auxiliary`|Pending|
|`AFEquality.LineMeasure`|`MeasureUniqueness`|Pending|
|`AFEquality.FacetInduction`|`PolytopalDifferences`, `CenteredTests`, `FixedPencil`, `LineMeasure`|Pending|
|`AFEquality.FacetChart`|`PolytopeFormula`|Pending|
|`AFEquality.FacetWeightsAll`|`FacetInduction`, `FacetChart`|Pending|
|`AFEquality.FacetNormals`|`SupportDetermination`|Pending|
|`AFEquality.FacetReindexing`|`FacetWeightsAll`, `FacetNormals`, `CenteredTests`|Pending|
|`AFEquality.EqualityCriterion`|`MeasureUniqueness`, `Translations`|Pending|
|`AFEquality.Degenerate`|`EqualityCriterion`|Pending|
|`AFEquality.PolytopalInequality`|none|Pending|
|`AFEquality.SignedFacetMatrix`|`PolytopalInequality`|Pending|
|`AFEquality.FacetMatrixRows`|`SupportLinear`, `FacetReindexing`, `Degenerate`, `SignedFacetMatrix`|Pending|
|`AFEquality.FacetInterior`|`SimpleSupportFan`, `FacetChart`|Pending|
|`AFEquality.RadialApproximation`|`MeasureUniqueness`|Pending|
|`AFEquality.Sufficiency`|`Degenerate`, `RadialApproximation`|Pending|
|`AFEquality.PolytopeReduction`|`Approximation`, `Sufficiency`|Pending|
|`AFEquality.PolytopalFacetChart`|`PolytopalInequality`, `FacetChart`, `SimpleSupportFan`, `CenteredTests`, `PolytopeReduction`|Pending|
|`AFEquality.FacetVariation`|`SupportDetermination`, `PolytopalFacetChart`|Pending|
|`AFEquality.UpperAreaComparison`|`Sufficiency`|Pending|
|`AFEquality.StrictMixedMonotonicity`|`UpperAreaComparison`, `PolytopalDifferences`|Pending|
|`AFEquality.PositiveFacetMatrix`|`FacetMatrixRows`, `FacetInterior`, `FacetVariation`, `StrictMixedMonotonicity`|Pending|
|`AFEquality.TightPresentation`|`FacetInterior`, `SupportDetermination`|Pending|
|`AFEquality.SimpleFacetChart`|`TightPresentation`, `SupportLinear`|Pending|
|`AFEquality.FacetConnectivity`|`SimpleSupportFan`|Pending|
|`AFEquality.SimpleChartInequality`|`PositiveFacetMatrix`, `SimpleFacetChart`, `FacetConnectivity`|Pending|
|`AFEquality.PlanarInequality`|`Statements`, `Extrusion`|Pending|
|`AFEquality.OrdinaryInequality`|`SimpleChartInequality`, `PlanarInequality`|Pending|

Current strict artifacts: **1 fresh**, **6 inherited**, **38 pending**. Until the ordinary inequality passes and a dedicated `#print axioms AFEquality.alexandrov_fenchel` audit is clean, do not claim a strict AF endpoint. Even a clean AF endpoint would not certify the Kiwi ellipse theorem. The latter requires the complete [Kiwi/iid replay](REPLAY-PLAN.md).
