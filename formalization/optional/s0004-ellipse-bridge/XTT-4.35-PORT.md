# Pinned XTT Alexandrov–Fenchel: Lean 4.35 port and strict evidence

This is a minimal, isolated dependency port, **not** a claim that the ellipse theorem has passed. Julius Chandler (XTT) owns the [original Apache-2.0 geometry formalization](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5). Retain [the LICENSE](https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/LICENSE), copyright headers and attribution when materializing the original source. [A byte-identical license copy](XTT-LICENSE.md) is provided with this port recipe. Original upstream headers: `Copyright (c) 2026 XTT`. Cite Julius Chandler (XTT), *All equality cases of the Alexandrov–Fenchel inequality for arbitrary compact convex bodies* and its [software citation record](https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/CITATION.cff). Neither the third-party source tree nor an `.olean` is redistributed here. The original source reports a separate Lean 4.32 kernel verification. Its 4.32 objects cannot serve as 4.35 evidence.

## What was actually compared

* Upstream XTT `35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5`: the exact transitive import closure of `AFEquality.OrdinaryInequality` is 44 files; the requested equality file and `Extrusion` are already included. The compactness proof adds only `BlaschkeSelection`, giving 45 files / 6,628 original source lines. No import of the entire equality project.
* Upstream’s [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997) was compared directly to the [project’s 4.35.0 revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). For this check the old source archive SHA-256 was `86916f6d7a0abee5bec9565f8d1d456ecda937389464acca9f8cea8490c4797b`. The lexical index read 8,264 old Mathlib modules, current Mathlib, and current Lean core, compared declarations actually mentioned by these geometry modules and looked up canonical aliases. All 45 distinct direct Mathlib imports exist in the 4.35 tree. Names in unrelated namespaces sharing a suffix were not patched. Source checks cannot detect a change of tactic behavior, local inference or simplification.
* Each fresh replay uses a single allocated compiler lock and `lean -j1 -DwarningAsError=true --error=hasSorry`. For each result the isolated run records source, direct dependency and object SHA-256, exact version, timestamps, exit status and unfiltered compiler log. A nonzero exit never certifies a module.

## Mechanical patch queue

These substitutions preserve the mathematical statements. The first 4.35 diagnostic already confirmed both `Approximation` renames and its local-instance linter. The original cleanup in `MeasureUniqueness` has already been accepted by Lean; all corresponding substitutions in this 45-module closure have now passed their strict checks.

|Old use|Current API / reason|
|---|---|
|`isCompact_setOf_finiteMeasure_le_of_compactSpace`|`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`; the stable finite-measure Prokhorov compactness theorem. |
|`setOf_forall`, `mem_setOf_eq`|`ofPred_forall`, `mem_ofPred_eq`; same predicate-to-set equalities. |
|`lipschitz_infDist_set x`|`NonemptyCompacts.lipschitz_infDist_const x`; the domain and Lipschitz constant 1 are unchanged. |
|`if_true`, `if_pos`, `if_neg`|Lean core `ite_true`, `ite_eq_left`, `ite_eq_right`, respectively. |
|`totallyBounded_convexHull _ h`|`totallyBounded_convexHull.mpr h`; the old one-way application became an iff. |
|`Extrusion.split_axis` coordinate simp|4.35 no longer reduced the anonymous linear-map application under the old `simp`. The staged proof changes to the explicit coordinates and applies `PiLp.single_eq_same` / `PiLp.single_eq_of_ne`. Its statement is unchanged; the evidence row records whether replay passed. |
|Implicit `[DecidableEq ι]` or `[Fintype ι]` in finite-facet lemmas|Lean explicitly reports when automatic generalization added this unused section instance; locally `omit … in` only the listed, unused instances rather than disabling the linter or adding an axiom. |
|`letI` in proposition tactic goals|`let`, retaining the same assigned classes and witnesses. We found 25 original occurrences of this form, including two in the already strict `MeasureUniqueness`. The 4.35 linter explicitly checks for a Prop goal. No new instance assumption is introduced. |

Exact source fingerprints (12 hex characters for navigation; the recipe below checks the full values). Line numbers refer to the unmodified upstream file.

|Module|Changed old-source lines|Pinned SHA-256 prefix|Port SHA-256 prefix|
|---|---|---|---|
|`AFEquality.Extrusion`|111, 113|`aa8b77af1da4`|`e5ededcf6151`|
|`AFEquality.BlaschkeSelection`|26, 41, 64|`4eeff62a51b9`|`44a0d3d40967`|
|`AFEquality.MeasureUniqueness`|26, 143–144|`b16e419ccd45`|`3463cbdda97f`|
|`AFEquality.Approximation`|110, 115|`21ae11ae98c2`|`e26dbeb906ba`|
|`AFEquality.PolytopeFormula`|729, 943, 957|`40668d7b6cb2`|`86ad59904c15`|
|`AFEquality.SimpleSupportFan`|80–79, 95–94, 108–107, 127, 135, 141–140, 187–186, 202–201, 229, 280–279|`1ffa1f514985`|`cb76efff6193`|
|`AFEquality.SupportDetermination`|16–15, 98–97, 135–134|`a8893e849024`|`15a51f51c2f8`|
|`AFEquality.SupportPerturbation`|19–18, 50–49, 65, 113–112|`34a2d6c64e14`|`694db64f4409`|
|`AFEquality.SupportLinear`|14–13, 91–90|`bec21608febd`|`500ea8f59f05`|
|`AFEquality.PolytopalDifferences`|30, 57|`526daf5f66f6`|`ab933cf73f84`|
|`AFEquality.FacetReindexing`|15–14|`82b6a7e17b62`|`434da76450e3`|
|`AFEquality.EqualityCriterion`|28, 108–109|`51be859a2785`|`93188f3d0407`|
|`AFEquality.Degenerate`|26, 94–95|`7481f66f9e29`|`83372684d6af`|
|`AFEquality.PolytopalInequality`|33, 48, 56|`6e9a0c133786`|`18f3e886cc69`|
|`AFEquality.SignedFacetMatrix`|31–30|`e4590b6f8d7c`|`5dbc38653ab3`|
|`AFEquality.FacetMatrixRows`|54–53|`b2c1bb54c09f`|`679f590e9792`|
|`AFEquality.FacetInterior`|36, 46|`c23d78ac7e9b`|`1fb6e699af46`|
|`AFEquality.RadialApproximation`|44, 61|`77d7d14f0d75`|`68cc834d81cd`|
|`AFEquality.Sufficiency`|31, 38–39, 89|`c5a093c48122`|`a0109a694499`|
|`AFEquality.PolytopalFacetChart`|31–30, 194–193, 204, 213–212|`5dd604ae1328`|`d0b152011c43`|
|`AFEquality.FacetVariation`|14–13|`bc20f7215d3e`|`97a4de82988a`|
|`AFEquality.UpperAreaComparison`|47, 112, 116|`339352611089`|`f642d52ce81c`|
|`AFEquality.StrictMixedMonotonicity`|50|`3ad77da0b709`|`7044cead27f1`|
|`AFEquality.PositiveFacetMatrix`|16–15|`b97f50bd18b6`|`a4993d6c27bd`|
|`AFEquality.TightPresentation`|15–14|`0f6347449777`|`b7d5ac01aa45`|
|`AFEquality.SimpleFacetChart`|51|`6506f3ab67e2`|`875995a04eb1`|
|`AFEquality.OrdinaryInequality`|24–26|`470418df7af8`|`727f1cb2fc4c`|

27 upstream files changed; 45 old / 72 new lines in changed hunks. No mathematical conclusion was weakened. The compiler-suggested `omit` edits remove only genuinely unused local instances from theorem generalization.

### Reconstruct in a separate clean checkout

Supply the unaltered pinned XTT revision as the working directory. The script refuses drift, checks both full SHA-256 values and touches only the listed files. It does not invoke Lean, disable any option, add an axiom, or alter the frozen upstream checkout if run in its own copy.

```python
from pathlib import Path
from hashlib import sha256
import re
checks = {
    'AFEquality/Extrusion.lean': ('aa8b77af1da4aaa5e68066004ac94c7ecc655176d582895d81dccf82a7faa4e2', 'e5ededcf6151492381a1bc8c07a3cf7135a64534e7c6a559915a2902ba670742'),
    'AFEquality/BlaschkeSelection.lean': ('4eeff62a51b93052f7a055ab7a23775f9e98a2ffd729980fced9bc194d7977c2', '44a0d3d40967655cff0fa03e46b6ac5ab97d41f180c2cb3487d4adf9e87f536a'),
    'AFEquality/MeasureUniqueness.lean': ('b16e419ccd455658c68f36d1fc72bb2e9756f0b4f0c84b5c5b1a27d76f4cad31', '3463cbdda97f852a93626b1193233c483c2cf625e5e1b294ec8215bebb0bf09a'),
    'AFEquality/Approximation.lean': ('21ae11ae98c26ee545e841ef39a8d0089f2f92969141c480ed72d395a8640930', 'e26dbeb906bab9a6f2df61c20ec9f15a1db2334a8bd013da2dbc18b92ec5a61e'),
    'AFEquality/PolytopeFormula.lean': ('40668d7b6cb280bcec8ce7ca9e676653f33f9facfac587c636a418bcca08baa6', '86ad59904c1584e021a2669a647714040004ff192c562d0c21066901e94610ab'),
    'AFEquality/SimpleSupportFan.lean': ('1ffa1f51498515f967acd07c46fc79be127321d2583e599645264785101edd0f', 'cb76efff61939939a2e2a9daf2052050a7dd18ff1960e7f4fa09e42c2b651824'),
    'AFEquality/SupportDetermination.lean': ('a8893e849024c453c6982fe591270c233ce5b4a3dc7cbc900810f43dd4263537', '15a51f51c2f8c5f5feddd68bde52fd7eebc930e6fa4c3475917ec7c26aa710f9'),
    'AFEquality/SupportPerturbation.lean': ('34a2d6c64e1419d1caec85b36d06a0d7974b012473f94ec096f555689db0c635', '694db64f44093eb59bc759dbe39e47b0f42c28a0a91986b6932859d12d3a49fb'),
    'AFEquality/SupportLinear.lean': ('bec21608febd3c199412b6b64a0ecfd51dbded44cdcdc0de91681206ab43cfba', '500ea8f59f05647ccf67b1fafa9cc696400e5c30c087d1149518edb527a74bf2'),
    'AFEquality/PolytopalDifferences.lean': ('526daf5f66f6a31619e2a7b28472c7be31b81d265617dafca0c3714768aee60d', 'ab933cf73f84fed8196d2cae71d524374f650ed150f77aa0d84f98ab6422ad57'),
    'AFEquality/FacetReindexing.lean': ('82b6a7e17b62bdf517e2abee9272eabdbb5fa2365367953c32d9343ed2d698de', '434da76450e354bdd324d11daeff5de104c920c04eb6f56feb0dc9bbc2f1aa93'),
    'AFEquality/EqualityCriterion.lean': ('51be859a27858acad14b25253fad4e107398bd399707588e0c5a4648a78415f7', '93188f3d04078676ce6f4d2690ed6e1f0afbbeeeeabb393647ef69ba5838f167'),
    'AFEquality/Degenerate.lean': ('7481f66f9e29c63f2e57d6657fb5db52dba716decd911054f714d65e68aeb0ca', '83372684d6af30121b2288f56960727926c6eafb9dc631e00c1ac1d801c2036a'),
    'AFEquality/PolytopalInequality.lean': ('6e9a0c133786bcfd452003f51a738754dce9af3829b29e6733abc5f3aa41a3d2', '18f3e886cc694ef966a6aee04e242b402d5b8602e246f49d068a2495861cd619'),
    'AFEquality/SignedFacetMatrix.lean': ('e4590b6f8d7c63c559856c333175ec67d3d181ee13da903ec174b8d26bd3b81d', '5dbc38653ab37e62a12e67f92c1b6beaee85eb1186a2f6a67ec01e0068aa352a'),
    'AFEquality/FacetMatrixRows.lean': ('b2c1bb54c09f5c710ca3c50c0a2c66a77f2d0914ab027ee216c4d709cc1dbb04', '679f590e9792ffd384761d95ab4acca1c5fe66d7108389e3a1297925dd7e577c'),
    'AFEquality/FacetInterior.lean': ('c23d78ac7e9bbfc4f48e26a7a98ddb0a5fef5e476a5bae4ca9014cd07d65a0ea', '1fb6e699af46fb4068f9547b052a606e3f13a93edc8788645cdf97fbcc4c7276'),
    'AFEquality/RadialApproximation.lean': ('77d7d14f0d75a16c7298e691b0c517d0baa1763dcdaecb5878220ecac54e416b', '68cc834d81cd3de1270fb9d8211120b348398d2fee51ec7ce1acea053092e832'),
    'AFEquality/Sufficiency.lean': ('c5a093c48122334ec967669f5b68220e2bc7d4ebe074e92b028625fa06ab3e09', 'a0109a694499cff865cec53544d208751da17b69d8dc65d1f03c031ffa84159d'),
    'AFEquality/PolytopalFacetChart.lean': ('5dd604ae1328d63fc9ca4d45cfe44793bda23455e0b43b2693e1d28ba03cdf15', 'd0b152011c4308593499876f51dc8d88633398e50584dc6c49fc693a14ff84b4'),
    'AFEquality/FacetVariation.lean': ('bc20f7215d3e46844e40dee6f548e62dbc52391387057dd1e15f610681a04ddb', '97a4de82988a5c3ff8fee37c1ba9d78a4865b4f70cebaecd34c6b1461cda830f'),
    'AFEquality/UpperAreaComparison.lean': ('339352611089da3dc62fb9c98f5b95ae9e2b3b22c5079e459846708ef2844211', 'f642d52ce81ca3f1dce6ae8dccffd05ab34277a3915a386bbd46922d2b5b6b47'),
    'AFEquality/StrictMixedMonotonicity.lean': ('3ad77da0b7093028e083cce6d88ced5b537300d63b89b45858c346f3c47a0164', '7044cead27f13b18c39e1e0037b107d6e3358409502a012b0b27290bf0b378d8'),
    'AFEquality/PositiveFacetMatrix.lean': ('b97f50bd18b6603fc1170931e2e455ba65dd90637d236ae6c559d8108ef21dd1', 'a4993d6c27bd2572b59c88e7960a681af7e3601e36b218901174ff17b8101283'),
    'AFEquality/TightPresentation.lean': ('0f6347449777275bee0f09ab8455a1f3d16cfc4c64bd76f13f1c62360e3bca78', 'b7d5ac01aa4502c99d4d8f3eef0b29e47fd02659821082511a17ee45fce48442'),
    'AFEquality/SimpleFacetChart.lean': ('6506f3ab67e20600efd34967b8bc8054ca356bbfe5fb4e04a14794ce08a2633b', '875995a04eb11b19f5bf8a6665a0353595450d294c7f5374b9ad2ac50b53443b'),
    'AFEquality/OrdinaryInequality.lean': ('470418df7af82c79513da7b8d6bcddf8b0b5813fbf030d48bb4186b5868b2396', '727f1cb2fc4c05861d7d0cbd82a0b2bf07b2f31794cc149da2e08181cb70be23'),
}
extra = {'AFEquality/Extrusion.lean': [(110, 111, ['  · change t * (PiLp.single 2 i (1 : ℝ) : Space (n+1)) i = t\n', '    rw [PiLp.single_eq_same, mul_one]\n']), (112, 113, ['    change t * (PiLp.single 2 i (1 : ℝ) : Space (n+1)) (i.succAbove j) = 0\n', '    rw [PiLp.single_eq_of_ne (p := 2) (Fin.succAbove_ne i j), mul_zero]\n'])], 'AFEquality/SimpleSupportFan.lean': [(79, 79, ['omit [DecidableEq ι] in\n']), (94, 94, ['omit [DecidableEq ι] in\n']), (107, 107, ['omit [DecidableEq ι] in\n']), (140, 140, ['omit [DecidableEq ι] in\n']), (186, 186, ['omit [DecidableEq ι] in\n']), (201, 201, ['omit [DecidableEq ι] in\n']), (279, 279, ['omit [DecidableEq ι] in\n'])], 'AFEquality/SupportDetermination.lean': [(15, 15, ['omit [DecidableEq ι] in\n']), (97, 97, ['omit [DecidableEq ι] in\n']), (134, 134, ['omit [DecidableEq ι] in\n'])], 'AFEquality/SupportPerturbation.lean': [(18, 18, ['omit [DecidableEq ι] in\n']), (49, 49, ['omit [DecidableEq ι] in\n']), (112, 112, ['omit [DecidableEq ι] in\n'])], 'AFEquality/SupportLinear.lean': [(13, 13, ['omit [Fintype ι] in\n']), (90, 90, ['omit [DecidableEq ι] in\n'])], 'AFEquality/FacetReindexing.lean': [(14, 14, ['omit [DecidableEq ι] in\n'])], 'AFEquality/SignedFacetMatrix.lean': [(30, 30, ['omit [DecidableEq ι] in\n'])], 'AFEquality/FacetMatrixRows.lean': [(53, 53, ['omit [DecidableEq ι] in\n'])], 'AFEquality/PolytopalFacetChart.lean': [(30, 30, ['omit [Nonempty ι] in\n']), (193, 193, ['omit [Nonempty ι] in\n']), (203, 204, ['  refine (ridgeMatrix_mulVec (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖)\n', '    (fun i j => ⟪(u i).val,(u j).val⟫) (fun j => sphereSupport K (u j)) i).trans ?_\n']), (212, 212, ['omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in\n'])], 'AFEquality/FacetVariation.lean': [(13, 13, ['omit [DecidableEq ι] in\n'])], 'AFEquality/PositiveFacetMatrix.lean': [(15, 15, ['omit [DecidableEq ι] in\n'])], 'AFEquality/TightPresentation.lean': [(14, 14, ['omit [DecidableEq ι] in\n'])]}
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
    lines = s.splitlines(keepends=True)
    for i,j,changed in reversed(extra.get(rel, [])): lines[i:j] = changed
    out = (''.join(lines)).encode(); assert sha256(out).hexdigest()==new,rel
    path.write_bytes(out)
```

## Actual dependency order and evidence

The 45 rows below are an upstream-only topological order, **not** a request to run a cold Lake build. Start only a dependency-ready module at a time in the assigned slot, stopping on any failure. A source change invalidates every transitive dependent. `Inherited` here means exact source/object bytes from the earlier isolated strict baseline; `fresh` means the new single-module runner observed exit 0. `Pending` is deliberately not a kernel claim.

|Module|Direct XTT prerequisites|State|
|---|---|---|
|`AFEquality.Support`|none|Inherited|
|`AFEquality.Geometry`|`Support`|Inherited|
|`AFEquality.MixedVolume`|`Geometry`|Inherited|
|`AFEquality.Extrusion`|`MixedVolume`|Fresh|
|`AFEquality.Continuity`|`MixedVolume`|Inherited|
|`AFEquality.BlaschkeSelection`|`Continuity`|Fresh|
|`AFEquality.Statements`|`MixedVolume`|Inherited|
|`AFEquality.MeasureUniqueness`|`Statements`|Inherited|
|`AFEquality.Approximation`|`MeasureUniqueness`, `Continuity`|Fresh|
|`AFEquality.PolytopeFormula`|`Approximation`|Fresh|
|`AFEquality.SimpleSupportFan`|`PolytopeFormula`|Fresh|
|`AFEquality.Auxiliary`|`PolytopeFormula`|Fresh|
|`AFEquality.SupportDetermination`|`SimpleSupportFan`, `Auxiliary`|Fresh|
|`AFEquality.SupportPerturbation`|`SimpleSupportFan`, `Auxiliary`|Fresh|
|`AFEquality.SupportLinear`|`SupportDetermination`, `SupportPerturbation`|Fresh|
|`AFEquality.PolytopalDifferences`|`Approximation`|Fresh|
|`AFEquality.Translations`|`Statements`|Fresh|
|`AFEquality.CenteredTests`|`Auxiliary`, `Translations`|Fresh|
|`AFEquality.FixedPencil`|`Auxiliary`|Fresh|
|`AFEquality.LineMeasure`|`MeasureUniqueness`|Fresh|
|`AFEquality.FacetInduction`|`PolytopalDifferences`, `CenteredTests`, `FixedPencil`, `LineMeasure`|Fresh|
|`AFEquality.FacetChart`|`PolytopeFormula`|Fresh|
|`AFEquality.FacetWeightsAll`|`FacetInduction`, `FacetChart`|Fresh|
|`AFEquality.FacetNormals`|`SupportDetermination`|Fresh|
|`AFEquality.FacetReindexing`|`FacetWeightsAll`, `FacetNormals`, `CenteredTests`|Fresh|
|`AFEquality.EqualityCriterion`|`MeasureUniqueness`, `Translations`|Fresh|
|`AFEquality.Degenerate`|`EqualityCriterion`|Fresh|
|`AFEquality.PolytopalInequality`|none|Fresh|
|`AFEquality.SignedFacetMatrix`|`PolytopalInequality`|Fresh|
|`AFEquality.FacetMatrixRows`|`SupportLinear`, `FacetReindexing`, `Degenerate`, `SignedFacetMatrix`|Fresh|
|`AFEquality.FacetInterior`|`SimpleSupportFan`, `FacetChart`|Fresh|
|`AFEquality.RadialApproximation`|`MeasureUniqueness`|Fresh|
|`AFEquality.Sufficiency`|`Degenerate`, `RadialApproximation`|Fresh|
|`AFEquality.PolytopeReduction`|`Approximation`, `Sufficiency`|Fresh|
|`AFEquality.PolytopalFacetChart`|`PolytopalInequality`, `FacetChart`, `SimpleSupportFan`, `CenteredTests`, `PolytopeReduction`|Fresh|
|`AFEquality.FacetVariation`|`SupportDetermination`, `PolytopalFacetChart`|Fresh|
|`AFEquality.UpperAreaComparison`|`Sufficiency`|Fresh|
|`AFEquality.StrictMixedMonotonicity`|`UpperAreaComparison`, `PolytopalDifferences`|Fresh|
|`AFEquality.PositiveFacetMatrix`|`FacetMatrixRows`, `FacetInterior`, `FacetVariation`, `StrictMixedMonotonicity`|Fresh|
|`AFEquality.TightPresentation`|`FacetInterior`, `SupportDetermination`|Fresh|
|`AFEquality.SimpleFacetChart`|`TightPresentation`, `SupportLinear`|Fresh|
|`AFEquality.FacetConnectivity`|`SimpleSupportFan`|Fresh|
|`AFEquality.SimpleChartInequality`|`PositiveFacetMatrix`, `SimpleFacetChart`, `FacetConnectivity`|Fresh|
|`AFEquality.PlanarInequality`|`Statements`, `Extrusion`|Fresh|
|`AFEquality.OrdinaryInequality`|`SimpleChartInequality`, `PlanarInequality`|Fresh|

Current strict artifacts: **39 fresh**, **6 inherited**. The ordinary inequality and its dedicated `#print axioms AFEquality.alexandrov_fenchel` query both passed; the output appears below. This certifies the imported AF dependency, not the Kiwi ellipse theorem. The latter requires the complete [Kiwi/iid replay](../../S0004-SCOPE.md).

### Actually audited inequality and extrusion endpoints

The separate strict import-and-print query exited 0. Its source SHA-256 is `6953e8473f7c5a3bad3ece1ffe1d97ae8c5c6b8083fb120504c0160559cfb924`, and the unfiltered query output SHA-256 is `0d84b615d811e99becde4713a01fd0bd5117c0b32782a4309a69aac93d2ce947`. The arbitrary-dimensional ordinary AF theorem is deliberately **not** included in this partial trace.

```text
'AFEquality.Planar.alexandrov_fenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.Extrusion.mixedVolume_axisSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.Extrusion.alexandrov_fenchel_segment_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Mixed area in every dimension

This is an unconditional construction, also for flat bodies. With the representing measure obtained for every tuple, neither monotonicity nor the affine perturbation identity requires an assumed geometric premise. The strict audit exited 0. Query SHA-256 `9cbf143e7172ad0498a7631cbf90ba1cba6b25ba0adff4fe09614abf620d65c4`; compiler output SHA-256 `9ec8bd65e16ddf4e35f508cc2c69210045922f21f72a7e7957eef5ab37d60e25`.

```text
'AFEquality.existsUnique_mixedAreaMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedAreaMeasure_represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedVolume_mono_of_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.afVolume_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Compactness of convex bodies in a fixed window

The compactness and closed-membership facts are for the actual Hausdorff convex-body space, not an abstract compactness assumption. The strict audit exited 0. Query SHA-256 `468acf7379c15b0863168afd53680893b11420c3276a7bd5e4868ed9bc936fc4`; compiler output SHA-256 `83b6d0bf579d0acdc3b31ec13f306f1a4f68c9c991fc240c950e28ebd1307f46`.

```text
'AFEquality.isCompact_bodies_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.isClosed_bodies_containing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Ordinary Alexandrov–Fenchel in every dimension

This is the unrestricted mixed-volume inequality for compact Euclidean convex bodies in all dimensions at least two, with no full-dimensionality or positivity premise. It is an upstream theorem strictly replayed on the pinned Kiwi toolchain, not a new AF result or a strict proof of the later ellipse theorem. The strict audit exited 0. Query SHA-256 `7880f6b748425098f04d1010e709a824812a380dfa4334ec4dfed3fa7cc371cd`; compiler output SHA-256 `e186207f16364a92b3c3eb39661339b7ebd0e331805670092c38803474970c85`.

```text
'AFEquality.alexandrov_fenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedAreaMeasure_represents' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.mixedVolume_mono_of_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.afVolume_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
'AFEquality.Extrusion.mixedVolume_axisSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
```
