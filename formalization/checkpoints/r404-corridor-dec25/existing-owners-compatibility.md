# Fixed-origin ring reduction: canonical declaration owners

Base: `c3aaa6fd6c9fb3181a7a7e2e94f59e3eb4b2dbb7` (`dot-lean`). Comparison proof: [c0ae604d](https://github.com/aadrianvv/kiwi-math-slopdrop/commit/c0ae604df182db5ff036f8d076749ab09baf84b3).

Six source additions only. The canonical files `DiskRadial.lean` and `DiskCompare.lean` remain unchanged. Two imports point back to them: `Dec25CorridorArmInnerOrder` imports `DiskRadial`, and `Dec25CorridorRankedFromFaces` imports `DiskCompare`. No new definitions or duplicate owners for `Rim.radial`, `Rim.included`, or `Rim.rings`. The external mathematical premise is still the convergence in probability of a fixed-origin four-arm read in the ordinary full critical coupling.

The original version compiled strictly with the narrow declaration owners on its independent branch. This exact compatibility build is **pending**, not certified by the old receipts: the standard owners pull in the much larger old cone. Every direct import outside this commit was checked for presence at the base tree. No change to a ranked badge or to main.

| Added module | Difference from the native independent source |
| --- | --- |
| `Dec25CorridorFixedShapeAnnulus` | Identical. |
| `Dec25CorridorArmInnerOrder` | Import only: standard DiskRadial. |
| `Dec25CorridorFaceSlide` | Identical. |
| `Dec25CorridorFaceDistribution` | Identical. |
| `Dec25CorridorRankedFromFaces` | Import only: standard DiskCompare. |
| `Dec25CorridorOriginAnnularSource` | Identical. |
