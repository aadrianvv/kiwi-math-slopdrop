Strict replay standard three axioms only: strong diagonal heat continuity at zero (4.68s), strong Hilbert derivative at positive times (6.32s), physical exceptional elimination (4.29s) and actual spherical target read (3.46s). Partial #15 and #29 only.

```json
[
  {
    "path": "formalization/KiwiLean/S0003/DiagonalHeatContinuity.lean",
    "receipt": {
      "imports": {
        "KiwiLean.S0003.ResolventDiagonalHeat": "overlay:41b36982c59fa68f38d8e4ac3e1f5b4dd396b471facab81f2db57f0cdeccc53d",
        "Mathlib.Analysis.Normed.Group.Continuity": "external",
        "Mathlib.Analysis.Normed.Group.Tannery": "external",
        "Mathlib.Analysis.SpecialFunctions.Pow.Real": "external"
      },
      "source": "740ac3deed91038c6782eccc05cf61cd8c064ab8a380c6b2d910a7e8441af00b"
    }
  },
  {
    "path": "formalization/KiwiLean/S0003/DiagonalHeatDerivative.lean",
    "receipt": {
      "imports": {
        "KiwiLean.S0003.DiagonalHeatRateBound": "overlay:4d3ff4aacccd854240f43b6f369c31226ae81de9155e5888fbed1ed3efdc55e8",
        "Mathlib.Analysis.Calculus.Deriv.Slope": "external",
        "Mathlib.Analysis.Normed.Group.Tannery": "external",
        "Mathlib.Analysis.SpecialFunctions.Pow.Continuity": "external"
      },
      "source": "eda0c8ef524292df78b05dba849d9dcaf834591cb13f0f5fb30337817caec294"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/PhysicalExceptionalElimination.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.ActualSphereBranchData": "overlay:9077ad97f8013217eaf86b6df2b6ef50b3180ad141e26d1e77b8c969e841b9ad",
        "KiwiLean.R405.ConjugateRamificationCollision": "overlay:7418c97d7d8db238960d6b971496b14ef9f8df5ba7121f151e779452bfcbb863",
        "KiwiLean.R405.RealExceptionalFiber": "overlay:62eb4899192eef30f8589afb580b845e786475ba014c80f69cb38ed5653c6fd1",
        "KiwiLean.R405.SemiconjugacyDegree": "overlay:88621937d62a981f03dd30edf92883ab1b4e276e9aa6ac9c3dff23c7d3c7c782"
      },
      "source": "d5ffaa7e03ce2d404c54cecfcf2d94a2a13c0889876ee5732b399aaede13a356"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/SphericalTargetCoordinates.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.OriginalRationalNeighborhoods": "overlay:62e9f9b3e92a3788c0431936aecac27b6c88523f5920dadcfaf1f553840b0fef"
      },
      "source": "74babf5f8368229c4bf848ffb3dc9ed5bdd56291c277a8c53c6ec77a773233a3"
    }
  }
]
```
