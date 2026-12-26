Strict replay standard three axioms only: bounded scalar Laplace uniqueness (4.81s), real exceptional fibre elimination (3.51s), actual semiconjugacy degree (3.72s), conjugate fibre collision (4.05s). Partial #15 and #29 only.

```json
[
  {
    "path": "formalization/KiwiLean/S0003/IntegerLaplaceUniqueness.lean",
    "receipt": {
      "imports": {
        "Mathlib.Algebra.Polynomial.Eval.Degree": "external",
        "Mathlib.MeasureTheory.Integral.Bochner.Basic": "external",
        "Mathlib.MeasureTheory.Integral.ExpDecay": "external",
        "Mathlib.MeasureTheory.Measure.OpenPos": "external",
        "Mathlib.Tactic.Linarith": "external",
        "Mathlib.Tactic.Positivity": "external",
        "Mathlib.Tactic.Ring": "external",
        "Mathlib.Topology.ContinuousMap.Weierstrass": "external"
      },
      "source": "d65bafc0b8949cc912f3778fe447f214a2ba13880a91ebaf87723651fdb2e6b1"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/RealExceptionalFiber.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.GenuineExceptionalPoints": "overlay:c25eea4b42821bc54fd3edd247e90e6b44495fcb18f7e28276762e7e6365eacc"
      },
      "source": "cde689af0412f198177b7c54a0f412a20a95cb58da1b9db46da79885814ff507"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/SemiconjugacyDegree.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.GenuineExceptionalPoints": "overlay:c25eea4b42821bc54fd3edd247e90e6b44495fcb18f7e28276762e7e6365eacc"
      },
      "source": "9acacb6a6d965ffd6a441ef8457fe5d8dce52f5589e19f1e99abc9307ba5174f"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/ConjugateRamificationCollision.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.RationalSphereCharts": "overlay:3ab3b04b50742cfcf518c974befda4059bd7fe028ccc5adfbc9302a5dea0f25d",
        "Mathlib.Algebra.Polynomial.Div": "external",
        "Mathlib.Analysis.Normed.Ring.Finite": "external",
        "Mathlib.RingTheory.RootsOfUnity.Complex": "external"
      },
      "source": "1511c852e0e295a8b411b0ce07428627abd5715ba0e6eeee40364047b885bdb1"
    }
  }
]
```
