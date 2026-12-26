Strict replay standard three axioms only: actual resolvent Hilbert sum and diagonal semigroup action (8.03s), actual projective fibres (4.77s), sphere branch data (7.94s). Partial #15 and #29 only.

```json
[
  {
    "path": "formalization/KiwiLean/S0003/ResolventDiagonalHeat.lean",
    "receipt": {
      "imports": {
        "KiwiLean.S0003.ActualResolventSpectrum": "overlay:87b325072c05b9e41904c0e19a31f1024418633d5a743324ce84d035eae81a0a",
        "Mathlib.Analysis.InnerProductSpace.l2Space": "external",
        "Mathlib.Analysis.SpecialFunctions.Exp": "external",
        "Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap": "external",
        "Mathlib.Tactic.NormNum": "external",
        "Mathlib.Tactic.Ring": "external"
      },
      "source": "3728d3a44e310b30f42df71b1a045ca489db6d06a83d675adaef951e086680ec"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/ActualProjectiveFibers.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.ProjectiveRootTotal": "overlay:7ee13b9fe9ad5ce747d70304d38cc7b05d875244e75d3e4d84e4dde19bd2ab05",
        "KiwiLean.R405.RationalSphereCharts": "overlay:3ab3b04b50742cfcf518c974befda4059bd7fe028ccc5adfbc9302a5dea0f25d",
        "Mathlib.Analysis.Complex.Polynomial.Basic": "external"
      },
      "source": "603148333b72df2493b5ab2599d8bcceb998822c8d16e4c6656e179d82d965d1"
    }
  },
  {
    "path": "formalization/KiwiLean/R405/ActualSphereBranchData.lean",
    "receipt": {
      "imports": {
        "KiwiLean.R405.ActualProjectiveFibers": "overlay:c275f27f478f21989318883774b4eba0c58acce0062979f3eb1949a85aa879b2",
        "KiwiLean.R405.BranchMultiplicity": "overlay:65d1acf30a7d970f24d341b6dcec1bd78d6512c7d2cc2be58175dd859db6862f",
        "KiwiLean.R405.OrbifoldDefect": "overlay:19fce119caea8725ff01b8dc83f4a939eddc98a0363650913545d25183bc1173",
        "KiwiLean.R405.ProjectiveBranchTotal": "overlay:e47b7ad9083d6ed2541cd1e8c70f61ff2465c7a2fb9063269fcaf34ccd06851a"
      },
      "source": "5f80280e66e74ab671d081c156be62aa4f7fb63eba933edf9d9f6aa15bc25c2c"
    }
  }
]
```
