Strict replay standard three axioms only: compact surjective uniformly equicontinuous iterates force injectivity (2.71s); actual positive-time heat lies in resolvent range, true weak Euler equation (4.25s). Partial #29/#15 only.

```json
[
  {
    "path": "formalization/KiwiLean/R405/CompactEquicontinuousIterates.lean",
    "receipt": {
      "imports": {
        "Mathlib.Logic.Function.Iterate": "external",
        "Mathlib.Tactic.Linarith": "external",
        "Mathlib.Topology.MetricSpace.Lipschitz": "external",
        "Mathlib.Topology.MetricSpace.Sequences": "external"
      },
      "source": "dcf72ebf095a1ad23e2c67557ac73da892e4f9f4662e26d37b2ba5183be0db55"
    }
  },
  {
    "path": "formalization/KiwiLean/S0003/ResolventHeatRange.lean",
    "receipt": {
      "imports": {
        "KiwiLean.S0003.ResolventHeatDerivative": "overlay:78c07bd39ed38f7b92618f952f85683ac9300a9433d14eb4b0f5a9ce3a2da605"
      },
      "source": "ccda8a0299d902484b5ed204b382eef94aee3cb877c64fcd60b547d5499347a3"
    }
  }
]
```
