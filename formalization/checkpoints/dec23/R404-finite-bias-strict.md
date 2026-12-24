# R404 finite-product subwindow: strict checkpoint

Partial, no badge. Native Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Every module compiled using `lean -j1 -DwarningAsError=true --error=hasSorry`. For each physical finite-coordinate event, the exact Bernoulli reflected-mass product is bounded below by the fair mass squared times `(4p(1−p))^N`. The finite-support and bias estimates refer to the real, infinite product measure, not a surrogate model. These estimates do not establish RSW, the ranked 3/4 window or a full Stauffer profile.

| Module | Source SHA-256 | Native olean SHA-256 |
|---|---|---|
| `KiwiLean.R404.Dec23FiniteBias` | `d0cd2aa318c00541baa28c55bd5970e8467a0c79bbeab2725a59bd61a63d0619` | `76ea062c665edaed6a2c8ee1582c629646cc430e8f711e1215dbe23016ea672c` |
| `KiwiLean.R404.Dec23CylinderBias` | `a36f8e1ecd482127c9a03cb019045c7096ba10dff57314ceee59f33644c2ce91` | `2ec549f77db62b75019c6e598a5746acf0c807260892bc42ad128280fb034e3c` |

```text
'KiwiLean.R404.FiniteBias.finite_event_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.FiniteBias.window_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RecordCross.cylinder_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RecordCross.cylinder_lower_of_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.RecordCross.square_area_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```
