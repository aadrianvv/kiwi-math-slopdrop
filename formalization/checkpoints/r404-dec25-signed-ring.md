# R404: signed macroscopic ring comparison

Base: `514ca2d7a8be946620710434503a9a5959f55428`. Separate development branch; no full badge.

Strict native compilation (Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; warnings and `sorry` rejected); the five printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

- `RingAngularWitness`: one near-minimizing marked object at a fixed source scale tests **all** lower coefficients above the floor, without a shape-space minimum. For unconditioned masses, mark a configuration + if the annulus and switch occur, − if the annulus but not the switch occurs, 0 otherwise. One-sided comparison of + and − probabilities bounds the difference of the two conditional switch probabilities by the error divided by the target arm probability. There is **no** equality or convergence assumption on annular probabilities.
- `RingAngularMesh`: uses this witness to move the far-mesh quantifier **inside** the individual-source-domain test; no uniformity of the far-mesh cutoff over all source quadrilaterals. Does not assert or assume independent colors for the two events.
- `RingAngularLimit`: a fresh outer macroscopic radius may be chosen at **each** requested multiplicative accuracy; a common radius across all accuracies is unnecessary.

These are comparison lemmas, not the physical lattice coupling or a proof of the last negative snapshot. Source-native SHA-256: `f7abdd5cec57bd6e1810c497c4e5b3ebe75361dabe5ee328de08234dd8efb4cf`, `b00bdd5cf4a10e578665479111d4dd9151fc20de55bad7aaef305e09975c297c`, `8c18579592c9419163255f8406c6e6cb0ede7306a14dc2723b8a60c118ea72f4`. No external Lean sources are vendored.
