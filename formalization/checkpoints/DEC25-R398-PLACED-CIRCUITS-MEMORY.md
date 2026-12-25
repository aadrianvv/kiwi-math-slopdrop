# Centered critical annular circuits under a bounded native compiler

The published declarations `centeredTrialSuccess`, `AnnularSearchRSW.centered_lower` and `critical_centered_annularSearch` keep the same names, signatures, proofs and hypotheses. Their previous combined elaboration in `PlacedCircuits` hit the workspace memory limit. Separating the measure-preserving translation from the uniform RSW supplier allows both to be checked at the regular limit. `PlacedCircuits` preserves its two historical imports and reexports the new consumer. This is a compilation fix, not a new percolation theorem.

Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Both mathematical endpoints printed only `propext`, `Classical.choice`, `Quot.sound`. Exact ordinary compilation times were 3.32 s for the translation, 4.55 s for the uniform supplier and 3.32 s for the public entry point.

|Module|SHA-256 source|SHA-256 object|
|---|---|---|
|Dec25CenteredMove|a763b12645654ed201c8fbefd1446b5ab09289fd1c577fe02462e747b05c3054|070bcd91443df706308edc5d8c913d5c117b01e739bf3d3a6d2572edeb52f89d|
|Dec25CenteredStrip|d78f26bf1aa7248172a6f5a15b3e388df15d756025cbc90d1daa3589d5d921a3|ef6e368c0dd26a1d9e253fe567960ce98bd5ea18f723672da9b4e4466e055b87|
|PlacedCircuits|e0be2325fc702460f284b84215282205fbfd273be90e650b26decdede3d95736|a1e1e376d966df7dc8568d91a69aec858e15554b9d4ed4d9b531780cb5ded712|
