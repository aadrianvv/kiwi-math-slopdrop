# Isolated-corner skew characters and Frobenius reciprocity

For each geometrically isolated new box the actual skew Specht character is the sum, over fixed slots, of the old skew character evaluated at the cocycle permutation. Averaging over the group gives an unconditional identity of Hom-space dimensions into every finite-dimensional complex target: restricting the target to the subgroup fixing the new slot recovers the old multiplicity. This is a result about the genuine skew modules, not an assumed branching equation.

As a consequence the Young-graph recursion for the skew multiplicity vectors follows from the ordinary one-box restriction rule for irreducibles (`OneBoxIrreps`). That last rule is a hypothesis in the endpoint of this checkpoint. The full critical hook still also needs ordinary restriction/Pieri input; neither the signed staircase bases nor the enlarged statement acquire a badge from this checkpoint.

Strict replay: Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the actual reciprocity and conditional multiplicity endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. The source/object/dependency receipt includes 83/83 exact modules, SHA-256 `4ad2ae7c012cb721c56857b5fa38295a31c624db5efd9306b93efeddd1bf54a9`.
