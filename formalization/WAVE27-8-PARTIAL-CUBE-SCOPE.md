# Wave 27.8: a finite medico graph without K₂,₃ is a partial cube

The terminal theorem `KiwiLean.Wave27_8.partial_cube_embedding` answers the finite-graph
question in [Hellmuth–Thekkumpadan Puthiyaveedu (2023), Problem 2](https://arxiv.org/abs/2304.06453).
For a connected simple graph with a medico vertex (unique rooted median for every pair),
`NoK23` forbids two distinct vertices from having three distinct common neighbors.
The theorem gives an injective map to the Boolean cube, whose Mathlib Hamming
distance is the graph distance for every pair. The companion theorem preserves
the rank as the cardinality of each label. The embedding uses one ambient
coordinate per vertex, allowing unused coordinates; it does not assert minimal
cube dimension or formalize the separately withheld 2026 follow-up.

The proof constructs labels layer by layer. For vertices with multiple predecessors,
the union of two predecessor labels contains all remaining predecessor labels:
an outside coordinate would make three pairwise intersections equal, yielding a
forbidden common lower neighbor. Median uniqueness rules out a distance error
when all predecessor deletions occur in the other label. Neither theorem assumes
a certificate, bipartiteness, or an external comparison theorem.

Replay with `bash formalization/replays/check-wave27-8-partial-cube.sh`. Both printed
theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
