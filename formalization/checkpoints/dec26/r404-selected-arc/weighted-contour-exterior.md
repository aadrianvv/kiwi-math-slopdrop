# Actual cut-and-glue for two-tip winding in a finite percolation board

Strict Lean 4.35.0 replay; no sorry, standard axioms only. Both wiring anchors admit a true interior ball even when the prescribed endpoint touches a corner. The differential signed scan in an arbitrary tip-free rectangle depends on endpoints alone; chart changes along a whole rectangular overlap are constants. A finite reversible network of actual open ports with no nonzero signed cycle has globally bounded sheet displacement, whereas repetitions of a true nonzero-winding walk are unbounded on that same sample. Conversely, sufficiently connected actual port legs can be sewed into a genuine signed closed walk, without any microscopic endpoint identification.

The complete imposed one-site outer collar around the original board is connected; its excursions have exactly one endpoint potential, even if an excursion circles the entire board any number of times. This is valid because BOTH terminals are inside the board. No open-arm probability is assigned to deterministic exterior pixels. These deterministic results do not assert all coloured ports are connected, do not assume stochastic independence, and do not by themselves establish convergence of the ranked programme.

## Exact checked sources
* `Dec26DeepTerminals.lean`: `b56c444eb219ad3f5d5c9c76f2599b52766f45f26e001226e1b12eeb6e29800b`.
* `Dec26RectangleScan.lean`: `3ccc5a9ea9a157d740214e7637b7db70b94528d83fcbc550780cef97c7ec0fbc`.
* `Dec26RectangleGauge.lean`: `0d07c54de6fd0e87ade46751a567b90593d4c63dcdd655927eaea334a5875ed1`.
* `Dec26WeightedSheet.lean`: `88ccf236df5a4cf89a25bd79df7f25bd1aeaef37160f2cea69e637251a2a804d`.
* `Dec26FiniteSheetPotential.lean`: `48cd890794ff9de5bb4e7aed55b3eb2abb24a77e75a711f777aac4ec01ca9137`.
* `Dec26SignedOrbit.lean`: `7951ad8bf4e42412a91fbda21d6be9fd2fc22ca9b9837e268e6509d4d981563e`.
* `Dec26ExteriorWiredGauge.lean`: `d53dd84e7454f9de3a282b573393fdded9e5a2ae4640a9bb8192f1a594862c0e`.
