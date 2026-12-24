# Partial Lean checkpoints: R404 and R412

Neither ranked statement is fully formalized. These files preserve individually checked modules and their supporting material without changing the project's completion badges. They are not an end-to-end cold replay of either ranked statement. The default umbrella is unchanged; replay individual modules rather than importing all experimental variants into one Lean environment.

## R404: near-critical cluster-size profile

* [Terminal records](KiwiLean/R404/TriangularTerminalRecords.lean) and [attachment bounds](KiwiLean/R404/TriangularTerminalAttachment.lean) support the reduction to wired laws. The attachment estimate still takes its named geometric and probability estimates as inputs.
* [Phase suppression](KiwiLean/R404/TriangularTerminalPhase.lean) bounds the original wired laws, and the [shield bridge walk](KiwiLean/R404/TriangularShieldBridgeWalk.lean) proves the deterministic corridor inclusion.
* The direct terminal shell estimate is not yet verified end to end. Sharp arm estimates and the scaling-law inputs needed for the unconditional ranked profile are not discharged by this checkpoint. The experimental optional provider overlays are not part of this snapshot.

## R412: fixed connected host graph embeddings

* [The scaled host reduction](KiwiLean/R412/ScaledUsed.lean) supplies a bounded finite drawn topology for a scaled host from the real optimization problem. [Subdivision flattening](KiwiLean/R412/Flatten.lean) relates the finite witness back to the original admissibility model.
* [The rational LP rows](KiwiLean/R412/RationalRows.lean) explicitly enumerate the exact sparse matrix. [Approximation and retry bounds](KiwiLean/R412/GuessApproximation.lean) are conditional on coverage of the scaled guesses. [Geometry indices](KiwiLean/R412/GeometryIndices.lean) preserve the finite intrinsic host under numbering.
* The executable search is not yet verified to emit a sufficient set of candidates; the complete solver and bit-time bound remain open. Some alternative proof modules use overlapping declarations and should be replayed separately.
