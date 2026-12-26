import KiwiLean.S0047.Middle27PacketLeafChecks00
import KiwiLean.S0047.Middle27PacketLeafChecks01
import KiwiLean.S0047.Middle27PacketLeafChecks13
import KiwiLean.S0047.Middle27PacketLeafChecks18
import KiwiLean.S0047.Middle27PacketLeafChecks20
import KiwiLean.S0047.Middle27PacketLeafData
import KiwiLean.S0047.Middle27SignedCellVerifier
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27.Pilot
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
private theorem leaf0 : (physicalLeaf 0).Real := signedLeaf0

private theorem leaf1 : (physicalLeaf 1).Real := signedLeaf1

private theorem leaf2 : (physicalLeaf 2).Real := signedLeaf2

private theorem leaf3 : (physicalLeaf 3).Real := signedLeaf3

private theorem leaf4 : (physicalLeaf 4).Real := signedLeaf4

private theorem leaf5 : (physicalLeaf 5).Real := signedLeaf5

private theorem leaf6 : (physicalLeaf 6).Real := signedLeaf6

private def pilotStore : Array Cell := #[
(⟨[4,2,2,2,1,1],[6,6],true⟩,.leaf 0),
(⟨[4,1,1,1],[7],false⟩,.leaf 1),
(⟨[4,2,1,1],[7,1],false⟩,.leaf 2),
(⟨[4,4,2,1,1,1,1,1],[7,7,1],true⟩,.join ⟨1,2,[4,1,1,1],[4,2,1,1]⟩),
(⟨[8,6,4,3,2,2,1,1],[7,7,6,6,1],true⟩,.join ⟨0,3,[6,4,1,1],[8,3,2,2]⟩),
(⟨[4,2,1,1],[7,1],true⟩,.leaf 3),
(⟨[4,4,2,1,1,1,1,1],[7,7,1],false⟩,.join ⟨1,5,[4,1,1,1],[4,2,1,1]⟩),
(⟨[8,6,4,3,2,2,1,1],[7,7,6,6,1],false⟩,.join ⟨0,6,[6,4,1,1],[8,3,2,2]⟩),
(⟨[3,2,1],[6],true⟩,.leaf 4),
(⟨[3,3,2,2,1,1],[6,6],true⟩,.join ⟨8,8,[3,2,1],[3,2,1]⟩),
(⟨[5,1,1,1,1],[7,2],true⟩,.leaf 5),
(⟨[5,3,2,1,1,1,1,1],[7,6,2],true⟩,.join ⟨8,10,[3,2,1],[5,1,1,1,1]⟩),
(⟨[8,6,4,3,2,2,1,1],[7,6,6,6,2],true⟩,.join ⟨9,11,[6,4,2],[8,3,2,1,1]⟩),
(⟨[5,1,1,1,1],[7,2],false⟩,.leaf 6),
(⟨[5,3,2,1,1,1,1,1],[7,6,2],false⟩,.join ⟨8,13,[3,2,1],[5,1,1,1,1]⟩),
(⟨[8,6,4,3,2,2,1,1],[7,6,6,6,2],false⟩,.join ⟨9,14,[6,4,2],[8,3,2,1,1]⟩)
]
private def T (i : ℕ) : Cell := pilotStore[i]!
private theorem signed_nodes (i : ℕ) (bound : i<16) : (T i).1.Real := by
  apply cells_sound (M:=7) T physicalLeaf ?_ ?_ i bound
  · intro j hj
    interval_cases j <;> first | exact leaf0 | exact leaf1 | exact leaf2 | exact leaf3 | exact leaf4 | exact leaf5 | exact leaf6
  · exact blocks_cover (W:=16) (N:=16) (B:=1) (by decide) (by decide) (validCell T physicalLeaf 7) (by decide +kernel)

theorem original_target_1 : Both (finiteSource 17) (columnShape [7,7,6,6,1]) := by
  rw [←source_as_rows 17]
  intro q
  cases q with
  | false => exact signed_nodes 7 (by decide)
  | true => exact signed_nodes 4 (by decide)

#print axioms original_target_1
theorem original_target_2 : Both (finiteSource 17) (columnShape [7,6,6,6,2]) := by
  rw [←source_as_rows 17]
  intro q
  cases q with
  | false => exact signed_nodes 15 (by decide)
  | true => exact signed_nodes 12 (by decide)

#print axioms original_target_2
end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27.Pilot
