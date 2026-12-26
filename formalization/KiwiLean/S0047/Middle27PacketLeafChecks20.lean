import KiwiLean.S0047.Middle27CompactAtoms00
import KiwiLean.S0047.Middle27CompactAtoms05
import KiwiLean.S0047.Middle27PacketLeafData
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem signedLeaf54 : (physicalLeaf 54).Real := by
  change Occurs (rowsShape [3,2,1]) (columnShape [5,1]) false
  exact orient_occurs (u:=[3,2,1]) (by decide +kernel) (Pieces.TwentySeven.part321y51 false)

theorem signedLeaf19 : (physicalLeaf 19).Real := by
  change Occurs (rowsShape [3,2,1,1]) (columnShape [5,2]) false
  exact orient_occurs (u:=[4,2,1]) (by decide +kernel) (Pieces.TwentySeven.part421y52 false)

theorem signedLeaf20 : (physicalLeaf 20).Real := by
  change Occurs (rowsShape [3,2,1,1]) (columnShape [5,2]) true
  exact orient_occurs (u:=[4,2,1]) (by decide +kernel) (Pieces.TwentySeven.part421y52 true)

theorem signedLeaf2 : (physicalLeaf 2).Real := by
  change Occurs (rowsShape [4,2,1,1]) (columnShape [7,1]) false
  exact orient_occurs (u:=[4,2,1,1]) (by decide +kernel) (Pieces.TwentySeven.part4211y71 false)

theorem signedLeaf3 : (physicalLeaf 3).Real := by
  change Occurs (rowsShape [4,2,1,1]) (columnShape [7,1]) true
  exact orient_occurs (u:=[4,2,1,1]) (by decide +kernel) (Pieces.TwentySeven.part4211y71 true)

#print axioms signedLeaf3

end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
