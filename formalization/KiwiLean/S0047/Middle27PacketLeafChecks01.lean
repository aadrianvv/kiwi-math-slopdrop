import KiwiLean.S0047.Middle27PacketLeafData
import KiwiLean.S0047.Middle27SignedDiagonalTest
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem signedLeaf1 : (physicalLeaf 1).Real := by
  change Occurs (rowsShape [4,1,1,1]) (columnShape [7]) false
  exact actual_column_sign [4,1,1,1] 7 1 false (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf35 : (physicalLeaf 35).Real := by
  change Occurs (rowsShape [3,3,2]) (columnShape [8]) false
  exact actual_column_sign [3,3,2] 8 2 false (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf36 : (physicalLeaf 36).Real := by
  change Occurs (rowsShape [4,2,1,1]) (columnShape [8]) false
  exact actual_column_sign [4,2,1,1] 8 2 false (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf33 : (physicalLeaf 33).Real := by
  change Occurs (rowsShape [3,3,3]) (columnShape [9]) false
  exact actual_column_sign [3,3,3] 9 3 false (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf49 : (physicalLeaf 49).Real := by
  change Occurs (rowsShape [5,1,1,1,1]) (columnShape [9]) true
  exact actual_column_sign [5,1,1,1,1] 9 1 true (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms signedLeaf49

end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
