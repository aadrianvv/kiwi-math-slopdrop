import KiwiLean.S0047.Middle27PacketLeafData
import KiwiLean.S0047.Middle27SignedDiagonalTest
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem signedLeaf13 : (physicalLeaf 13).Real := by
  change Occurs (rowsShape [1]) (columnShape [1]) true
  exact actual_column_sign [1] 1 1 true (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf21 : (physicalLeaf 21).Real := by
  change Occurs (rowsShape [2,1]) (columnShape [3]) false
  exact actual_column_sign [2,1] 3 1 false (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf16 : (physicalLeaf 16).Real := by
  change Occurs (rowsShape [2,2]) (columnShape [4]) false
  exact actual_column_sign [2,2] 4 2 false (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf7 : (physicalLeaf 7).Real := by
  change Occurs (rowsShape [3,1,1]) (columnShape [5]) true
  exact actual_column_sign [3,1,1] 5 1 true (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

theorem signedLeaf4 : (physicalLeaf 4).Real := by
  change Occurs (rowsShape [3,2,1]) (columnShape [6]) true
  exact actual_column_sign [3,2,1] 6 2 true (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

#print axioms signedLeaf4

end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
