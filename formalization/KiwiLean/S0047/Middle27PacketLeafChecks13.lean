import KiwiLean.S0047.Middle27PacketLeafData
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem signedLeaf5 : (physicalLeaf 5).Real := by
  change Occurs (rowsShape [5,1,1,1,1]) (columnShape [7,2]) true
  exact explicit_signed_atom (n:=9) [5,1,1,1,1] [7,2] [2,2,1,1,1,1,1] true (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem signedLeaf6 : (physicalLeaf 6).Real := by
  change Occurs (rowsShape [5,1,1,1,1]) (columnShape [7,2]) false
  exact explicit_signed_atom (n:=9) [5,1,1,1,1] [7,2] [2,2,1,1,1,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem signedLeaf22 : (physicalLeaf 22).Real := by
  change Occurs (rowsShape [3,3,2,1]) (columnShape [6,3]) false
  exact explicit_signed_atom (n:=9) [3,3,2,1] [6,3] [2,2,2,1,1,1] false (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms signedLeaf22

end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
