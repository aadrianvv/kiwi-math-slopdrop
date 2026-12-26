import KiwiLean.S0047.Middle27PacketLeafData
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem signedLeaf0 : (physicalLeaf 0).Real := by
  change Occurs (rowsShape [4,2,2,2,1,1]) (columnShape [6,6]) true
  exact explicit_signed_atom (n:=12) [4,2,2,2,1,1] [6,6] [2,2,2,2,2,2] true (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms signedLeaf0

end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket.Live27
