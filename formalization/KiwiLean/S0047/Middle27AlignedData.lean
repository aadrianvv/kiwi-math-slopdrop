import KiwiLean.S0047.Middle27CertifiedInventory
import KiwiLean.S0047.Middle27RecordMatch
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
abbrev CertificateBand := ℕ × ℕ × List Hint
def widthKey (b : CertificateBand) := (b.1,b.2.1)
def rowTail (b : CertificateBand) := suffixes 27 b.1 b.2.1
def literalBands : List CertificateBand := [(2,1,band201),(2,2,band202),(3,1,band301),(3,2,band302),(3,3,band303),(4,1,band401),(4,2,band402),(4,3,band403),(4,4,band404),(5,1,band501),(5,2,band502),(5,3,band503),(5,4,band504),(5,5,band505),(6,3,band603),(6,4,band604),(6,5,band605),(6,6,band606),(7,4,band704),(7,5,band705),(7,6,band706),(7,7,band707),(8,5,band805),(8,6,band806),(8,7,band807),(8,8,band808),(9,6,band906),(9,7,band907),(9,8,band908),(9,9,band909),(10,7,band1007),(10,8,band1008),(10,9,band1009),(10,10,band1010),(11,8,band1108),(11,9,band1109),(11,10,band1110),(11,11,band1111),(12,9,band1209),(12,10,band1210),(12,11,band1211),(12,12,band1212)]
theorem rowTail_nodup (b : CertificateBand) : (rowTail b).Nodup := by
  unfold rowTail suffixes
  rw [quickPartitionRows_eq]
  exact (partitionRows_nodup _ _).filter _

def NoUnused (b : CertificateBand) : Prop := (rowTail b).length = b.2.2.length ∧ (rowTail b).Nodup
instance (b : CertificateBand) : Decidable (NoUnused b) := by unfold NoUnused; infer_instance

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
