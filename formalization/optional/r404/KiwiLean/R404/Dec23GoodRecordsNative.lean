import KiwiLean.R404.Dec23GoodRecordsFromDisk
import KiwiLean.R398.SharpOneArm

/-! Native optional R398 one-arm theorem discharges the sole disk premise.
Source checkpoint only until strictly replayed on the complete pinned optional closure. -/
namespace KiwiLean.R404.Triangular.RecordCross
open KiwiLean.R398.Arm
theorem critical_good_records : CriticalGoodRecordEstimate := by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩ := KiwiLean.R398.sharpOneArm
  exact critical_good_records_from_disk hc (one.limit (lt_min hη zero_lt_one))
#print axioms critical_good_records
end KiwiLean.R404.Triangular.RecordCross
