import KiwiLean.S0047.Finite26PhysicalBook
import KiwiLean.S0047.Finite26PhysicalRecordData

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem recordBool_same (e : NativeSuffix.Entry) : validRecord (convert e) = RecordData.ok e := by
  unfold validRecord RecordData.ok
  apply decide_eq_decide.mpr
  rfl

theorem dataWindow (i k : ℕ) :
    ((book.drop i).take k).all validRecord = ((NativeSuffix.entries.drop i).take k).all RecordData.ok := by
  unfold book
  rw [←List.map_drop,←List.map_take,List.all_map]
  apply congrArg (fun f => ((NativeSuffix.entries.drop i).take k).all f)
  funext e
  exact recordBool_same e

#print axioms dataWindow

end
end KiwiLean.S0047.FiniteAtlas26.Physical
