import KiwiLean.S0047.Finite26PhysicalBookSorted
import KiwiLean.S0047.Finite26PhysicalBookValid0
import KiwiLean.S0047.Finite26PhysicalBookValid12
import KiwiLean.S0047.Finite26PhysicalBookValid24

namespace KiwiLean.S0047.FiniteAtlas26.Physical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem first36 : (book.take 36).all validRecord = true := by
  have split : book.take 36 = ((book.drop 0).take 12) ++ ((book.drop 12).take 12) ++ ((book.drop 24).take 12) := by rfl
  simp only [split,List.all_append,validFrom0,validFrom12,validFrom24,Bool.and_true]

theorem checked_brief {k : ℕ} (h : k ≤ 36) : PhysicalList.Checked 26 NativeWeights.X (book.take k) := by
  apply PhysicalList.checked_of_sort
  · apply List.all_eq_true.mpr
    intro e he
    exact List.all_eq_true.mp first36 e ((List.take_sublist_take_left h).subset he)
  · rw [List.map_take]
    exact List.isChain_iff_pairwise.mpr (List.isChain_iff_pairwise.mp orderedRecords).take

#print axioms checked_brief

end
end KiwiLean.S0047.FiniteAtlas26.Physical
