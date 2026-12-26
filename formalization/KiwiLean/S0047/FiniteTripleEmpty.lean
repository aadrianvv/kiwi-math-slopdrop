import KiwiLean.S0047.FiniteTwistReorder

/-! An empty middle group can be inserted between the two occupied bands. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem nil_height : (columnShape []).colLen 0 = 0 := Nat.eq_zero_of_le_zero
  (bounded (s:=[]) (D:=0) (by simp))

theorem empty_mask (D : ℕ) : Masked (bottomLetters 0 D) (columnShape []) (columnShape []) true := by
  refine ⟨rfl,by rw [nil_height];omega,?_⟩
  intro n a t
  apply column_mask_content a t _ nil_height.le (columnShape []) rfl (fun _ => le_rfl) id
  intro j
  exact False.elim (Nat.not_lt_zero _ (j.isLt.trans_le nil_height.le))

theorem empty_load {w : ℕ} (V : ℕ → Fin w → ℕ) (o : ℕ) :
    layout (blockLoad V o 0) = columnShape [] := by
  apply eq_of_rows
  intro i
  simp [layout,blockLoad,columnShape_rowLen]

#print axioms empty_mask

end
end KiwiLean.S0047.FiniteCore.TripleCap
