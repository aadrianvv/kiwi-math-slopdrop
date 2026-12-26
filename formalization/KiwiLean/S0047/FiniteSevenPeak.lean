import KiwiLean.S0047.FiniteSevenPredicate

namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Shape
set_option maxHeartbeats 500000

theorem profile_eq {l : List ℕ} {h : ℕ} (H : Peak l h) :
    (columnShape l).rowLens = profile l h := by
  have criterion (i : ℕ) : i < (columnShape l).colLen 0 ↔ 0 < see l i := by
    rw [←mem_iff_lt_colLen,mem_iff_lt_rowLen,columnShape_rowLen]
    rfl
  have A : (columnShape l).colLen 0 = h := by
    apply Nat.le_antisymm
    · have E : see l h = 0 := by
        apply List.countP_eq_zero.mpr
        intro j hj
        simp [H.2 j hj]
      exact Nat.le_of_not_gt (fun U => (Nat.ne_of_gt ((criterion _).mp U)) E)
    apply Nat.le_of_not_gt
    intro lt
    have B : see l ((columnShape l).colLen 0) = 0 :=
      Nat.eq_zero_of_not_pos (fun U=>Nat.lt_irrefl _ ((criterion _).mpr U))
    have C := List.countP_eq_zero.mp B h H.1
    simp [lt] at C
  have S : (columnShape l).rowLen = see l := funext (fun i=>columnShape_rowLen ..)
  unfold YoungDiagram.rowLens profile
  rw [A,S]

#print axioms profile_eq
end
end KiwiLean.S0047.FiniteCore.Seven
