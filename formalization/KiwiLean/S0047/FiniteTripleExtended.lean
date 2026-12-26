import KiwiLean.S0047.FiniteTripleDouble

/-! An extra singleton extends the double staircase to degree 35. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem lower_extended {c b v : List ℕ}
    (target : c.Perm ((b++v)++[1])) (left : b.sum = 6) (right : v.sum = 6) :
    Lower [3,3,2,2,1,1,1] c := by
  obtain ⟨_,h⟩ := lower_double (List.Perm.refl _) left right
  have one : Masked (bottomLetters 3 64) (columnShape [1]) (columnShape [1]) true := by
    apply compressed_short (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [columnShape_rowLen]
    decide
  unfold Lower
  change ∃ p, Masked (bottomLetters 3 64) (columnShape ([3,3,2,2,1,1]++[1])) (columnShape c) p
  rw [Marked.perm_shape target,rev_append,rev_append]
  exact ⟨_,one.horizontal h (hAdd_bounded (bounded (by decide)) (bounded (by decide)))⟩

#print axioms lower_extended

end
end KiwiLean.S0047.FiniteCore.TripleCap
