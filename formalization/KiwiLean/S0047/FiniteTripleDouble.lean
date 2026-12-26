import KiwiLean.S0047.FiniteTripleSlots

/-! Two independent staircases supply the lower columns in degrees 33 and 35. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem lower_double {c b v : List ℕ}
    (target : c.Perm (b++v)) (left : b.sum = 6) (right : v.sum = 6) :
    Lower [3,3,2,2,1,1] c := by
  have fit : (staircase 3).colLen 0 ≤ 64 := by rw [staircase_colLen]; decide
  have both (u : List ℕ) (size : u.sum = 6) :
      ∃ p, Masked (bottomLetters 3 64) (staircase 3) (columnShape u) p := by
    have t : (columnShape u).card = (staircase 3).card := by
      rw [columnShape_card,size,staircase_card]
    exact bottom_cyclic_some (by decide : 1 ≤ 3) le_rfl fit (canonicalTableau _ t)
  obtain ⟨_,hb⟩ := both b left
  obtain ⟨_,hv⟩ := both v right
  have source : [3,3,2,2,1,1].Perm ([3,2,1]++[3,2,1] : List ℕ) := by decide
  unfold Lower
  rw [Marked.perm_shape source,Marked.perm_shape target,rev_append,rev_append,stair3]
  exact ⟨_,hv.horizontal hb (hAdd_bounded fit fit)⟩

theorem upper_separate {h : ℕ} (ge : 8 ≤ h) (le : h ≤ 64) :
    Packet 64 4 h [h,7,5] [h,7,5] := by
  have P := (rectangle (D:=64) (h:=h) (b:=1) (by omega) le).stack
    ((rectangle (D:=64) (h:=7) (b:=1) (by decide) (by decide)).stack
     (rectangle (D:=64) (h:=5) (b:=1) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by omega) (by omega) (by omega)
  simpa using P

#print axioms lower_double

end
end KiwiLean.S0047.FiniteCore.TripleCap
