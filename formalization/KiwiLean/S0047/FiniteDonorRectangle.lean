import KiwiLean.S0047.FiniteDonorShift
import KiwiLean.S0047.TwoRowFiniteInputs
import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.CompactSmallCharSound

/-! Arithmetic certificates for moving a rectangle from an arbitrary
target gap. A witness has two source packets and independent signs. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

def RectRank (u : List ℕ) (h b : ℕ) (q : Bool) : Prop :=
  u.SortedGE ∧ (∀ x ∈ u, 0 < x) ∧ h*b=u.sum ∧ 0 < b ∧ u.sum ≤ 10 ∧
    0 < quickRowNumerator u.sum tenChar u (List.replicate h b) q

instance (u : List ℕ) (h b : ℕ) (q : Bool) : Decidable (RectRank u h b q) := by
  unfold RectRank
  infer_instance

theorem single_rectangle {u : List ℕ} {h b : ℕ} {q : Bool} (A : RectRank u h b q) :
    SomeSign (rowsShape u) (rect h b) := by
  obtain ⟨sort,pos,size,hb,small,check⟩ := A
  let α := ofRowLens u sort
  have E : α.rowLens = u := rowLens_ofRowLens_eq_self pos
  have S : rowsShape u = α := by rw [←E,rowsShape_rowLens]
  have C : α.card = u.sum := by rw [←sum_rowLens_eq_card,E]
  have T : (rect h b).card = u.sum := by rw [rect_card,size]
  let r := canonicalTableau _ C
  let t := canonicalTableau _ T
  have ev : RowEvaluatorCorrect 10 tenChar := compactChar_correct 0
  rw [S]
  refine ⟨q,?_⟩
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q tenChar (ev.genuine small r) (ev.genuine small t)
  rw [E,rect_rows h b hb,←quickRowNumerator_eq]
  exact check

structure RectangleWitness where
  target : Fin 55
  donor : Fin 55
  height : ℕ
  left : List ℕ
  right : List ℕ
  mid : List ℕ
  a : ℕ
  b : ℕ
  p : Bool
  q : Bool

namespace RectangleWitness
def Valid (w : RectangleWitness) : Prop :=
  5 ≤ w.donor.val ∧ w.donor.val < w.target.val ∧ Active w.donor ∧
  ConjugateTable (finiteSourceRows w.donor++w.left) w.mid ∧
  (w.mid++w.right).Perm (finiteSourceRows w.target) ∧
  RectRank w.left w.height w.a w.p ∧ RectRank w.right w.height w.b w.q

instance (w : RectangleWitness) : Decidable w.Valid := by
  unfold Valid
  infer_instance

def Fits (w : RectangleWitness) (μ : YoungDiagram) : Prop :=
  let b := w.a+w.b
  μ.rowLen w.height+b ≤ μ.rowLen (w.height-1) ∧ b+2 ≤ μ.rowLen 0 ∧
  (b < μ.rowLen 2 ∨ b+3 ≤ μ.rowLen 1 ∨ (w.height ≤ 2 ∧ 0 < μ.rowLen 2))

theorem hasShift {w : RectangleWitness} (hw : w.Valid) {μ : YoungDiagram} (fit : w.Fits μ) :
    HasShift w.target μ := by
  obtain ⟨lo,hi,active,turn,perm,C,D⟩ := hw
  refine ⟨w.donor,rect w.height (w.a+w.b),lo,hi,active,?_,?_⟩
  · refine ⟨w.left,w.right,w.mid,_,_,turn,perm,single_rectangle C,single_rectangle D,?_⟩
    apply eq_of_rows
    intro i
    simp only [hAdd_row,rect_row]
    split <;> omega
  obtain ⟨gap,width,tail⟩ := fit
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have H := μ.rowLen_anti i (i+1) (by omega)
    rw [rect_col] at hi
    rw [rect_row,rect_row]
    by_cases h : i+1 = w.height
    · rw [←h,Nat.add_sub_cancel] at gap
      rw [←h]
      split_ifs <;> omega
    split_ifs <;> omega
  · rw [rect_row]
    split <;> omega
  rw [rect_row,rect_row]
  split_ifs <;> omega

end RectangleWitness
#print axioms RectangleWitness.hasShift
end
end KiwiLean.S0047.FiniteCore
