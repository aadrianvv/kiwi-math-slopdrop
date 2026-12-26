import KiwiLean.S0047.FinitePiece33Predicate
import KiwiLean.S0047.FinitePiece33Stock

/-! Interpret the finite cut tests and the interchange of capacity slots at degree 33. -/
namespace KiwiLean.S0047.FiniteCore.ThirtyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem clipped_eq (t r : ℕ) (l : List ℕ) :
    clipped t r l = ∑ j : Fin l.length, min t (l.get j - slimShort r j) := by
  induction l generalizing r with
  | nil => simp [clipped]
  | cons z zs ih =>
    change _ = ∑ j : Fin (zs.length+1), min t ((z::zs).get j-slimShort r j)
    rw [clipped,ih,Fin.sum_univ_succ]
    simp only [List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,slimShort,
      Fin.val_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> first | rfl | omega

theorem small_sound {x y : ℕ} {l : List ℕ} (h : small x y l = true) :
    Rank (table33.useAt x).ds 3 x y l := by
  rw [small,test,List.all_eq_true] at h
  intro t ht
  rw [←clipped_eq]
  exact of_decide_eq_true (h t ht)

theorem rotated {μ : YoungDiagram} (area : μ.card = 33) (height : 7 ≤ μ.colLen 0)
    (wide : 2 ≤ μ.rowLen 0) {y : ℕ} {l : List ℕ}
    (rows : μ.rowLens = μ.rowLen 0::y::l) (h : rotate (μ.rowLen 0) y l = true) :
    Both (finiteSource 23) μ := by
  obtain ⟨pair,split,P,Q,_⟩ := valid33
  have H : (table33.useAt (μ.rowLen 0)).Good table33.index := by
    unfold Scheme.useAt
    split <;> assumption
  have A : (table33.useAt (μ.rowLen 0)).upper.length < slimA (μ.rowLen 0) := by
    unfold Scheme.useAt slimA
    split <;> assumption
  cases l with
  | nil => contradiction
  | cons z zs =>
    have E : μ.rowLens.Perm (μ.rowLen 0::z::y::zs) := by
      rw [rows]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    apply Frame.reorder H area height E rfl wide A
    have eq : (table33.useAt (μ.rowLen 0)).extra.sum = 3 := by
      unfold Scheme.useAt
      split <;>rfl
    rw [eq]
    exact small_sound h

#print axioms rotated
end
end KiwiLean.S0047.FiniteCore.ThirtyThree
