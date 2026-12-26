import KiwiLean.S0047.FiniteTripleEmpty

/-! Compressed two-row constituents from the source column frequencies, allowing a second reserved row of length two. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


theorem compressed_short {s c : List ℕ}
    (ord : s.SortedGE) (pos : ∀ i ∈ s, 0 < i)
    (low : ∀ i ∈ s, i ≤ 3) (le : ∀ i ∈ c, i ≤ 2) (sz : s.sum = c.sum)
    (sp : 0 < s.sum) (mass : ∀ k ∈ List.range 3, (k+1)*s.count (k+1) ≤ (columnShape c).rowLen 0) :
    Masked (bottomLetters 3 64) (columnShape s) (columnShape c) true := by
  let α := columnShape s
  let μ := columnShape c
  have ha : α.card = s.sum := columnShape_card _
  have hμ : μ.card = s.sum := (columnShape_card c).trans sz.symm
  have h₂ : μ.colLen 0 ≤ 2 := bounded le
  have h₃ : α.colLen 0 ≤ 3 := bounded low
  let a := canonicalTableau _ ha
  let t := canonicalTableau _ hμ
  have hb (k : Fin (α.colLen 0)) : (k.val+1)*α.transpose.rowLens.count (k.val+1) ≤ μ.rowLen 0 := by
    rw [show α.transpose.rowLens = s from col_read ord pos]
    exact mass _ (List.mem_range.mpr (k.isLt.trans_le h₃))
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_shape (columnLengthWord a) sp
  have hd : Dominates μ θ := by
    intro k; rcases k with _|k
    · simp [rowPrefix]
    rcases k with _|k
    · change rowPrefix θ 1 ≤ rowPrefix μ 1
      simp only [rowPrefix,Finset.sum_range_one]
      by_cases hp : 0<θ.colLen 0
      · obtain ⟨r,hr⟩ := hF ⟨0,hp⟩
        change θ.rowLen 0=_ at hr
        rw [hr,column_frequency]; exact hb r
      · rw [rowLen_zero_of_height_le θ (by omega)]; omega
    · rw [rowPrefix_eq_card μ (by omega),hμ,←hθ]
      exact rowPrefix_le_card _ _
  exact Masked.of_one a t (column_mask_content a t (h₃.trans (by decide)) h₃ θ
    (hμ.trans hθ.symm) hd f hf)

theorem stair3 : columnShape [3,2,1] = staircase 3 := by
  apply eq_of_rows
  intro i
  rw [columnShape_rowLen,staircase_rowLen]
  simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
  split_ifs <;>omega

end
end KiwiLean.S0047.FiniteCore.TripleCap
