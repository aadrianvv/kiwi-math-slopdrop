import KiwiLean.S0047.FinitePrefixBand

/-! A four-column upper band permits a staircase of area ten at the bottom.
The complementary columns [4,2,1] also admit a three-row compression. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape
  Finset Twist TripleCap
set_option maxHeartbeats 1500000

theorem short_four {c : List ℕ} (size : c.sum = 7) (low : ∀ i ∈ c, i ≤ 3)
    (wide : 4 ≤ (columnShape c).rowLen 0)
    (two : 6 ≤ (columnShape c).rowLen 0 + (columnShape c).rowLen 1) :
    Masked (bottomLetters 4 64) (columnShape [4,2,1]) (columnShape c) true := by
  let α := columnShape [4,2,1]
  let μ := columnShape c
  have ha : α.card = 7 := columnShape_card _
  have hμ : μ.card = 7 := (columnShape_card c).trans size
  have h₃ : μ.colLen 0 ≤ 3 := bounded low
  have h₄ : α.colLen 0 ≤ 4 := bounded (by decide)
  let a := canonicalTableau _ ha
  let t := canonicalTableau _ hμ
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_shape (columnLengthWord a) (by decide)
  have bound (j : ℕ) : θ.rowLen j ≤ 2 ∨ θ.rowLen j = 4 := by
    by_cases h : j < θ.colLen 0
    · obtain ⟨r,hr⟩ := hF ⟨j,h⟩
      change θ.rowLen j = _ at hr
      have s : α.transpose.rowLens = [4,2,1] := col_read (by decide) (by decide)
      rw [hr,column_frequency,s]
      have M : ∀ k ∈ List.range 4, (k+1)*[4,2,1].count (k+1) ≤ 2 ∨
          (k+1)*[4,2,1].count (k+1) = 4 := by decide
      exact M _ (List.mem_range.mpr (r.isLt.trans_le h₄))
    left
    rw [rowLen_zero_of_height_le θ (by omega)]
    decide
  have hd : Dominates μ θ := by
    intro k
    rcases k with _|k
    · simp [rowPrefix]
    rcases k with _|k
    · change rowPrefix θ 1 ≤ rowPrefix μ 1
      simp only [rowPrefix,sum_range_one]
      have := bound 0
      exact le_trans (by omega : θ.rowLen 0 ≤ 4) wide
    rcases k with _|k
    · change rowPrefix θ 2 ≤ rowPrefix μ 2
      have mass : rowPrefix θ 2 ≤ θ.card := rowPrefix_le_card _ _
      simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] at mass ⊢
      have := bound 0
      have := bound 1
      exact le_trans (by omega : θ.rowLen 0+θ.rowLen 1 ≤ 6) two
    rw [rowPrefix_eq_card μ (by omega),hμ,←hθ]
    exact rowPrefix_le_card _ _
  exact Masked.of_one a t (column_mask_content a t (h₄.trans (by decide)) h₄ θ
    (hμ.trans hθ.symm) hd f hf)

theorem stair4 : columnShape [4,3,2,1] = staircase 4 := by
  apply eq_of_rows
  intro i
  rw [columnShape_rowLen,staircase_rowLen]
  simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
  split_ifs <;>omega

theorem lower_four {u c s b v : List ℕ} (source : u.Perm (s++[4,3,2,1]))
    (target : c.Perm (b++v)) (size : v.sum = 10)
    (extra : LowerAt 4 s b) : LowerAt 4 u c := by
  obtain ⟨q,hq⟩ := extra
  have fit : (staircase 4).colLen 0 ≤ 64 := by rw [staircase_colLen]; decide
  have t : (columnShape v).card = (staircase 4).card := by
    rw [columnShape_card,size,staircase_card]
  obtain ⟨p,h⟩ := bottom_cyclic_some (by decide : 1 ≤ 4) le_rfl fit (canonicalTableau _ t)
  unfold LowerAt
  rw [Marked.perm_shape source,Marked.perm_shape target,rev_append,rev_append,stair4]
  obtain ⟨hl,_⟩ := hq.2
  exact ⟨_,h.horizontal hq (hAdd_bounded fit hl)⟩

#print axioms short_four
#print axioms lower_four
end
end KiwiLean.S0047.FiniteCore.Prefix
