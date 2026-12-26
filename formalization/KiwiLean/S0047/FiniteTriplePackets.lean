import KiwiLean.S0047.FiniteUniversalPeel

/-! Any remaining packet whose largest repeated row accounts for at most
a third of the degree, up to rounding, supplies every three-row remainder.
A double occurrence on the complementary rows therefore survives. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def three (a b c : ℕ) := hAdd (rect 1 (a-b)) (hAdd (rect 2 (b-c)) (rect 3 c))

theorem three_row {a b c : ℕ} (h : b ≤ a) (k : c ≤ b) (i : ℕ) :
    (three a b c).rowLen i = if i=0 then a else if i=1 then b else if i=2 then c else 0 := by
  simp only [three,hAdd_row,rect_row]
  split_ifs <;> omega

theorem three_height (a b c : ℕ) : (three a b c).colLen 0 ≤ 3 := by
  by_contra! h
  have H := mem_iff_lt_rowLen.mp (show (3,0) ∈ three a b c from mem_iff_lt_colLen.mpr h)
  simp [three,hAdd_row,rect_row] at H

theorem three_rows {a b c : ℕ} (h : b ≤ a) (k : c ≤ b) (p : 0 < c) :
    (three a b c).rowLens = [a,b,c] := by
  have E : (three a b c).colLen 0 = 3 := by
    refine le_antisymm (three_height ..) ?_
    exact mem_iff_lt_colLen.mp (show (2,0) ∈ three a b c from mem_iff_lt_rowLen.mpr
      (by simpa [three_row h k] using p))
  unfold rowLens
  rw [E,show List.range 3 = [0,1,2] by decide]
  simp [three_row h k]

theorem three_ordinary (v : List ℕ) (positive : ∀ a ∈ v, 0 < a) (mass : 0 < v.sum)
    (bound : ∀ a ∈ v, 3*(a*v.count a) ≤ v.sum+1)
    {μ : YoungDiagram} (height : μ.colLen 0 ≤ 3) (size : μ.card = v.sum) :
    SomeSign (rowsShape v) μ := by
  let C := columnShape v
  let a := canonicalTableau C (columnShape_card v)
  let t := canonicalTableau μ size
  obtain ⟨θ,f,hθ,hf,hF⟩ := word_frequency_shape (columnLengthWord a) mass
  have cap (i : ℕ) : 3 * θ.rowLen i ≤ v.sum+1 := by
    by_cases small : i < θ.colLen 0
    · obtain ⟨k,hk⟩ := hF ⟨i,small⟩
      change θ.rowLen i = _ at hk
      rw [hk,column_frequency]
      let s := k.val+1
      have E : v.count s = C.transpose.rowLens.count s :=
        (columnShape_rows_permutation v positive).count_eq s
      change 3 * (s * C.transpose.rowLens.count s) ≤ _
      rw [←E]
      by_cases hv : s ∈ v
      · exact bound s hv
      · simp [List.count_eq_zero_of_not_mem hv]
    rw [rowLen_zero_of_height_le θ (by omega)]
    omega
  have hd : Dominates μ θ := by
    intro k
    by_cases high : 3 ≤ k
    · rw [rowPrefix_eq_card μ (by omega),size,←hθ]
      exact rowPrefix_le_card _ _
    have E := rowPrefix_eq_card μ height
    have H := μ.rowLen_anti 0 1 (by decide)
    have K := μ.rowLen_anti 1 2 (by decide)
    have A := cap 0
    have B := cap 1
    interval_cases k <;> simp only [rowPrefix,sum_range_succ,sum_range_zero] at E ⊢ <;> omega
  obtain ⟨p,hp⟩ := SomeSign.of_ordinary a t
    (kronecker_pos_of_column_content a t θ (size.trans hθ.symm) hd f hf)
  exact ⟨p,hp.source_transpose⟩

#print axioms three_ordinary
end
end KiwiLean.S0047.FiniteCore
