import KiwiLean.S0047.EnlargedTenRowPacking

/-! A depth-three failure with second row shorter than six would put
at most one cell in the sixth column. The exact area identity at
column five then contradicts the three-column bound. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram

private theorem second_six {μ : YoungDiagram} {r : ℕ} (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (width : μ.rowLen 0 ≤ 18)
    (three : μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10) : 6 ≤ μ.rowLen 1 := by
  by_contra! h
  have C : μ.colLen 5 ≤ 1 := by
    by_contra! high
    have mem : (1,5) ∈ μ := mem_iff_lt_colLen.mpr high
    have := mem_iff_lt_rowLen.mp mem
    omega
  have P : rowPrefix μ (μ.colLen 5) ≤ μ.colLen 5*18 := by
    interval_cases e : μ.colLen 5 <;> simp [rowPrefix,width]
  have C₁ := μ.colLen_anti 0 1 (by decide)
  have C₂ := μ.colLen_anti 1 2 (by decide)
  have C₃ := μ.colLen_anti 2 3 (by decide)
  have C₄ := μ.colLen_anti 3 4 (by decide)
  have E := corner_equality μ 5
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose] at E
  unfold rowPrefix at P
  omega

def ShortCorner (μ : YoungDiagram) (r : ℕ) : Prop :=
  Corner μ r ∧
    ((19 ≤ rowPrefix μ 2 ∧ rowPrefix μ.transpose 5 ≤ 2*r+13 ∧
      4 ≤ μ.colLen 5 ∧ (rowPrefix μ 2 ≤ 23 → 7 ≤ μ.colLen 5)) ∨
     (rowPrefix μ 2 ≤ 18 ∧ 19 ≤ rowPrefix μ 3 ∧
      μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10 ∧ 8 ≤ μ.colLen 3 ∧ 6 ≤ μ.colLen 4 ∧
      7 ≤ μ.rowLen 1 ∧ μ.rowLen 1 ≤ 9 ∧ μ.rowLen 0 ≤ 11))

theorem rows_or_short {μ : YoungDiagram} {r : ℕ} (rp : 5 ≤ r) (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (R : Remainder μ r) : Rows μ r ∨ ShortCorner μ r := by
  obtain ⟨C,L|⟨low,high,three,A,B⟩|⟨X,Y,_⟩⟩ := R
  · exact Or.inr ⟨C,Or.inl L⟩
  · have S := second_six ru size C.1 three
    have W := μ.rowLen_anti 0 1 (by decide)
    have E : μ.rowLen 0+μ.rowLen 1 ≤ 18 := by
      simpa only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using low
    by_cases small : μ.rowLen 1 ≤ 6
    · exact Or.inl (six_rows rp ru size (by omega) (by omega) small)
    exact Or.inr ⟨C,Or.inr ⟨low,high,three,A,B,by omega,by omega,by omega⟩⟩
  · exact Or.inl (six_rows rp ru size (by omega) (by omega) (by omega))

#print axioms rows_or_short
end
end KiwiLean.S0047.TenWide
