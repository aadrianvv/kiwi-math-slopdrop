import KiwiLean.S0047.FiniteFourPack

/-! Case selection for tall diagrams with short third column. -/
namespace KiwiLean.S0047.FiniteCore.Eight.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 1500000

theorem high {μ : YoungDiagram} (area : μ.card = 44) (height : 11 ≤ μ.colLen 0)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1)
    (cross : 18 ≤ rowPrefix μ 4) (first : μ.colLen 0+μ.colLen 1 ≤ 26)
    (close : μ.rowLen 1 ≤ μ.rowLen 2+3)
    (gap : μ.colLen 0+μ.colLen 1 ≤ 18 ∨ μ.colLen 2 ≤ 5) : Carve μ 4 := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ μ.rowLen 0)
  let l := (List.range k).map (fun i => μ.colLen (3+i))
  have cols : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::μ.colLen 2::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    rfl
  have H := μ.colLen_anti 0 1 (by decide)
  have I := μ.colLen_anti 1 2 (by decide)
  have D : 2 ≤ μ.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1))
  have bound : ∀ i ∈ l, i ≤ μ.colLen 2 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.colLen_anti _ _ (by omega)
  have orig : μ = columnShape (μ.colLen 0::μ.colLen 1::μ.colLen 2::l) := by
    rw [←cols,Shape.original_columns]
  have B : 3 ≤ μ.colLen 1 := by
    have := μ.rowLen_anti 2 3 (by decide)
    simp only [rowPrefix,sum_range_succ,sum_range_zero] at cross
    exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 2))
  have S := μ.transpose.sum_rowLens_eq_card
  rw [card_transpose,area,cols] at S
  simp only [List.sum_cons] at S
  rw [orig]
  by_cases large : 18 ≤ μ.colLen 0
  · refine tall_carve ?_ large (by omega) first ?_
    · simp only [List.sum_cons]
      omega
    simp only [List.forall_mem_cons]
    exact ⟨by omega,fun i hi=>by have := bound i hi;omega⟩
  by_cases mid : 12 ≤ μ.colLen 0
  · exact short_carve mid (by omega) B D (by omega) I bound first gap
  exact eleven_carve (by omega) B (by omega) D (by omega) (by omega) I bound

#print axioms high
end
end KiwiLean.S0047.FiniteCore.Eight.Four
