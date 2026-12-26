import KiwiLean.S0047.FiniteNineThreeCarve

/-! Reducing the high case to an explicit marked band except when
the first columns already give large slot ranks. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 1500000

theorem high_three {μ : YoungDiagram} (area : μ.card = 51) (height : 10 ≤ μ.colLen 0)
    (wide : 6 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3)
    (cross : 21 ≤ rowPrefix μ 4) (lo : 22 ≤ rowPrefix μ 4 ∨ 5 ≤ μ.colLen 2)
    (first : μ.colLen 0 ≤ 18 ∨ μ.colLen 1 ≤ 12)
    (third : μ.colLen 2 ≤ 12) : Carve μ 3 := by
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
  have extra : 22 ≤ min 4 (μ.colLen 0)+(min 4 (μ.colLen 1)+space 4 (μ.colLen 2::l)) ∨
      5 ≤ μ.colLen 2 := by
    rcases lo with E|E
    · left
      rw [orig,rowsum_columns] at E
      exact E
    exact Or.inr E
  have S := μ.transpose.sum_rowLens_eq_card
  rw [card_transpose,area,cols] at S
  rw [orig,rowsum_columns] at cross
  change 21 ≤ min 4 (μ.colLen 0)+(min 4 (μ.colLen 1)+space 4 (μ.colLen 2::l)) at cross
  rw [orig]
  by_cases tall : 13 ≤ μ.colLen 0
  · apply tall_three_carve _ tall (by omega) first _ cross
    · simp only [List.sum_cons] at S ⊢
      omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    have := bound i hi
    omega
  by_cases B : 3 ≤ μ.colLen 1
  · refine short_three_carve height (by omega) B (by omega) D (by omega)
      I H ?_ bound ?_
    · simp only [List.sum_cons] at S
      omega
    rw [show space 4 (μ.colLen 2::l) = min 4 (μ.colLen 2)+space 4 l by rfl] at cross extra
    omega
  have b : μ.colLen 1 = 2 := by omega
  have A := corner_equality μ 1
  rw [b] at A
  simp only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose] at A
  have := μ.rowLen_anti 0 1 (by decide)
  have W : 18 ≤ rowPrefix μ 1 := by simp [rowPrefix];omega
  rw [orig,rowsum_columns,b] at W
  change 18 ≤ min 1 (μ.colLen 0)+(min 1 2+space 1 (μ.colLen 2::l)) at W
  rw [b]
  apply wide_three_carve height _ (by omega)
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · omega
  have := bound i hi
  omega

#print axioms high_three
end
end KiwiLean.S0047.FiniteCore.Nine
