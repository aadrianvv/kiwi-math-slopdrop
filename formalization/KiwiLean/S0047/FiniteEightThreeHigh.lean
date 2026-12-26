import KiwiLean.S0047.FiniteEightThreeCarve

/-! Reducing the high case to an explicit marked band except when
the first columns already give large slot ranks. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 1500000

theorem high_three {μ : YoungDiagram} (area : μ.card = 42) (height : 10 ≤ μ.colLen 0)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3)
    (cross : 20 ≤ rowPrefix μ 4) (first : μ.colLen 0+μ.colLen 1 ≤ 27)
    (third : μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 30) : Carve μ 3 ∨ SixCarve μ 3 := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ μ.rowLen 0)
  let l := (List.range k).map (fun i => μ.colLen (3+i))
  have cols : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::μ.colLen 2::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    rfl
  have H := μ.colLen_anti 0 1 (by decide)
  have I := μ.colLen_anti 1 2 (by decide)
  have thick : 3 ≤ μ.rowLen 1 := by
    by_contra! h
    have := μ.rowLen_anti 1 2 (by decide)
    have := μ.rowLen_anti 1 3 (by decide)
    simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] at cross
    omega
  have D : 2 ≤ μ.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1))
  have bound : ∀ i ∈ l, i ≤ μ.colLen 2 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.colLen_anti _ _ (by omega)
  have orig : μ = columnShape (μ.colLen 0::μ.colLen 1::μ.colLen 2::l) := by
    rw [←cols,Shape.original_columns]
  rw [orig,rowsum_columns] at cross
  change 20 ≤ min 4 (μ.colLen 0)+(min 4 (μ.colLen 1)+space 4 (μ.colLen 2::l)) at cross
  rw [orig]
  have S := μ.transpose.sum_rowLens_eq_card
  rw [card_transpose,area,cols] at S
  simp only [List.sum_cons] at S
  by_cases cube : 10 ≤ μ.colLen 2
  · have E : μ.colLen 0 = 10 := by omega
    have F : μ.colLen 1 = 10 := by omega
    have G : μ.colLen 2 = 10 := by omega
    rw [E,F,G]
    rw [show space 4 (μ.colLen 2::l) = min 4 (μ.colLen 2)+space 4 l by rfl] at cross
    exact Or.inr (cube_three_carve (by omega) (by omega))
  left
  by_cases tall : 10 ≤ μ.colLen 1
  · rw [perm_shape (List.Perm.swap (μ.colLen 1) (μ.colLen 0) (μ.colLen 2::l))]
    rw [show space 4 (μ.colLen 2::l) = min 4 (μ.colLen 2)+space 4 l by rfl] at cross
    exact short_three_carve tall (by omega) (by omega) D (by omega) (by omega)
      (by omega) bound (by omega)
  by_cases big : 13 ≤ μ.colLen 0
  · apply tall_three_carve _ big (by omega) (Or.inr (by omega)) _ cross
    · rw [List.sum_cons]
      omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    have := bound i hi
    omega
  by_cases B : 3 ≤ μ.colLen 1
  · exact short_three_carve height (by omega) B D (by omega)
      (by omega) I bound cross
  have b : μ.colLen 1 = 2 := by omega
  have A := corner_equality μ 1
  rw [b] at A
  simp only [rowPrefix,sum_range_succ,sum_range_zero,rowLen_transpose] at A
  have := μ.rowLen_anti 0 1 (by decide)
  have W : 16 ≤ rowPrefix μ 1 := by simp [rowPrefix];omega
  rw [orig,rowsum_columns,b] at W
  change 16 ≤ min 1 (μ.colLen 0)+(min 1 2+space 1 (μ.colLen 2::l)) at W
  rw [b]
  apply wide_three_carve height _ (by omega)
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · omega
  have := bound i hi
  omega

#print axioms high_three
end
end KiwiLean.S0047.FiniteCore.Eight
