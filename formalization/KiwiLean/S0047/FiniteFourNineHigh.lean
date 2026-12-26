import KiwiLean.S0047.FiniteFourNinePack
import KiwiLean.S0047.FiniteFourNineSmall

/-! Case selection for the middle range of heights. -/
namespace KiwiLean.S0047.FiniteCore.Nine.Four
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 1500000

theorem high {μ : YoungDiagram} (area : μ.card = 53) (height : 7 ≤ μ.colLen 0)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+1)
    (cross : 20 ≤ rowPrefix μ 4) (first : μ.colLen 0+μ.colLen 1 ≤ 33)
    (third : μ.colLen 2 ≤ 12) (close : μ.rowLen 1 ≤ μ.rowLen 2+3)
    (flat : μ.rowLen 2 ≤ μ.rowLen 3+1) :
    Carve μ 4 ∨ TwinCarve μ ∨ TripleCarve μ := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le wide
  let l := (List.range k).map (fun i => μ.colLen (5+i))
  have cols : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::μ.colLen 2::μ.colLen 3::μ.colLen 4::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    rfl
  have ba := μ.colLen_anti 0 1 (by decide)
  have cb := μ.colLen_anti 1 2 (by decide)
  have dc := μ.colLen_anti 2 3 (by decide)
  have ed := μ.colLen_anti 3 4 (by decide)
  have C : 2 ≤ μ.colLen 2 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1))
  have B : 3 ≤ μ.colLen 1 := by
    have := μ.rowLen_anti 2 3 (by decide)
    simp only [rowPrefix,sum_range_succ,sum_range_zero] at cross
    exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 2))
  have bound : ∀ i ∈ l, i ≤ μ.colLen 4 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.colLen_anti _ _ (by omega)
  have orig : μ = columnShape (μ.colLen 0::μ.colLen 1::μ.colLen 2::μ.colLen 3::μ.colLen 4::l) := by
    rw [←cols,Shape.original_columns]
  have S := μ.transpose.sum_rowLens_eq_card
  rw [card_transpose,area,cols] at S
  simp only [List.sum_cons] at S
  rw [orig,rowsum_columns] at cross
  rw [orig]
  by_cases large : 15 ≤ μ.colLen 0
  · left
    apply tall_carve _ large (by omega) (by omega) _ cross
    · simp only [List.sum_cons]
      omega
    simp only [List.forall_mem_cons]
    exact ⟨by omega,by omega,by omega,fun i hi=>by have := bound i hi;omega⟩
  by_cases mid : 12 ≤ μ.colLen 0
  · left
    refine short_carve mid (by omega) B (by omega) C third ?_ cb ?_ cross
    · simp only [List.sum_cons]
      omega
    simp only [List.forall_mem_cons]
    exact ⟨dc,by omega,fun i hi=>by have := bound i hi;omega⟩
  right
  have short : μ.colLen 0 ≤ 11 := by omega
  have mass := rowPrefix_eq_card μ short
  rw [area] at mass
  simp only [rowPrefix,sum_range_succ,sum_range_zero] at mass
  have := μ.rowLen_anti 1 2 (by decide)
  have := μ.rowLen_anti 2 3 (by decide)
  have := μ.rowLen_anti 3 4 (by decide)
  have := μ.rowLen_anti 3 5 (by decide)
  have := μ.rowLen_anti 3 6 (by decide)
  have := μ.rowLen_anti 3 7 (by decide)
  have := μ.rowLen_anti 3 8 (by decide)
  have := μ.rowLen_anti 3 9 (by decide)
  have := μ.rowLen_anti 3 10 (by decide)
  have D : 4 ≤ μ.colLen 3 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 3 < μ.rowLen 3))
  have F : 2 ≤ μ.colLen 4 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 4 < μ.rowLen 1))
  exact small_choice height short D F ba cb dc ed (by omega) bound

#print axioms high
end
end KiwiLean.S0047.FiniteCore.Nine.Four
