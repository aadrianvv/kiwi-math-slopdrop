import KiwiLean.S0047.FiniteEightTwins

/-! Row sums controlling the one- and two-column reservations at 42. -/
namespace KiwiLean.S0047.FiniteCore.Eight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 1500000

theorem nine_room {μ : YoungDiagram} (area : μ.card = 42) (short : μ.colLen 0 ≤ 9)
    (wide : 5 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3) :
    2 ≤ μ.colLen 3 ∧ 15 ≤ rowPrefix μ 3 ∧
    (20 ≤ rowPrefix μ 3 ∨ 6 ≤ μ.colLen 1 ∧ 5 ≤ μ.colLen 2) := by
  have mass := (rowPrefix_eq_card μ short).trans area
  simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] at mass ⊢
  have r1 := μ.rowLen_anti 0 1 (by decide)
  have r2 := μ.rowLen_anti 1 2 (by decide)
  have r3 := μ.rowLen_anti 2 3 (by decide)
  have r4 := μ.rowLen_anti 3 4 (by decide)
  have r5 := μ.rowLen_anti 4 5 (by decide)
  have r6 := μ.rowLen_anti 5 6 (by decide)
  have r7 := μ.rowLen_anti 6 7 (by decide)
  have r8 := μ.rowLen_anti 7 8 (by decide)
  have ylarge : 3 < μ.rowLen 1 := by linarith only [mass,r2,r3,r4,r5,r6,r7,r8,thin]
  refine ⟨mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr ylarge),?_,?_⟩
  · by_cases G : 5 ≤ μ.rowLen 2
    · linarith only [G,wide,r2]
    have K : μ.rowLen 2 ≤ 4 := by omega
    linarith only [mass,K,r3,r4,r5,r6,r7,r8]
  by_cases large : 20 ≤ μ.rowLen 0+μ.rowLen 1+μ.rowLen 2
  · exact Or.inl large
  have H := Nat.le_of_lt_succ (lt_of_not_ge large)
  have big : 1 < μ.rowLen 5 ∧ 2 < μ.rowLen 4 := by
    constructor <;> linarith only [mass,r1,r2,r3,r4,r5,r6,r7,r8,H]
  exact Or.inr ⟨mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr big.1),
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr big.2)⟩

theorem eight_room {μ : YoungDiagram} (area : μ.card = 42) (short : μ.colLen 0 ≤ 8) :
    17 ≤ rowPrefix μ 3 ∧
    (19 ≤ rowPrefix μ 2 ∨ 4 ≤ μ.colLen 2 ∧ 3 ≤ μ.colLen 3) ∧
    (17 ≤ rowPrefix μ 2 ∨ 5 ≤ μ.colLen 2 ∧ 4 ≤ μ.colLen 3) := by
  have mass := (rowPrefix_eq_card μ short).trans area
  simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] at mass ⊢
  have r1 := μ.rowLen_anti 0 1 (by decide)
  have r2 := μ.rowLen_anti 1 2 (by decide)
  have r3 := μ.rowLen_anti 2 3 (by decide)
  have r4 := μ.rowLen_anti 3 4 (by decide)
  have r5 := μ.rowLen_anti 4 5 (by decide)
  have r6 := μ.rowLen_anti 5 6 (by decide)
  have r7 := μ.rowLen_anti 6 7 (by decide)
  refine ⟨?_,?_,?_⟩
  · by_cases G : 6 ≤ μ.rowLen 2
    · linarith only [G,r1,r2]
    have K : μ.rowLen 2 ≤ 5 := by omega
    linarith only [mass,K,r3,r4,r5,r6,r7]
  · by_cases large : 19 ≤ μ.rowLen 0+μ.rowLen 1
    · exact Or.inl large
    have H := Nat.le_of_lt_succ (lt_of_not_ge large)
    have big : 2 < μ.rowLen 3 ∧ 3 < μ.rowLen 2 := by
      constructor <;> linarith only [mass,r1,r2,r3,r4,r5,r6,r7,H]
    exact Or.inr ⟨mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr big.1),
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr big.2)⟩
  by_cases large : 17 ≤ μ.rowLen 0+μ.rowLen 1
  · exact Or.inl large
  have H := Nat.le_of_lt_succ (lt_of_not_ge large)
  have big : 2 < μ.rowLen 4 ∧ 3 < μ.rowLen 3 := by
    constructor <;> linarith only [mass,r1,r2,r3,r4,r5,r6,r7,H]
  exact Or.inr ⟨mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr big.1),
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr big.2)⟩

#print axioms nine_room
#print axioms eight_room
end
end KiwiLean.S0047.FiniteCore.Eight
