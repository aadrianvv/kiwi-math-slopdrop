import KiwiLean.S0047.FiniteNineSmall

/-! Small heights admit either the one-column edge cut or a paired
cut. The area controls the room available in the first three rows. -/
namespace KiwiLean.S0047.FiniteCore.Nine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR Finset
set_option maxHeartbeats 350000

private theorem reserve {a b c e f : ℕ} (A : 7 ≤ a) (B : 5 ≤ b) (C : 3 ≤ c) (E : 2 ≤ e)
    (W : 17 ≤ min 3 a+(min 3 b+(min 3 c+(min 3 e+f))))
    (Q : 22 ≤ min 3 a+(min 3 b+(min 3 c+(min 3 e+f))) ∨ (6 ≤ c ∧ 5 ≤ e)) :
    17 ≤ 3+3+min 3 (c-3)+min 3 (e-2)+f := by
  rw [min_eq_left (show 3 ≤ a by omega),min_eq_left (show 3 ≤ b by omega),min_eq_left C] at W Q
  omega

theorem short_choice {μ : YoungDiagram} (area : μ.card = 51)
    (height : 7 ≤ μ.colLen 0) (short : μ.colLen 0 ≤ 9)
    (wide : 6 ≤ μ.rowLen 0) (thin : μ.rowLen 0 ≤ μ.rowLen 1+3)
    (side : 3 ≤ μ.colLen 1) (flat : μ.rowLen 2 ≤ μ.rowLen 3+1) :
    Carve μ 3 ∨ TwinCarve μ 3 := by
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ μ.rowLen 0)
  let l := (List.range k).map (fun i => μ.colLen (4+i))
  have cols : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::μ.colLen 2::μ.colLen 3::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map]
    rfl
  have H := μ.colLen_anti 0 1 (by decide)
  have I := μ.colLen_anti 1 2 (by decide)
  have J := μ.colLen_anti 2 3 (by decide)
  have bound : ∀ i ∈ l, i ≤ μ.colLen 3 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact μ.colLen_anti _ _ (by omega)
  have limit : ∀ i ∈ l, i ≤ 9 := fun i hi => (bound i hi).trans (by omega)
  have orig : μ = columnShape (μ.colLen 0::μ.colLen 1::μ.colLen 2::μ.colLen 3::l) := by
    rw [←cols,Shape.original_columns]
  have S := μ.transpose.sum_rowLens_eq_card
  rw [card_transpose,area,cols] at S
  simp only [List.sum_cons] at S
  have mass := rowPrefix_eq_card μ short
  simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] at mass
  have r1 := μ.rowLen_anti 0 1 (by decide)
  have r2 := μ.rowLen_anti 1 2 (by decide)
  have r3 := μ.rowLen_anti 2 3 (by decide)
  have r4 := μ.rowLen_anti 3 4 (by decide)
  have r5 := μ.rowLen_anti 4 5 (by decide)
  have r6 := μ.rowLen_anti 5 6 (by decide)
  have r7 := μ.rowLen_anti 6 7 (by decide)
  have r8 := μ.rowLen_anti 7 8 (by decide)
  have wt : μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 + μ.rowLen 3 + μ.rowLen 4 +
      μ.rowLen 5 + μ.rowLen 6 + μ.rowLen 7 + μ.rowLen 8 = 51 := mass.trans area
  have room1 (e : μ.rowLen 2 ≤ 2) : 19 ≤ rowPrefix μ 1 := by
    simp [rowPrefix]
    linarith only [wt,r1,r3,r4,r5,r6,r7,r8,e]
  have room2 (e : μ.rowLen 4 ≤ 1) : 22 ≤ rowPrefix μ 2 := by
    simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add]
    linarith only [wt,r1,r2,r3,r5,r6,r7,r8,e]
  have room3 : 17 ≤ rowPrefix μ 3 := by
    simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add]
    linarith only [wt,r1,r2,r3,r4,r5,r6,r7,r8]
  have big (e : rowPrefix μ 3 < 22) : 2 < μ.rowLen 5 ∧ 3 < μ.rowLen 4 := by
    have H := Nat.le_of_lt_succ e
    simp only [rowPrefix,sum_range_succ,sum_range_zero,zero_add] at H
    constructor <;> linarith only [wt,r1,r2,r3,r4,r5,r6,r7,r8,H]
  have ylarge : 3 < μ.rowLen 1 := by linarith only [wt,r2,r3,r4,r5,r6,r7,r8,thin]
  clear mass wt r1 r2 r3 r4 r5 r6 r7 r8
  have D : 2 ≤ μ.colLen 3 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr ylarge)
  rw [orig]
  by_cases edge : μ.colLen 2 = 2
  · have Z : μ.rowLen 2 ≤ 2 := by
      by_contra! h
      have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
      omega
    have W := room1 Z
    rw [orig,rowsum_columns] at W
    change 19 ≤ min 1 (μ.colLen 0)+(min 1 (μ.colLen 1)+(min 1 (μ.colLen 2)+space 1 (μ.colLen 3::l))) at W
    left
    rw [edge]
    exact short_edge height short side (by
      simp only [List.forall_mem_cons]
      exact ⟨by omega,fun i hi=>(bound i hi).trans (by omega)⟩) (by omega)
  right
  have C : 3 ≤ μ.colLen 2 := by omega
  have B : 4 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr
    (by have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (show 2 < μ.colLen 2 from C))
        omega : 1 < μ.rowLen 3))
  by_cases low : μ.colLen 1 = 4
  · have Z : μ.rowLen 4 ≤ 1 := by
      by_contra! h
      have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)
      omega
    have W := room2 Z
    rw [orig,rowsum_columns] at W
    change 22 ≤ min 2 (μ.colLen 0)+(min 2 (μ.colLen 1)+(min 2 (μ.colLen 2)+
      (min 2 (μ.colLen 3)+space 2 l))) at W
    exact short_twins (d:=2) (by decide) (by decide) (by omega) short (by omega)
      C (by omega) D (by omega) (by omega) limit (by omega)
  have W := room3
  have Q : 22 ≤ rowPrefix μ 3 ∨ (6 ≤ μ.colLen 2 ∧ 5 ≤ μ.colLen 3) := by
    by_cases large : 22 ≤ rowPrefix μ 3
    · exact Or.inl large
    obtain ⟨G,F⟩ := big (by omega)
    exact Or.inr ⟨mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 5)),
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : 3 < μ.rowLen 4))⟩
  have K : rowPrefix μ 3 = min 3 (μ.colLen 0)+(min 3 (μ.colLen 1)+(min 3 (μ.colLen 2)+
      (min 3 (μ.colLen 3)+space 3 l))) := by
    exact (congrArg (fun ν => rowPrefix ν 3) orig).trans (rowsum_columns _ _)
  rw [K] at W Q
  exact short_twins (d:=3) (by decide) (by decide) (by omega) short (by omega)
    C (by omega) D (by omega) (by omega) limit (reserve height (by omega) C D W Q)

#print axioms short_choice
end
end KiwiLean.S0047.FiniteCore.Nine
