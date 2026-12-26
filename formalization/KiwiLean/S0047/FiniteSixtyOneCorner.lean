import KiwiLean.S0047.FiniteSixtyOneSource

/-! At radius three the area and the crossing inequalities preclude
the small corner of the ten-index band argument. -/
namespace KiwiLean.S0047.FiniteCore.SixtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked TwelveResidual YoungDiagram TenWide
set_option maxHeartbeats 1500000

theorem no_corner {μ : YoungDiagram} (size : μ.card = 61)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 24 ≤ rowPrefix μ 4)
    (C : Corner μ 3) : Flexible μ 3 := by
  by_contra miss
  by_cases two : 19 ≤ rowPrefix μ 2
  · obtain ⟨small,sixth,_⟩ :=
      (second_corner (r:=3) (by decide) size H N two C).resolve_left miss
    have X := last_row_bound μ.transpose 5
    rw [rowLen_transpose] at X
    omega
  by_cases three : 19 ≤ rowPrefix μ 3
  · obtain ⟨small,fourth,_⟩ :=
      ((third_corner (r:=3) (by decide) size H N (by omega) three).resolve_left miss).resolve_right
        (not_lt.mpr C.2.1)
    have A := μ.colLen_anti 0 3 (by decide)
    have B := μ.colLen_anti 1 3 (by decide)
    have D := μ.colLen_anti 2 3 (by decide)
    omega
  have A := μ.rowLen_anti 0 1 (by decide)
  have B := μ.rowLen_anti 1 2 (by decide)
  have D := μ.rowLen_anti 2 3 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero] at high three
  have w : rowPrefix μ 1 ≤ 6 := by simp [rowPrefix];omega
  have L := corner_bound (by decide : 0 < 1) w 0
  have := C.2.1
  simp only [rowPrefix,Finset.sum_range_zero] at L
  omega

theorem narrow_corner {μ : YoungDiagram} (size : μ.card = 61)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 24 ≤ rowPrefix μ 4)
    (width : μ.rowLen 0 ≤ 18) (B : 3 ≤ μ.colLen 1) (D : 2 ≤ μ.colLen 2) :
    Flexible μ 3 := by
  by_contra miss
  have lack : roomAt 4 ((List.range 1).map μ.colLen) < 3 := by
    by_contra! h
    exact miss (shifted (by decide) le_rfl (by decide) (by decide) B D (Or.inl high) h)
  change (μ.colLen 0-4)/2+0 < 3 at lack
  have W : rowPrefix μ 1 ≤ 18 := by simpa [rowPrefix] using width
  have X := corner_bound (by decide : 0 < 1) W 1
  have Y := corner_bound (by decide : 0 < 1) W 2
  have Z := corner_bound (by decide : 0 < 1) W 3
  have L := μ.colLen_anti 0 1 (by decide)
  have M := μ.colLen_anti 1 2 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at X Y Z
  have c : 3 ≤ μ.colLen 2 := by omega
  have d : 2 ≤ μ.colLen 3 := by omega
  have noRoom : roomAt 4 ((List.range 2).map μ.colLen) < 3 := by
    by_contra! h
    exact miss (shifted (by decide) le_rfl (by decide) (by decide) c d (Or.inl high) h)
  change (μ.colLen 0-4)/2+((μ.colLen 1-4)/2+0) < 3 at noRoom
  exact miss (no_corner size H N high ⟨width,by omega,by omega,by omega,c,d⟩)

theorem wide_corner {μ : YoungDiagram} (size : μ.card = 61)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (height : 7 ≤ μ.colLen 0)
    (width : 19 ≤ μ.rowLen 0) (B : 3 ≤ μ.colLen 1) (D : 2 ≤ μ.colLen 2) :
    Flexible μ 3 := by
  by_contra miss
  have P : rowPrefix μ 1 = μ.rowLen 0 := by simp [rowPrefix]
  have W : rowPrefix μ 1 ≤ 23 := by
    by_contra! h
    refine miss (shifted (by decide : 1 ≤ 1) (by decide) (by decide) (by decide) B D
      (Or.inl h) ?_)
    change 3 ≤ (μ.colLen 0-1)/2+0
    omega
  have X := (original (r:=3) (by decide : 1 ≤ 1) (by decide) le_rfl (by decide) H N
    (Or.inr ⟨by omega,by omega,B⟩)).resolve_left miss
  have Y := corner_bound (by decide : 0 < 1) W 8
  have Z : 3 ≤ μ.colLen 8 := by omega
  have L (i : ℕ) (h : i ≤ 8) : 3 ≤ μ.colLen i := Z.trans (μ.colLen_anti i 8 h)
  have := L 1 (by decide)
  have := L 2 (by decide)
  have := L 3 (by decide)
  have := L 4 (by decide)
  have := L 5 (by decide)
  have := L 6 (by decide)
  have := L 7 (by decide)
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,rowLen_transpose] at X
  omega

#print axioms narrow_corner
#print axioms wide_corner
end
end KiwiLean.S0047.FiniteCore.SixtyOne
