import KiwiLean.S0003.DiagonalHeatContinuity

namespace KiwiLean.S0003
open Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {ι : Type*} {E : ι→Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

theorem diagonalHeat_sub (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t : ℝ≥0)
    (x y : lp E 2) :
    diagonalHeat rate hr t (x-y)=diagonalHeat rate hr t x-diagonalHeat rate hr t y := by
  apply lp.ext
  funext i
  change Real.exp (-rate i*(t:ℝ)) • (x i - y i) =
    Real.exp (-rate i*(t:ℝ)) • x i - Real.exp (-rate i*(t:ℝ)) • y i
  exact smul_sub _ _ _

/-- The diagonal heat difference at two arbitrary times is controlled by the
zero-time increment at their distance, without a bounded generator. -/
theorem diagonalHeat_time_dist (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t s : ℝ≥0)
    (x : lp E 2) :
    ‖diagonalHeat rate hr t x-diagonalHeat rate hr s x‖≤
      ‖diagonalHeat rate hr (max t s - min t s) x-x‖ := by
  rcases le_total s t with h|h
  · rw [max_eq_left h,min_eq_right h]
    have H := diagonalHeat_add rate hr s (t-s) x
    rw [add_comm,tsub_add_cancel_of_le h] at H
    rw [H,←diagonalHeat_sub]
    exact diagonalHeat_contract rate hr s _
  · rw [max_eq_right h,min_eq_left h,norm_sub_rev (diagonalHeat rate hr t x)]
    have H := diagonalHeat_add rate hr t (s-t) x
    rw [add_comm,tsub_add_cancel_of_le h] at H
    rw [H,←diagonalHeat_sub]
    exact diagonalHeat_contract rate hr t _

theorem diagonalHeat_continuous (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (x : lp E 2) :
    Continuous (fun t : ℝ≥0=>diagonalHeat rate hr t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have H : Tendsto (fun s : ℝ≥0=>max s t-min s t) (𝓝 t) (𝓝 0) := by
    have Hc : Continuous (fun s : ℝ≥0=>max s t-min s t) :=
      (continuous_id.max continuous_const).sub (continuous_id.min continuous_const)
    simpa using (Hc.continuousAt (x:=t)).tendsto
  have L := (diagonalHeat_at_zero rate hr x).comp H
  have V := tendsto_iff_norm_sub_tendsto_zero.mp L
  apply squeeze_zero (fun _=>norm_nonneg _) (fun s=>diagonalHeat_time_dist rate hr s t x) V

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
theorem resolventHeat_continuous (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (x : H) : Continuous (fun t : ℝ≥0=>resolventHeat R hc hs t x) := by
  let C := resolventCoordinates R hc hs
  exact C.symm.continuous.comp (diagonalHeat_continuous shiftedHeatRate shiftedHeatRate_nonneg (C x))
end Hilbert

#print axioms diagonalHeat_continuous
#print axioms resolventHeat_continuous
end
end KiwiLean.S0003
