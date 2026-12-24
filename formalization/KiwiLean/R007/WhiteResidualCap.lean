import KiwiLean.R007.WhiteCutFlux
import KiwiLean.R007.NoiseVariance
/-! Remove precisely the exported Gaussian coordinate of one raw half-sheet.
An arbitrary residual linear test has zero covariance across the cut, not only
against the position at the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace
def fluxResidual (u p : Driving) := u - (⟪u,p⟫ / ⟪p,p⟫) • p

theorem residual_flux_zero (u p : Driving) (hp : ⟪p,p⟫ ≠ 0) : ⟪fluxResidual u p,p⟫=0 := by
  rw [fluxResidual,inner_sub_left,real_inner_smul_left,div_mul_cancel₀ _ hp,sub_self]

theorem past_future_disjoint (c : ℝ) : ⟪pastFlux c,endNoise c⟫=0 := by
  apply localLoad_orthogonal
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (not_lt.mpr (show x ≤ c from hx)) (show c < x from hy)

theorem position_cut (c : ℝ) : load c=pastFlux c+endNoise c := by
  apply Lp.ext
  filter_upwards [load_ae c,localLoad_ae (Iic c) measurableSet_Iic c,
    localLoad_ae (Ioi c) measurableSet_Ioi c,Lp.coeFn_add (pastFlux c) (endNoise c)] with x A B C D
  rw [A,D];change cusp (x-c)=localLoad (Iic c) measurableSet_Iic c x+localLoad (Ioi c) measurableSet_Ioi c x
  rw [B,C]
  by_cases h : x≤c
  · simp [Set.indicator_of_mem (show x∈Iic c from h),Set.indicator_of_notMem (show x∉Ioi c from not_lt.mpr h)]
  · simp [Set.indicator_of_notMem (show x∉Iic c from h),Set.indicator_of_mem (show x∈Ioi c from lt_of_not_ge h)]

theorem past_flux_energy (c : ℝ) : ⟪pastFlux c,pastFlux c⟫=1/2 := by
  have H := load_inner c c
  rw [position_cut] at H
  simp only [inner_add_left,inner_add_right,past_future_disjoint,end_energy,sub_self] at H
  have zero : ⟪endNoise c,pastFlux c⟫=0 := (real_inner_comm _ _).trans (past_future_disjoint c)
  rw [zero,show covariance 0=1 by simp [covariance]] at H
  linarith

theorem residual_past_transmission (u : Driving) {c t : ℝ} (h : c≤t) :
    ⟪fluxResidual u (pastFlux c), localLoad (Iic c) measurableSet_Iic t⟫=0 := by
  rw [exported_past h,real_inner_smul_right,residual_flux_zero _ _ (by rw [past_flux_energy];norm_num),mul_zero]

theorem residual_future_transmission (u : Driving) {c t : ℝ} (h : t≤c) :
    ⟪fluxResidual u (endNoise c),localLoad (Ioi c) measurableSet_Ioi t⟫=0 := by
  rw [exported_future h,real_inner_smul_right,residual_flux_zero _ _ (by rw [end_energy];norm_num),mul_zero]

#print axioms past_flux_energy
#print axioms residual_past_transmission
#print axioms residual_future_transmission
end KiwiLean.R007.Gaussian
