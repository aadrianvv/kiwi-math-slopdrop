import KiwiLean.R007.WhiteLoads
/-! At any cut, exactly one scalar white coordinate from either half-line can contribute to positions on the other side. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace
def pastFlux (c : ℝ) : Driving := localLoad (Iic c) measurableSet_Iic c

theorem exported_past {c t : ℝ} (h : c≤t) :
    localLoad (Iic c) measurableSet_Iic t = exp (-(t-c)/2) • pastFlux c := by
  let a := exp (-(t-c)/2)
  apply Lp.ext
  filter_upwards [localLoad_ae (Iic c) measurableSet_Iic t,localLoad_ae (Iic c) measurableSet_Iic c,
    Lp.coeFn_smul a (pastFlux c)] with x U V K
  rw [U,K];change (Iic c).indicator (fun z => cusp (z-t)) x = a*localLoad (Iic c) measurableSet_Iic c x
  rw [V]
  by_cases hx : x≤c
  · have H := before_factor (sub_nonneg.mpr h) (sub_nonpos.mpr hx)
    simp only [Set.indicator_of_mem (show x∈Iic c from hx)]
    simpa only [a,show x-c-(t-c)=x-t by ring] using H
  · simp [Set.indicator_of_notMem (show x∉Iic c from hx)]

theorem exported_future {c t : ℝ} (h : t≤c) :
    localLoad (Ioi c) measurableSet_Ioi t = exp (-(c-t)/2) • endNoise c := by
  let a := exp (-(c-t)/2)
  apply Lp.ext
  filter_upwards [localLoad_ae (Ioi c) measurableSet_Ioi t,localLoad_ae (Ioi c) measurableSet_Ioi c,
    Lp.coeFn_smul a (endNoise c)] with x U V K
  rw [U,K];change (Ioi c).indicator (fun z => cusp (z-t)) x = a*localLoad (Ioi c) measurableSet_Ioi c x
  rw [V]
  by_cases hx : c<x
  · simp only [Set.indicator_of_mem (show x∈Ioi c from hx)]
    exact after_factor h hx.le
  · simp [Set.indicator_of_notMem (show x∉Ioi c from hx)]
#print axioms exported_past
#print axioms exported_future
end KiwiLean.R007.Gaussian
