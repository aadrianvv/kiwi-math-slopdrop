import KiwiLean.R007.WhiteLoads
/-! An arbitrary replacement on one noise interval can be controlled on
ALL remaining tests by just its two boundary coordinates. The entire local
raw path, and in particular any bound on its Brownian supremum, is unnecessary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace
def packetLoad (a b t : ℝ) : Driving := localLoad (Ioc a b) measurableSet_Ioc t

theorem packet_to_left {a t : ℝ} (h : t≤a) (b : ℝ) :
    packetLoad a b t=exp (-(a-t)/2) • packetLoad a b a := by
  let c := exp (-(a-t)/2)
  apply Lp.ext
  filter_upwards [localLoad_ae (Ioc a b) measurableSet_Ioc t,localLoad_ae (Ioc a b) measurableSet_Ioc a,
    Lp.coeFn_smul c (packetLoad a b a)] with x A B C
  change localLoad (Ioc a b) measurableSet_Ioc t x=(c • packetLoad a b a) x
  rw [A,C];change (Ioc a b).indicator (fun z => cusp (z-t)) x=c*localLoad (Ioc a b) measurableSet_Ioc a x
  rw [B]
  by_cases hx : x∈Ioc a b
  · simp only [Set.indicator_of_mem hx]
    exact after_factor h hx.1.le
  · simp [hx]

theorem packet_to_right {b t : ℝ} (h : b≤t) (a : ℝ) :
    packetLoad a b t=exp (-(t-b)/2) • packetLoad a b b := by
  let c := exp (-(t-b)/2)
  apply Lp.ext
  filter_upwards [localLoad_ae (Ioc a b) measurableSet_Ioc t,localLoad_ae (Ioc a b) measurableSet_Ioc b,
    Lp.coeFn_smul c (packetLoad a b b)] with x A B C
  change localLoad (Ioc a b) measurableSet_Ioc t x=(c • packetLoad a b b) x
  rw [A,C];change (Ioc a b).indicator (fun z => cusp (z-t)) x=c*localLoad (Ioc a b) measurableSet_Ioc b x
  rw [B]
  by_cases hx : x∈Ioc a b
  · simp only [Set.indicator_of_mem hx]
    simpa only [c,show x-b-(t-b)=x-t by ring] using before_factor (sub_nonneg.mpr h) (sub_nonpos.mpr hx.2)
  · simp [hx]
#print axioms packet_to_left
#print axioms packet_to_right
end KiwiLean.R007.Gaussian
