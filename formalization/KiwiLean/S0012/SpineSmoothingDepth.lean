import KiwiLean.S0012.SpineSemigroup
import Mathlib.Tactic.Ring

/-! The literal one-step martingale smoothing relation propagates to all
actual depth-n legal generations simultaneously. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem generation_smoothing_depth (w : Tree→ℝ) (hw : Measurable w) (m : ℝ)
    (hSmooth : ∀ᵐ T ∂gw ν, m*w T=∑ i∈Finset.range (T []),w (below T [i])) :
    ∀ᵐ T ∂gw ν,∀ n : ℕ,generationTestReal T n w=m^n*w T := by
  let A : Set Tree := {T | m*w T=generationTestReal T 1 w}
  have hA : MeasurableSet A := measurableSet_eq_fun (hw.const_mul m) (measurable_generationTestReal 1 hw)
  have HA : ∀ᵐ T ∂gw ν,T∈A := by
    filter_upwards [hSmooth] with T ht
    change m*w T=generationTestReal T 1 w
    simpa only [generationTestReal_succ,generationTestReal_zero] using ht
  filter_upwards [ae_every_legal_descendant ν A hA HA] with T hT
  intro n
  induction n with
  | zero => simp [generationTestReal_zero]
  | succ n ih =>
    rw [show n+1=n+(1:ℕ) from rfl, generationTestReal_add]
    have e : generationTestReal T n (fun U=>generationTestReal U 1 w)=m*generationTestReal T n w := by
      unfold generationTestReal
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      have H : m*w (below T v)=generationTestReal (below T v) 1 w := hT n v hv
      exact H.symm
    rw [e,ih,pow_succ]
    ring

/-- The nonnegative version is precisely the normalization needed for
stationarity of the actual weighted spine. -/
theorem generation_smoothing_ennreal (w : Tree→ℝ) (hw : Measurable w) (m : ℝ)
    (hm : 0≤m) (hWp : ∀ T,0≤w T)
    (hSmooth : ∀ᵐ T ∂gw ν, m*w T=∑ i∈Finset.range (T []),w (below T [i])) :
    ∀ᵐ T ∂gw ν,∀ n : ℕ,generationTest T n (fun U=>ENNReal.ofReal (w U))=
      (ENNReal.ofReal m)^n*ENNReal.ofReal (w T) := by
  filter_upwards [generation_smoothing_depth ν w hw m hSmooth] with T ht
  intro n
  unfold generationTest
  rw [←ENNReal.ofReal_sum_of_nonneg (fun v _=>hWp _)]
  change ENNReal.ofReal (generationTestReal T n w)=_
  rw [ht n,ENNReal.ofReal_mul (pow_nonneg hm _),ENNReal.ofReal_pow hm]

#print axioms generation_smoothing_depth
#print axioms generation_smoothing_ennreal
end
end KiwiLean.S0012
