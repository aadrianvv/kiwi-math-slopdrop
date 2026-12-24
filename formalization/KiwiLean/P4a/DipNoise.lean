import KiwiLean.P4a.BumpFlow
import KiwiLean.P4a.OneNoise
import KiwiLean.P4a.CausalState

/-! Compactly supported shifts with exact prescribed fast and filtered paths. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section

def pulseTest (w : ℝ → ℝ) (x : ℝ) (f : ℝ → ℝ) :=
  ∫ y in 0..x, f (x-y) * w y

variable {a l t : ℝ} {w : ℝ → ℝ}

theorem pulseTest_const (w : ℝ → ℝ) (x : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    pulseTest w x (fun y ↦ c * f y) = c * pulseTest w x f := by
  simp only [pulseTest,mul_assoc,intervalIntegral.integral_const_mul]

theorem pulseTest_residual (hw : Continuous w) (x a l b : ℝ) :
    pulseTest w x (residualPulse a l b) = b * pulseTest w x (response a l) -
      b/(a+l) * pulseTest w x (impulse l) := by
  have hf : Continuous (fun y ↦ b * (response a l (x-y) * w y)) := by
    unfold response; fun_prop
  have hg : Continuous (fun y ↦ b/(a+l) * (impulse l (x-y) * w y)) := by
    unfold impulse; fun_prop
  simp only [pulseTest,residualPulse,sub_mul,mul_assoc]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem direct_drive (hl : 0 < l) (t : ℝ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ ∀ x, pulseTest w x (impulse l) = pit t x := by
  refine ⟨drive l (pit t) (slope t),?_,?_⟩
  · unfold drive pit slope; fun_prop
  exact flow_fast hl (pit_deriv t) (by unfold slope; fun_prop) (by simp [pit])

theorem filtered_drive (ha : 0 < a) (hl : a < l) (t : ℝ) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ x, pulseTest w x (response a l) = pit t x) ∧
      (∀ x, pulseTest w x (impulse l) = slope t x + a * pit t x) := by
  let v := fun x ↦ slope t x + a * pit t x
  let v' := fun x ↦ curvature t x + a * slope t x
  have hv (r : ℝ) : HasDerivAt v (v' r) r :=
    (slope_deriv t r).add ((pit_deriv t r).const_mul a)
  have hc : Continuous v' := by unfold v' curvature slope; fun_prop
  have hg (r : ℝ) : HasDerivAt (pit t) (v r - a * pit t r) r := by
    simpa only [v,add_sub_cancel_right] using pit_deriv t r
  have hz : v 0 = 0 := by simp [v,pit,slope]
  refine ⟨drive l v v',?_,flow_slow ha hl hv hc hg hz (by simp [pit]),
    flow_fast (ha.trans hl) hv hc hz⟩
  unfold drive v v' pit slope curvature
  fun_prop

theorem oneNoise_fast_zero (hw : Continuous w)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (s : ℝ) {x : ℝ} (hx : x ∈ Icc 0 t)
    (h : pulseTest w x (impulse (r 0)) = 0) (i : ℕ) :
    ⟪(fastState r hr i).load (s+x),oneNoise s t hw⟫ = 0 := by
  rw [oneNoise_integral _ s hw hx]
  by_cases hi : 0 = i
  · simpa only [fastState,ite_eq_left hi,pulseTest] using h
  simp [fastState,hi]

#print axioms pulseTest_residual
#print axioms direct_drive
#print axioms filtered_drive
#print axioms oneNoise_fast_zero
end
end KiwiLean.P4a
