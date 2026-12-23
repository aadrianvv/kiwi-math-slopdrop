import KiwiLean.S0012.SpineL2Identity
import KiwiLean.S0012.SpineProbabilistic
import Mathlib.Tactic.Positivity

/-! The genuine depth-n limit-uniform averaging is an L² contraction.
No stationary or symmetric hypothesis on the competing flow occurs here. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem spine_depth_L2_contract (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g)
    (m : ℝ) (hm : 0<m) (n : ℕ)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hWp : ∀ T,0≤w T) (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hSum : ∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T) :
    ∫⁻ T,ENNReal.ofReal ((spineAverageReal w g n T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) ≤
      ∫⁻ T,ENNReal.ofReal ((g T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) := by
  let f (T : Tree) := ENNReal.ofReal (w T*(g T)^2)
  have hf : Measurable f := (hw.mul (hg.pow_const 2)).ennreal_ofReal
  rw [spine_depth_L2_identity ν w g hw hg m hm n hwp hSum]
  have H : ∀ᵐ T ∂gw ν, ENNReal.ofReal ((generationTestReal T n (fun U=>w U*g U))^2/generationTestReal T n w) ≤
      generationTest T n f := by
    filter_upwards [hwp,hSum] with T ht hs
    have hspos : 0<generationTestReal T n w := hs.symm ▸ mul_pos (pow_pos hm _) ht
    have h := weighted_ratio_cs (level T n) (fun v=>w (below T v)) (fun v=>g (below T v)) (fun i _=>hWp _) hspos
    have e : generationTest T n f=ENNReal.ofReal (∑ v∈level T n,w (below T v)*(g (below T v))^2) := by
      unfold generationTest f
      rw [ENNReal.ofReal_sum_of_nonneg (fun v _=>mul_nonneg (hWp _) (sq_nonneg _))]
    rw [e]
    exact ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ ENNReal.ofReal ((m^n)⁻¹)*∫⁻ T,generationTest T n f ∂gw ν := mul_le_mul_left' (lintegral_mono_ae H) _
    _ = ∫⁻ T,f T ∂gw ν := by
      rw [generationTest_expected ν n hf,hmean,←ENNReal.ofReal_pow hm.le,←mul_assoc,
        ←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (pow_ne_zero _ hm.ne'),ENNReal.ofReal_one,one_mul]
    _ = _ := by
      rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw.ennreal_ofReal (hg.pow_const 2).ennreal_ofReal]
      apply lintegral_congr
      intro T
      exact ENNReal.ofReal_mul (hWp T)

#print axioms spine_depth_L2_contract
end
end KiwiLean.S0012
