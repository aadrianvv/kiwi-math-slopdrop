import KiwiLean.S0012.PowerSample
import KiwiLean.S0012.GenerationMean

/-! Extended nonnegative moment budget, stated for an arbitrary measurable
function before substituting the potentially expensive population expression. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem iid_power_lintegral_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω→ℝ) (hg : Measurable g) (hnn : ∀ x,0≤g x)
    (hI : Integrable g μ) (hmean : ∫ x,g x ∂μ=1)
    (η : ℝ) (hη : 0<η) (hη' : η≤1)
    (hfinite : (∫⁻ x,ENNReal.ofReal ((g x)^(1+η)) ∂μ)≠∞)
    (k : ℕ) :
    ∫⁻ X : ℕ→Ω, ENNReal.ofReal ((∑ i∈Finset.range k,g (X i))^(1+η))
      ∂Measure.infinitePi (fun _ : ℕ=>μ) ≤
      (k:ℝ≥0∞)*(∫⁻ x,ENNReal.ofReal ((g x)^(1+η)) ∂μ)+2*ENNReal.ofReal ((k:ℝ)^(1+η)) := by
  let f (x : Ω) := (g x)^(1+η)
  have Hm : Measurable f := hg.pow_const _
  have Hn (x : Ω) : 0≤f x := Real.rpow_nonneg (hnn x) _
  have Hpow : Integrable f μ :=
    ⟨Hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ Hn)).mpr (lt_top_iff_ne_top.mpr hfinite)⟩
  let P := Measure.infinitePi (fun _ : ℕ=>μ)
  let F (X : ℕ→Ω) := (∑ i∈Finset.range k,g (X i))^(1+η)
  have HF : ∀ X,0≤F X := fun X=>Real.rpow_nonneg (Finset.sum_nonneg fun i _=>hnn _) _
  have H := iid_power_budget μ (Finset.range k) hnn hg hI hmean hη hη' Hpow
  have H1 : Integrable F P := H.1
  have H2 : ∫ X,F X ∂P ≤ (k:ℝ)*(∫ x,f x ∂μ)+2*(k:ℝ)^(1+η) := by
    simpa only [Finset.card_range] using H.2
  have eq1 := ofReal_integral_eq_lintegral_ofReal H1 (ae_of_all _ HF)
  have eq2 := ofReal_integral_eq_lintegral_ofReal Hpow (ae_of_all _ Hn)
  have h := ENNReal.ofReal_le_ofReal H2
  rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg Hn)) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,eq2,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,eq1] at h
  exact h

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def offspringPower (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν

def forestPowerF (g : Tree→ℝ) (η : ℝ) (k : ℕ) (X : ℕ→Tree) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ i∈Finset.range k,g (X i))^(1+η))

theorem measurable_forestPowerF (g : Tree→ℝ) (hg : Measurable g) (η : ℝ) (k : ℕ) :
    Measurable (forestPowerF g η k) :=
  ((Finset.measurable_sum _ fun i _=>hg.comp (measurable_pi_apply i)).pow_const _).ennreal_ofReal

theorem scaled_forest_power_lintegral (g : Tree→ℝ) (hg : Measurable g) (η : ℝ) (C : ℝ≥0∞) :
    ∫⁻ T,C*forestPowerF g η (T []) (forest [] T) ∂gw ν=
    C*∫⁻ T,forestPowerF g η (T []) (forest [] T) ∂gw ν := by
  let F (k : ℕ) (X : ℕ→Tree) := C*forestPowerF g η k X
  have hF (k : ℕ) : Measurable (F k) := measurable_const.mul (measurable_forestPowerF g hg η k)
  rw [offspring_and_forest ν F hF,offspring_and_forest ν (forestPowerF g η) (measurable_forestPowerF g hg η)]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  unfold F
  rw [lintegral_const_mul _ (measurable_forestPowerF g hg η k)]
  ac_rfl

theorem forest_power_budget (g : Tree→ℝ) (hg : Measurable g) (hnn : ∀ T,0≤g T)
    (hI : Integrable g (gw ν)) (hmean : ∫ T,g T ∂gw ν=1)
    (η : ℝ) (hη : 0<η) (hη' : η≤1)
    (hfinite : (∫⁻ T,ENNReal.ofReal ((g T)^(1+η)) ∂gw ν)≠∞) :
    ∫⁻ T,forestPowerF g η (T []) (forest [] T) ∂gw ν ≤
      offspringMean ν*(∫⁻ T,ENNReal.ofReal ((g T)^(1+η)) ∂gw ν)+2*offspringPower ν η := by
  let A := ∫⁻ T,ENNReal.ofReal ((g T)^(1+η)) ∂gw ν
  rw [offspring_and_forest ν (forestPowerF g η) (measurable_forestPowerF g hg η)]
  calc
    _ ≤ ∑' k : ℕ,ν {k}*((k:ℝ≥0∞)*A+2*ENNReal.ofReal ((k:ℝ)^(1+η))) :=
      ENNReal.tsum_le_tsum fun k=>mul_le_mul_right (iid_power_lintegral_budget (gw ν) g hg hnn hI hmean η hη hη' hfinite k) _
    _ = _ := by
      simp_rw [mul_add,←mul_assoc]
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_right]
      have hmean' : ∑' k : ℕ,ν {k}*(k:ℝ≥0∞)=offspringMean ν := by
        rw [offspringMean,lintegral_countable']; exact tsum_congr fun k=>mul_comm _ _
      rw [hmean']
      congr 1
      simp_rw [show ∀ k : ℕ, ν {k}*2*ENNReal.ofReal ((k:ℝ)^(1+η))=2*(ENNReal.ofReal ((k:ℝ)^(1+η))*ν {k}) from fun _=>by ac_rfl]
      rw [ENNReal.tsum_mul_left,offspringPower,lintegral_countable']

#print axioms iid_power_lintegral_budget
#print axioms forest_power_budget
end
end KiwiLean.S0012
