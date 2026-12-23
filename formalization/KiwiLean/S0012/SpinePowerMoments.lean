import KiwiLean.S0012.SpineReverseProduct
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Positivity

/-! Literal positive power moments required by the reversed stationary spine. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem spine_start_power (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T) (η : ℝ)
    (hη : 0<η) :
    ∫⁻ T,ENNReal.ofReal ((w T)^η) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) =
      ∫⁻ T,ENNReal.ofReal ((w T)^(1+η)) ∂gw ν := by
  rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw.ennreal_ofReal (hw.pow_const η).ennreal_ofReal]
  apply lintegral_congr
  intro T
  change ENNReal.ofReal (w T)*ENNReal.ofReal ((w T)^η)=_
  rw [←ENNReal.ofReal_mul (hWp T),Real.rpow_add_of_nonneg (hWp T) (by norm_num) hη.le,Real.rpow_one]

theorem sideWeight_power_bound (w : Tree→ℝ) (_hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hI : Integrable w (gw ν)) (hmean : ∫ T,w T ∂gw ν=1)
    (η : ℝ) (hη : 0<η) (hη' : η≤1) (k i : ℕ) :
    ∫⁻ X,ENNReal.ofReal ((sideWeight w k i X)^η) ∂wholeForestLaw ν ≤ ENNReal.ofReal ((k:ℝ)^η) := by
  let J := (Finset.range k).erase i
  let P := wholeForestLaw ν
  let Y := sideWeight w k i
  let : IsProbabilityMeasure P := by unfold P wholeForestLaw; infer_instance
  have hn (X : ℕ→Tree) : 0≤Y X := Finset.sum_nonneg fun j _=>hWp _
  have hYi (j : J) : Integrable (fun X : ℕ→Tree=>w (X j.val)) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ=>gw ν) j.val).integrable_comp_of_integrable hI
  have hY : Integrable Y P := integrable_finsetSum _ fun j _=>hYi j
  have hYm : ∫ X,Y X ∂P=(J.card:ℝ) := by
    unfold Y sideWeight
    rw [integral_finsetSum _ (fun j _=>hYi j)]
    have H (j : J) : ∫ X : ℕ→Tree,w (X j.val) ∂P=1 := by
      have hLaw : HasLaw (fun X : ℕ→Tree=>X j.val) (gw ν) P :=
        ⟨(measurable_pi_apply _).aemeasurable,(measurePreserving_eval_infinitePi _ _).map_eq⟩
      exact (hLaw.integral_comp hI.aestronglyMeasurable).trans hmean
    simp [H,J]
  have hpow : Integrable (fun X=>Y X^η) P := by
    have H := integrable_norm_rpow_of_le hY.aestronglyMeasurable hη.le (by norm_num : (0:ℝ)≤1) hη'
      (by simpa using hY.norm)
    have E : (fun X=>‖Y X‖ ^η)=(fun X=>Y X^η) := by
      funext X; rw [Real.norm_eq_abs,abs_of_nonneg (hn X)]
    rw [←E]
    exact H
  have Jn : ∀ᵐ X ∂P,Y X∈Set.Ici (0:ℝ) := ae_of_all _ hn
  have H := (Real.concaveOn_rpow hη.le hη').le_map_integral
      (Real.continuous_rpow_const hη.le).continuousOn isClosed_Ici Jn hY hpow
  rw [← ofReal_integral_eq_lintegral_ofReal hpow (ae_of_all _ fun X=>Real.rpow_nonneg (hn X) _)]
  apply ENNReal.ofReal_le_ofReal
  apply H.trans
  rw [hYm]
  have hj : J.card≤k := (Finset.card_le_card (Finset.erase_subset _ _)).trans_eq (Finset.card_range _)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj) hη.le

theorem innovation_power_finite (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hI : Integrable w (gw ν)) (hmean : ∫ T,w T ∂gw ν=1)
    (η : ℝ) (hη : 0<η) (hη' : η≤1) (m : ℝ≥0∞) (hm : m≠0)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞) :
    (∑' k : ℕ,ν {k}*∑ i∈Finset.range k,
      (∫⁻ X,ENNReal.ofReal ((sideWeight w k i X)^η) ∂wholeForestLaw ν)/m)≠∞ := by
  apply ne_top_of_le_ne_top (ENNReal.div_ne_top hK hm)
  calc
    _ ≤ ∑' k : ℕ,ν {k}*∑ i∈Finset.range k,ENNReal.ofReal ((k:ℝ)^η)/m := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun i _=>ENNReal.div_le_div_right (sideWeight_power_bound ν w hw hWp hI hmean η hη hη' k i) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      simp_rw [div_eq_mul_inv,←mul_assoc]
      rw [ENNReal.tsum_mul_right]
      congr 1
      rw [lintegral_countable']
      apply tsum_congr
      intro k
      have E : (k:ℝ)*(k:ℝ)^η=(k:ℝ)^(1+η) := by
        rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg k) (by norm_num) hη.le,Real.rpow_one]
      rw [←ENNReal.ofReal_natCast,mul_assoc,←ENNReal.ofReal_mul (Nat.cast_nonneg k),E,mul_comm]

#print axioms spine_start_power
#print axioms sideWeight_power_bound
#print axioms innovation_power_finite
end
end KiwiLean.S0012
