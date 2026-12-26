import KiwiLean.S0003.GreenTransport
import KiwiLean.S0003.NewtonBall

/-! Finite Newtonian energy eliminates the singular diagonal.
The real-valued local energy in the Green comparison is exactly
the singular energy divided by the unit capacity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Newton
open Set Filter Real MeasureTheory Arrangement
open scoped ENNReal

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]

lemma product_energy (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    (∫⁻ z, Function.uncurry weight z ∂μ.prod μ) = energy μ :=
  lintegral_prod _ weight_cont.measurable.aemeasurable

lemma diffuse (hd : 3 ≤ d) (fin : energy μ ≠ ∞) :
    ∀ᵐ z ∂μ.prod μ, 0 < dist z.1 z.2 := by
  rw [← product_energy] at fin
  filter_upwards [ae_lt_top weight_cont.measurable fin] with z hz
  by_contra! h
  have E := dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have ht : 2-(d:ℝ) < 0 := by
    have H : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  change weight z.1 z.2 < ∞ at hz
  rw [weight,E,sub_self,norm_zero,ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_neg ht] at hz
  exact lt_irrefl _ hz

lemma real_weight (hd : 3 ≤ d) (x y : Space d) :
    (weight x y).toReal = 1 / dist x y ^ (d-2) := by
  have E : 2-(d:ℝ) = -((d-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [weight,E,ENNReal.rpow_neg,ENNReal.rpow_natCast,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),dist_eq_norm,one_div]

lemma local_price (hd : 3 ≤ d) (fin : energy μ ≠ ∞)
    {ι : Type*} (i : ι) (κ : ℝ) :
    Integrable (Green.newton (d-2) κ i) (μ.prod μ) ∧
    (∫ z, Green.newton (d-2) κ i z ∂μ.prod μ) = (energy μ).toReal / κ := by
  rw [← product_energy] at fin ⊢
  have M := (weight_cont (d := d)).measurable
  have E : Green.newton (X := Space d) (d-2) κ i =
      fun z => (Function.uncurry weight z).toReal / κ := by
    funext z
    rw [Green.newton,Function.uncurry_apply_pair,real_weight hd]
    ring
  rw [E,integral_div,integral_toReal M.aemeasurable (ae_lt_top M fin)]
  exact ⟨(integrable_toReal_of_lintegral_ne_top M.aemeasurable fin).div_const κ,rfl⟩

#print axioms local_price
end KiwiLean.S0003.Newton
