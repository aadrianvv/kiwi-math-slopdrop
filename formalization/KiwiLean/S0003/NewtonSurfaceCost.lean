import KiwiLean.S0003.NewtonCorrection
import KiwiLean.S0003.NewtonMinimizer

/-! Computing the first variation against the exact minimizer.
The singular energy measure on a pair of angular variables has
both marginals equal to uniform surface measure. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def displacement (h : Space d → ℝ) (x : Space d) := h x • x

lemma surface_stretch {x y : Space d} (e : x ≠ y) (X : ‖x‖ = 1) (Y : ‖y‖ = 1)
    (h : Space d → ℝ) :
    stretch (displacement h) x y = (h x + h y)/2 := by
  rw [stretch,div_eq_iff (pow_pos (norm_sub_pos_iff.mpr e) 2).ne']
  unfold displacement
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_sub_left,inner_sub_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_comm y x,X,Y]
  ring

lemma surface_correction {x y : Space d} (e : x ≠ y) (X : ‖x‖ = 1) (Y : ‖y‖ = 1)
    (h : Space d → ℝ) {M : ℝ} (L : ∀ z, ‖z‖ = 1 → 0 ≤ M+h z) :
    correction (displacement h) M (x,y) =
      ENNReal.ofReal ((M+h x)/2) * weight x y + ENNReal.ofReal ((M+h y)/2) * weight x y := by
  have P := L x X
  have Q := L y Y
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    weight_real e,← ENNReal.ofReal_mul (by positivity)]
  dsimp only [correction]
  rw [surface_stretch e X Y,show M + (h x + h y)/2 = (M+h x)/2 + (M+h y)/2 by ring]

def unitLaw (d : ℕ) := surfaceLaw (0 : Space d)

lemma unit_norm (d : ℕ) : ∀ᵐ x ∂unitLaw d, ‖x‖ = 1 := by
  simpa only [unitLaw,sub_zero] using surface_full (0 : Space d)

instance unit_prob [NeZero d] : IsProbabilityMeasure (unitLaw d) := by
  unfold unitLaw
  infer_instance

variable (hd : 3 ≤ d)
include hd

lemma unit_off_diagonal : ∀ᵐ p ∂(unitLaw d).prod (unitLaw d), p.1 ≠ p.2 := by
  let _ : NeZero d := ⟨by omega⟩
  have H := ae_lt_top (μ := (unitLaw d).prod (unitLaw d))
    (weight_cont (d := d)).measurable (by
      rw [lintegral_prod _ (weight_cont.measurable.aemeasurable)]
      exact ne_of_eq_of_ne (surface_minimal hd 0) ENNReal.one_ne_top)
  filter_upwards [H] with p hp
  intro e
  have n : 2-(d:ℝ) < 0 := by
    have H : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  apply hp.ne
  simp [Function.uncurry,weight,e,ENNReal.zero_rpow_of_neg n]

lemma unit_marginal {g : Space d → ℝ≥0∞} (m : Measurable g) :
    cost (unitLaw d) (unitLaw d) (fun p => g p.1 * weight p.1 p.2) =
      ∫⁻ x, g x ∂unitLaw d := by
  let _ : NeZero d := ⟨by omega⟩
  unfold cost
  rw [lintegral_prod (fun p : Space d × Space d => g p.1 * weight p.1 p.2) (((m.comp measurable_fst).mul weight_cont.measurable).aemeasurable)]
  refine lintegral_congr_ae ((unit_norm d).mono fun x hx => ?_)
  have C : Measurable (weight x) :=
    (weight_cont (d := d)).measurable.comp
      (f := fun z => (x,z)) (measurable_const.prodMk measurable_id)
  change (∫⁻ y, g x * weight x y ∂surfaceLaw 0) = g x
  rw [lintegral_const_mul _ C,closed_shell hd 0 x (by rw [dist_zero_right,hx]),mul_one]

end Newton
end KiwiLean.S0003
