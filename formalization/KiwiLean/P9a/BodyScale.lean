import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Small homotheties and boundary volume estimates. -/
namespace KiwiLean.P9a.Geometry
open Set MeasureTheory Module Metric AffineMap
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {t r : ℝ} {q x c : E}

def rescale (q : E) (t : ℝ) (K : Set E) := homothety q t '' K

theorem rescale_compact (h : IsCompact K) (q : E) (t : ℝ) :
    IsCompact (rescale q t K) := by
  apply h.image
  change Continuous (fun x : E ↦ t • (x-q) + q)
  fun_prop

theorem shrink_add (hc : Convex ℝ K) (hi : closedBall q r ⊆ K)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : x ∈ K) (hb : ‖c‖ ≤ t*r) :
    homothety q (1-t) x + c ∈ K := by
  have hh : q + t⁻¹ • c ∈ K := by
    apply hi
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ ht]
    exact hb
  have he : homothety q (1-t) x + c = (1-t) • x + t • (q+t⁻¹ • c) := by
    rw [smul_add, smul_inv_smul₀ ht.ne']
    change (1-t) • (x-q) + q + c = _
    module
  rw [he]
  exact hc hx hh (sub_nonneg.mpr ht') ht.le (by ring)

theorem enlarge_mem (hc : Convex ℝ K) (hi : closedBall q r ⊆ K)
    (ht : 0 < t) (hx : x ∈ K) (hb : ‖c‖ ≤ t*r) :
    x+c ∈ rescale q (1+t) K := by
  have hp : 0 < 1+t := by positivity
  have hh := shrink_add hc hi (show 0 < t/(1+t) by positivity)
    (by rw [div_le_iff₀ hp]; linarith) hx
    (c := (1+t)⁻¹ • c) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hb hp.le)
  rw [show 1-t/(1+t) = (1+t)⁻¹ by field_simp; ring] at hh
  refine ⟨_, hh, ?_⟩
  have he : homothety q (1+t)⁻¹ x + (1+t)⁻¹ • c = homothety q (1+t)⁻¹ (x+c) := by
    change (1+t)⁻¹ • (x-q) + q + (1+t)⁻¹ • c = (1+t)⁻¹ • (x+c-q) + q
    module
  rw [he, ← homothety_mul_apply, mul_inv_cancel₀ hp.ne', homothety_one]
  rfl

theorem dilation_bound {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    (1+b/d)^d ≤ Real.exp b := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc
    _ ≤ Real.exp (b/d)^d := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd'.ne']

theorem erosion_bound {d : ℕ} (hd : 0 < d) :
    (1:ℝ)/2 ≤ (1-1/(2*d))^d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : 1/(2*(d:ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(2*(d:ℝ))) by linarith) d
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
  exact le_trans (le_of_eq (by field_simp; ring)) hh

theorem rescale_volume [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (q : E) (ht : 0 ≤ t) (K : Set E) :
    μ.real (rescale q t K) = t ^ finrank ℝ E * μ.real K := by
  rw [rescale, measureReal_def, Measure.addHaar_image_homothety,
    abs_of_nonneg (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

#print axioms enlarge_mem
#print axioms rescale_volume
end
end KiwiLean.P9a.Geometry
