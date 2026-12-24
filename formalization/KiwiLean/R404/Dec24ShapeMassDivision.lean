import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Removing the extra power of the mass in a compact subinterval of
the positive half-line. The test can be signed; the underlying spatial
weight is the literal product of evaluations of the empirical measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

def shapeDivideTest (f : ℝ →ᵇ ℝ) (δ : ℝ) (d : 0<δ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => f x / max δ x, f.continuous.div (by fun_prop)
      (fun x => (d.trans_le (le_max_left _ _)).ne')⟩ (2*‖f‖/δ) fun x y => by
    have H (z : ℝ) : |f z / max δ z| ≤ ‖f‖/δ := by
      have h := d.trans_le (le_max_left δ z)
      have hh := f.norm_coe_le_norm z
      rw [Real.norm_eq_abs] at hh
      rw [abs_div,abs_of_nonneg h.le]
      exact (div_le_div_of_nonneg_right hh h.le).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) d (le_max_left _ _))
    change dist (f x / max δ x) (f y / max δ y) ≤ _
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (H x) (H y)).trans_eq (by ring))

theorem shapeDivideTest_cancel (f : ℝ →ᵇ ℝ) {δ : ℝ} (d : 0<δ) (cut : ∀v≤δ, f v=0) (v : ℝ) :
    v*shapeDivideTest f δ d v = f v := by
  change v*(f v/max δ v)=f v
  by_cases hv : v≤δ
  · rw [cut v hv,zero_div,mul_zero]
  · have vp := d.trans (lt_of_not_ge hv)
    rw [max_eq_right (lt_of_not_ge hv).le]; field_simp [vp.ne']

#print axioms shapeDivideTest_cancel
end KiwiLean.R404.Triangular
end
