import KiwiLean.R398.CardyLayerSpan

/-!
# Power decay of the probability of a monochromatic box arm

This uses the fixed critical annular estimate and independent annuli.
It is uniform in the center and in both integer radii, and includes
either color.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real
open scoped Topology
noncomputable section

theorem critical_either_color {E : Set Config} (me : MeasurableSet E) :
    (siteLaw critical).real (E ∪ flipColors ⁻¹' E) ≤ 2*(siteLaw critical).real E := by
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  apply (measureReal_union_le _ _).trans
  rw [mp.measureReal_preimage me.nullMeasurableSet,two_mul]

theorem critical_boxArm_power :
    ∃ ξ K : ℝ, 0 < ξ ∧ 0 < K ∧ ∀ (c : Site) (a b : ℕ), 20 ≤ a → a ≤ b →
      (siteLaw critical).real (BoxArm c a b ∪ BoxArmBlack c a b) ≤ K * ((a:ℝ)/(b:ℝ))^ξ := by
  obtain ⟨N,np,gap⟩ := critical_boxArm_small (1/2) (by norm_num)
  let A : ℝ := ↑(N+2:ℕ)
  let ξ := layerExponent A (1/2)
  have base : 1 < A := by unfold A;exact_mod_cast (show 1 < N+2 by omega)
  have ap := zero_lt_one.trans base
  have xp : 0 < ξ := layerExponent_pos base (by norm_num) (by norm_num)
  refine ⟨ξ,2*A^ξ,xp,by positivity,?_⟩
  intro c a b ha le
  have pos : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ab : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast le
  obtain ⟨n,fit,bd⟩ := layer_span (p := 1/2) base (by norm_num) (by norm_num) pos ab
  have reach : (N+2)^n*a ≤ b := by unfold A at fit;exact_mod_cast fit
  have green := (boxArm_geometric np gap c ha n reach).trans bd
  rw [mul_assoc]
  exact (critical_either_color (boxArm_measurable c a b)).trans
    (mul_le_mul_of_nonneg_left green (by norm_num))

end
end KiwiLean.R398.Arm
