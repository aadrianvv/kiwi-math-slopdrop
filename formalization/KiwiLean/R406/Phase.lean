import KiwiLean.R406.Pentagon
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue

/-! The continuous argument of one positive-zero factor and the phase of a
genus-zero product. The uniform derivative bound controls the full sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Real Set Filter
open scoped Topology ComplexConjugate

structure PositiveProduct (g : ℂ → ℂ) (E : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < E n
  mono : Monotone E
  summable : Summable (fun n => (E n)⁻¹)
  prod : ∀ z : ℂ, HasProd (fun n => 1 - z / (E n : ℂ)) (g z / g 0)

def phase (v : ℝ) := arctan ((v - cos α) / sin α) + arctan (cos α / sin α)

lemma phase_zero : phase 0 = 0 := by simp [phase,neg_div,arctan_neg]

lemma strictMono_phase : StrictMono phase :=
  fun _ _ h => add_lt_add_left
    (arctan_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right h _) α_sin)) _

lemma phase_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ phase v :=
  phase_zero.symm.trans_le (strictMono_phase.monotone h)

lemma phase_den_le (v : ℝ) : sin α ^ 2 ≤ 1 - 2 * cos α * v + v^2 := by
  nlinarith [sin_sq_add_cos_sq α,sq_nonneg (v - cos α)]

lemma phase_den_pos (v : ℝ) : 0 < 1 - 2 * cos α * v + v^2 :=
  (sq_pos_of_pos α_sin).trans_le (phase_den_le _)

lemma hasDerivAt_phase (v : ℝ) :
    HasDerivAt phase (sin α / (1 - 2 * cos α * v + v^2)) v := by
  have H := ((((hasDerivAt_id' v).sub_const (cos α)).div_const (sin α)).arctan).add_const
    (arctan (cos α / sin α))
  have p := α_sin
  have q := phase_den_pos v
  have E : 1 / (1 + ((v - cos α) / sin α) ^ 2) * (1 / sin α) =
      sin α / (1 - 2 * cos α * v + v^2) := by
    have q' : 0 < 1 - v * cos α * 2 + v^2 := by linarith
    field_simp
    nlinarith [sin_sq_add_cos_sq α]
  rw [E] at H
  exact H

lemma continuous_phase : Continuous phase :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_phase v).continuousAt

lemma norm_phase (v : ℝ) : ‖phase v‖ ≤ (1/sin α) * |v| := by
  have H (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖deriv phase x‖ ≤ 1/sin α := by
    rw [(hasDerivAt_phase x).deriv,norm_eq_abs,abs_of_pos (div_pos α_sin (phase_den_pos _))]
    rw [div_le_div_iff₀ (phase_den_pos _) α_sin]
    simpa [sq] using phase_den_le x
  have B := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hasDerivAt_phase x).differentiableAt) H (mem_univ 0) (mem_univ v)
  simpa only [phase_zero,sub_zero,norm_eq_abs] using B

variable {E : ℕ → ℝ}

lemma norm_phase_div {x y : ℝ} (hy : 0 < y) : ‖phase (x/y)‖ ≤
    (1/sin α * |x|) * y⁻¹ := by
  apply (norm_phase _).trans
  rw [abs_div,abs_of_pos hy,← mul_div_assoc,div_eq_mul_inv _ y]

lemma phase_summable (ep : ∀ i, 0 < E i) (hs : Summable (fun n => (E n)⁻¹)) (r : ℝ) :
    Summable (fun i => phase (r / E i)) :=
  Summable.of_norm_bounded (hs.mul_left (1/sin α * |r|)) (fun i => norm_phase_div (ep i))

lemma continuous_phase_sum (ep : ∀ i, 0 < E i) (hs : Summable (fun n => (E n)⁻¹)) :
    Continuous (fun r : ℝ => ∑' i, phase (r / E i)) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  let R := |r| + 1
  have H : ContinuousOn (fun x : ℝ => ∑' i, phase (x / E i)) (Icc (-R) R) := by
    apply continuousOn_tsum (f := fun i x => phase (x / E i))
      (fun i => (continuous_phase.comp (continuous_id'.div_const (E i))).continuousOn)
      (hs.mul_left (1/sin α * R))
    intro n x hx
    apply (norm_phase_div (x := x) (ep n)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (div_pos one_pos α_sin).le)
      (inv_pos.mpr (ep n)).le
  exact H.continuousAt (Icc_mem_nhds (abs_lt.mp (show |r| < R by unfold R;linarith)).1
    (abs_lt.mp (show |r| < R by unfold R;linarith)).2)

end KiwiLean.R406
