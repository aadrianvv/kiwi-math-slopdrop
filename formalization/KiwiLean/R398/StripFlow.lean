import KiwiLean.R398.TransformDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Vertical line shift for a regular integrand

Integrals use the imaginary coordinate as the real variable. Vanishing
of the two horizontal edges is uniform over the entire strip, and the
two vertical integrals converge absolutely.
-/

namespace KiwiLean.R398.Arm.Transform

open Set Complex MeasureTheory Filter
open scoped Real Topology
noncomputable section

def point (u t : ℝ) : ℂ := u + t * I

@[simp] theorem point_re (u t : ℝ) : (point u t).re = u := by simp [point]
@[simp] theorem point_im (u t : ℝ) : (point u t).im = t := by simp [point]

theorem point_cont (u : ℝ) : Continuous (point u) := by unfold point;fun_prop

def Decays (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ strip, 3 ≤ |z.im| → ‖f z‖ * z.im ^ 2 ≤ C

theorem integrable_quadratic {f : ℝ → ℂ} {C : ℝ} (cp : 0 < C) (cont : Continuous f)
    (tail : ∀ t : ℝ, 3 ≤ |t| → ‖f t‖ * t^2 ≤ C) : Integrable f := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).exists_bound_of_continuousOn
    cont.continuousOn
  have bp : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by constructor <;> norm_num))
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul (2*C+10*B))
    cont.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖f t‖ ≤ (2*C+10*B) * (1+t^2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < 1+t^2)).mpr
  rcases le_total 3 |t| with high|low
  · have one : 1 ≤ t^2 := by nlinarith [sq_abs t]
    linarith only [bp,tail t high,mul_le_mul_of_nonneg_left one (norm_nonneg (f t))]
  · have nine : t^2 ≤ 9 := by nlinarith [sq_abs t,abs_nonneg t]
    have b := hB t (abs_le.mp low)
    linarith only [b,cp,mul_le_mul_of_nonneg_left nine (norm_nonneg (f t))]

theorem Decays.vertical {f : ℂ → ℂ} (dec : Decays f) (cont : ContinuousOn f strip)
    {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) : Integrable (fun t => f (point u t)) := by
  have inside (t : ℝ) : point u t ∈ strip := by unfold strip;simp [hu.1,hu.2]
  obtain ⟨C,cp,b⟩ := dec
  apply integrable_quadratic cp (cont.comp_continuous (point_cont u) inside)
  intro t high
  simpa only [point_im,Function.comp_apply] using b (point u t) (inside t) (by rwa [point_im])

def horizontal (f : ℂ → ℂ) (t : ℝ) : ℂ := ∫ u in (-1:ℝ)..1, f (point u t)

theorem Decays.horizontal_zero {f : ℂ → ℂ} (dec : Decays f) {g : ℝ → ℝ}
    (scale : ∀ t, |g t| = |t|) :
    Tendsto (fun t => horizontal f (g t)) atTop (𝓝 0) := by
  obtain ⟨C,_,bound⟩ := dec
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_div_atTop (2*C))
  filter_upwards [eventually_ge_atTop (3:ℝ)] with t ht
  have sq : (g t)^2 = t^2 := by rw [← sq_abs,scale,sq_abs]
  have step : ∀ u ∈ uIoc (-1:ℝ) 1, ‖f (point u (g t))‖ ≤ C / t^2 := by
    intro u hu
    have rr : point u (g t) ∈ strip := by
      change (point u (g t)).re ∈ Icc (-1:ℝ) 1
      rw [point_re,← uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact uIoc_subset_uIcc hu
    have hi : 3 ≤ |(point u (g t)).im| := by rw [point_im,scale];exact ht.trans (le_abs_self t)
    apply (le_div_iff₀ (pow_pos (by linarith : 0 < t) 2)).mpr
    simpa only [point_im,sq] using bound _ rr hi
  refine (intervalIntegral.norm_integral_le_of_norm_le_const step).trans ?_
  norm_num
  apply le_of_eq
  ring

def vertical (f : ℂ → ℂ) (u : ℝ) := ∫ t : ℝ, f (point u t)

theorem line_shift {f : ℂ → ℂ} (d : DifferentiableOn ℂ f strip) (dec : Decays f) :
    vertical f 1 = vertical f (-1) := by
  let v : ℝ → ℝ → ℂ := fun u t => ∫ y in -t..t, f (point u y)
  have limit (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : Tendsto (v u) atTop (𝓝 (vertical f u)) :=
    intervalIntegral_tendsto_integral (dec.vertical d.continuousOn hu)
      tendsto_neg_atTop_atBot tendsto_id
  have eq (t : ℝ) : horizontal f (-t) - horizontal f t + I * v 1 t - I * v (-1) t = 0 := by
    have rectangle := integral_boundary_rect_eq_zero_of_differentiableOn f (point (-1) (-t)) (point 1 t)
      (d.mono (by
        intro z hz
        rw [mem_reProdIm,point_re,point_re,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
        exact hz.1))
    simp only [point_re,point_im,smul_eq_mul] at rectangle
    exact rectangle
  have l := (((dec.horizontal_zero (g := fun t => -t) (fun _ => abs_neg _)).sub
    (dec.horizontal_zero (g := id) (fun _ => rfl))).add
      ((limit 1 (by constructor <;> norm_num)).const_mul I)).sub
      ((limit (-1) (by constructor <;> norm_num)).const_mul I)
  have other : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0) := tendsto_const_nhds
  have z := tendsto_nhds_unique l (other.congr (fun t => (eq t).symm))
  rw [sub_self,zero_add,sub_eq_zero] at z
  exact mul_left_cancel₀ I_ne_zero z

end
end KiwiLean.R398.Arm.Transform
