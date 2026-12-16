import KiwiLean.R398.ResidueCarrier

/-!
# Removing the pole before moving the contour

For any holomorphic test transform H with quadratic decay, subtract
an explicit, integrable carrier. The remainder is holomorphic on the
strip, including at the former pole, and its inverse transform is
bounded by a constant times exp(-x) on the positive half-line.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory Filter
open scoped Real
noncomputable section

def coefficient (H : ℂ → ℂ) : ℂ := H pole * residue

def remove (H : ℂ → ℂ) : ℂ → ℂ :=
  dslope (fun s => H s * regular s - coefficient H * ((2-pole)/(2-s))) pole

def model (H : ℂ → ℂ) (s : ℂ) : ℂ := H s * transform s

theorem remove_differentiable {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H strip) :
    DifferentiableOn ℂ (remove H) strip := by
  apply (Complex.differentiableOn_dslope pole_mem).mpr
  have a : DifferentiableOn ℂ (fun s : ℂ => 2-s) strip := by fun_prop
  have b : DifferentiableOn ℂ (fun _ : ℂ => 2-pole) strip := by fun_prop
  have c : DifferentiableOn ℂ (fun _ : ℂ => coefficient H) strip := by fun_prop
  exact (hd.mul regular_differentiable).sub (c.mul (b.div a fun _ hs => two_sub_ne hs))

theorem remove_eq {H : ℂ → ℂ} {s : ℂ} (hs : s ∈ strip) (ne : s ≠ pole) :
    remove H s = model H s - coefficient H * carrier s := by
  have a := two_sub_ne hs
  have b := sub_ne_zero.mpr ne
  have p := two_sub_ne (show pole ∈ strip from mem_of_mem_nhds pole_mem)
  rw [remove,dslope_of_ne _ ne,slope_def_field,regular_pole,div_self p,mul_one,
    show H pole * residue - coefficient H = 0 from sub_self _,sub_zero,
    regular_eq ne,carrier_frac hs ne,model]
  field_simp

theorem remove_decay {H : ℂ → ℂ} (dec : Decays H) : Decays (remove H) := by
  obtain ⟨C,cp,hc⟩ := dec
  obtain ⟨B,bp,hb⟩ := carrier_decay
  refine ⟨C+‖coefficient H‖*B,by positivity,?_⟩
  intro z hz high
  have ne : z ≠ pole := fun h => by rw [h,pole_im,abs_zero] at high;linarith
  rw [remove_eq hz ne,model]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,add_mul,mul_assoc ‖coefficient H‖]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hb z hz high) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    (transform_high hz.1 high)) (sq_nonneg _)).trans (hc z hz high)

theorem weighted_decay {f : ℂ → ℂ} (dec : Decays f) {x : ℝ} (xp : 0 ≤ x) :
    Decays (fun s => phase x s * f s) := by
  obtain ⟨C,cp,hc⟩ := dec
  refine ⟨Real.exp x * C,by positivity,?_⟩
  intro z hz high
  rw [norm_mul,norm_phase,mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_left xp hz.2)) (hc z hz high)
    (by positivity) (Real.exp_pos _).le

theorem regular_estimate {f : ℂ → ℂ} (d : DifferentiableOn ℂ f strip) (dec : Decays f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → ‖back f x‖ ≤ B * Real.exp (-x) := by
  let B := ∫ t : ℝ, ‖f (point (-1) t)‖
  have nn : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨B+1,by positivity,?_⟩
  intro x xp
  have diff : DifferentiableOn ℂ (fun s => phase x s * f s) strip :=
    (phase_differentiable x).differentiableOn.mul d
  rw [back,line_shift diff (weighted_decay dec xp),vertical]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [norm_mul,norm_phase_point,neg_one_mul]
  rw [integral_const_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold B;linarith) (Real.exp_pos _).le

theorem model_vertical {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H strip) (dec : Decays H) :
    Integrable (fun t => model H (point 1 t)) := by
  have rem := (remove_decay dec).vertical (remove_differentiable hd).continuousOn
    (u := 1) (by constructor <;> norm_num)
  have eq (t : ℝ) : model H (point 1 t) =
      remove H (point 1 t) + coefficient H * carrier (point 1 t) := by
    have ne : point 1 t ≠ pole := fun h => by
      have u := congrArg Complex.re h
      rw [point_re,pole_re] at u
      norm_num at u
    rw [remove_eq (by simp [strip]) ne,sub_add_cancel]
  simp_rw [eq]
  exact rem.add (carrier_vertical.const_mul _)

theorem model_estimate {H : ℂ → ℂ} (hd : DifferentiableOn ℂ H strip) (dec : Decays H) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x →
      ‖back (model H) x - coefficient H * ((2*π:ℂ) * exp (pole*x))‖ ≤ B * Real.exp (-x) := by
  obtain ⟨B,bp,bound⟩ := regular_estimate (remove_differentiable hd) (remove_decay dec)
  refine ⟨B,bp,?_⟩
  intro x xp
  rw [← back_carrier xp]
  suffices eq : back (model H) x - coefficient H * back carrier x = back (remove H) x by
    rw [eq]
    exact bound x xp
  unfold back vertical
  rw [← integral_const_mul,← integral_sub (integrable_phase (model_vertical hd dec) x)
    ((integrable_phase carrier_vertical x).const_mul _)]
  congr 1
  funext t
  have ne : point 1 t ≠ pole := fun h => by
    have u := congrArg Complex.re h
    rw [point_re,pole_re] at u
    norm_num at u
  dsimp only
  rw [remove_eq (by simp [strip]) ne]
  ring

end
end KiwiLean.R398.Arm.Transform
