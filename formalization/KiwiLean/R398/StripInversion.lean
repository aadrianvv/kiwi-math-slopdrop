import KiwiLean.R398.StripFlow
import Mathlib.Analysis.Fourier.Inversion

/-!
# Bilateral inversion in the transform convention of §7

The frequency is Im s, not Im s / (2π). The factor 2π in the
unnormalized line integral follows from real Fourier inversion.
-/

namespace KiwiLean.R398.Arm.Transform

open Set Complex MeasureTheory Filter
open scoped Real Topology FourierTransform
noncomputable section

def phase (x : ℝ) (s : ℂ) : ℂ := exp (s * x)

theorem norm_phase (x : ℝ) (s : ℂ) : ‖phase x s‖ = Real.exp (s.re*x) := by
  simp [phase,norm_exp]

theorem norm_phase_point (x u t : ℝ) : ‖phase x (point u t)‖ = Real.exp (u*x) := by
  rw [norm_phase,point_re]

theorem phase_differentiable (x : ℝ) : Differentiable ℂ (phase x) := by unfold phase;fun_prop

def back (F : ℂ → ℂ) (x : ℝ) := vertical (fun s => phase x s * F s) 1

def tilt (q : ℝ → ℂ) (x : ℝ) : ℂ := exp (-x) * q x

def laplace (q : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x : ℝ, exp (-s * x) * q x

theorem fourier_tilt (q : ℝ → ℂ) (u : ℝ) :
    𝓕 (tilt q) u = laplace q (point 1 (2*π*u)) := by
  rw [Real.fourier_real_eq_integral_exp_smul,laplace]
  congr 1
  funext x
  rw [smul_eq_mul,tilt,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold point
  push_cast
  ring

theorem invert {q : ℝ → ℂ} {F : ℂ → ℂ}
    (cq : Continuous q) (iq : Integrable (tilt q))
    (eq : ∀ t : ℝ, laplace q (point 1 t) = F (point 1 t))
    (iF : Integrable (fun t => F (point 1 t))) (x : ℝ) :
    back F x = (2*π : ℂ) * q x := by
  have tau : (0:ℝ) < 2*π := by positivity
  have ft : 𝓕 (tilt q) = fun u => F (point 1 (2*π*u)) := funext fun u =>
    (fourier_tilt q u).trans (eq _)
  have it : Integrable (𝓕 (tilt q)) := by
    rw [ft]
    exact iF.comp_mul_left' tau.ne'
  have ct : Continuous (tilt q) := by unfold tilt;fun_prop
  have step := iq.fourierInv_fourier_eq it (ct.continuousAt (x := x))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,ft] at step
  let g : ℝ → ℂ := fun t => phase x (point 1 t) * F (point 1 t)
  have h : (∫ u : ℝ, g (2*π*u)) = q x := by
    calc
      _ = exp x * ∫ u : ℝ, exp (((-2 * π * u * -x : ℝ) : ℂ) * I) •
          F (point 1 (2*π*u)) := by
            rw [← integral_const_mul]
            congr 1
            funext u
            dsimp [g,phase,point]
            rw [← mul_assoc,← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = q x := by rw [step,tilt,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr tau),Complex.real_smul,
    ofReal_inv,ofReal_mul,ofReal_ofNat] at h
  have ne : (2*π:ℂ) ≠ 0 := by exact_mod_cast tau.ne'
  rw [← h,mul_inv_cancel_left₀ ne]
  rfl

theorem integrable_phase {F : ℂ → ℂ} {u : ℝ}
    (iF : Integrable (fun t => F (point u t))) (x : ℝ) :
    Integrable (fun t => phase x (point u t) * F (point u t)) := by
  have c : Continuous (fun t => phase x (point u t)) :=
    (phase_differentiable x).continuous.comp (point_cont u)
  apply Integrable.mono' (iF.norm.const_mul (Real.exp (u*x)))
    (c.aestronglyMeasurable.mul iF.aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  change ‖phase x (point u t) * F (point u t)‖ ≤ _
  rw [norm_mul,norm_phase_point]

end
end KiwiLean.R398.Arm.Transform
