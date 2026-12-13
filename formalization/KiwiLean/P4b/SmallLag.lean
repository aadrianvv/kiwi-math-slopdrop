import KiwiLean.P4b.TailBounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Regular coordinates for the covariance at zero. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def sh (x : ℝ) : ℝ := dslope sinh 0 x

@[simp] theorem sh_zero : sh 0 = 1 := by
  rw [sh, dslope_same, (Real.hasDerivAt_sinh _).deriv, cosh_zero]

@[fun_prop] theorem continuous_sh : Continuous sh := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact continuousAt_dslope_same.mpr ((Real.hasDerivAt_sinh _).differentiableAt)
  exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_sinh.continuousAt

theorem sh_mul (x : ℝ) : x * sh x = sinh x := by
  simpa only [sh, Real.sinh_zero, sub_zero, smul_eq_mul] using sub_smul_dslope sinh 0 x

def CH (h t : ℝ) := h^2/2 * sh (h*t/2)^2
def SH (h t : ℝ) := h * sh (h*t)
def pole (t : ℝ) := 2*sinh (t/2)
def part (h t : ℝ) := (pole t)^(2*h)
def gapQuot (h t : ℝ) :=
  (2*CH (1+h) t - (4+4*h)*CH h t - sh (t/2)^2 * part h t) / (2+4*h)

theorem ch_id (h t : ℝ) : cosh (h*t) = 1 + t^2 * CH h t := by
  have he := Real.cosh_two_mul (h*t/2)
  rw [show 2*(h*t/2) = h*t by ring, Real.cosh_sq, ← sh_mul] at he
  rw [he]
  unfold CH
  ring

theorem sh_id (h t : ℝ) : sinh (h*t) = t * SH h t := by
  rw [← sh_mul]
  unfold SH
  ring

theorem pole_id (t : ℝ) : pole t = t * sh (t/2) := by
  rw [pole, ← sh_mul]
  ring

theorem power_id {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    (pole t)^(2+2*h) = t^2 * sh (t/2)^2 * part h t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [pole, Real.zero_rpow (show 2+2*h ≠ 0 by positivity)]
  have he : 0 < pole t := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  rw [Real.rpow_add he, Real.rpow_two, pole_id, mul_pow, part, pole_id]

theorem gap_identity {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    1 - R h t = t^2 * gapQuot h t := by
  rw [R_formula hh ht, ch_id, ch_id, ← pole, power_id hh ht]
  unfold gapQuot
  field_simp
  ring

theorem gap_origin {h : ℝ} (hh : 0 < h) :
    gapQuot h 0 = (1-h^2)/2 := by
  simp [gapQuot, CH, part, pole, Real.zero_rpow (show 2*h ≠ 0 by positivity)]
  field_simp
  ring

theorem part_continuous {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun z : ℝ × ℝ ↦ part z.1 z.2) p := by
  unfold part pole
  exact ContinuousAt.rpow (by fun_prop) (by fun_prop) (.inr (by positivity))

theorem gap_continuous {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContinuousAt (fun z : ℝ × ℝ ↦ gapQuot z.1 z.2) p := by
  have := part_continuous hp
  unfold gapQuot CH
  fun_prop (disch := positivity)

#print axioms gap_identity
#print axioms gap_origin
#print axioms gap_continuous
end
end KiwiLean.P4b
