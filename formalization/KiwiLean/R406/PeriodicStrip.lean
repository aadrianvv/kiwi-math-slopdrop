import KiwiLean.R406.Sublinear
import KiwiLean.R406.DiskChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A holomorphic function on a strip slightly wider than one imaginary
period descends through the exponential. Subcritical growth eliminates
all nonconstant Laurent modes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

def turn : ℂ := 2 * π * Complex.I

lemma turn_im : turn.im = 2*π := by simp [turn]

lemma turn_exp : Complex.exp turn = 1 := Complex.exp_two_pi_mul_I

variable {F : ℂ → ℂ} {b : ℝ}

theorem log_lift (wide : π < b) (thin : b ≤ 2*π)
    (period : ∀ z ∈ strip b, z + turn ∈ strip b → F (z+turn) = F z)
    {z : ℂ} (hz : z ∈ strip b) : F (Complex.log (Complex.exp z)) = F z := by
  have H := abs_lt.mp (show |z.im| < b from hz)
  rcases le_or_gt z.im (-π) with l | l
  · have L : -π < (z+turn).im ∧ (z+turn).im ≤ π := by
      rw [Complex.add_im,turn_im]
      exact ⟨by linarith [pi_pos],by linarith⟩
    have e : Complex.exp (z+turn) = Complex.exp z := by rw [Complex.exp_add,turn_exp,mul_one]
    rw [←e,Complex.log_exp L.1 L.2]
    exact period z hz (abs_lt.mpr ⟨(neg_lt_neg wide).trans L.1,L.2.trans_lt wide⟩)
  rcases le_or_gt z.im π with h | h
  · rw [Complex.log_exp l h]
  · have L : -π < (z-turn).im ∧ (z-turn).im ≤ π := by
      rw [Complex.sub_im,turn_im]
      exact ⟨by linarith,by linarith [pi_pos]⟩
    have e : Complex.exp (z-turn) = Complex.exp z := by rw [Complex.exp_sub,turn_exp,div_one]
    rw [←e,Complex.log_exp L.1 L.2]
    exact (period (z-turn) (abs_lt.mpr ⟨(neg_lt_neg wide).trans L.1,L.2.trans_lt wide⟩)
      (by rwa [sub_add_cancel])).symm.trans (by rw [sub_add_cancel])

theorem diff_log_descent (wide : π < b)
    (diff : DifferentiableOn ℂ F (strip b))
    (lift : ∀ z ∈ strip b, F (Complex.log (Complex.exp z)) = F z)
    (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ (fun z => F (Complex.log z)) w := by
  let G (z : ℂ) := Complex.log (z / w) + Complex.log w
  have D : DifferentiableAt ℂ G w :=
    ((differentiableAt_id.div_const w).clog
      (by simp [hw,Complex.one_mem_slitPlane])).add_const _
  have P : G w ∈ strip b := by
    simp only [G,div_self hw,Complex.log_one,zero_add]
    change |(Complex.log w).im| < b
    rw [Complex.log_im]
    exact (Complex.abs_arg_le_pi w).trans_lt wide
  have J := (diff.differentiableAt ((strip_open b).mem_nhds P)).comp w D
  apply J.congr_of_eventuallyEq
  filter_upwards [D.continuousAt.eventually ((strip_open b).mem_nhds P),
    eventually_ne_nhds hw] with z hz nz
  have E := lift (G z) hz
  have B : Complex.exp (G z) = z := by
    unfold G
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero nz hw),
      Complex.exp_log hw,div_mul_cancel₀ _ hw]
  rwa [B] at E

theorem periodic_rigid (wide : π < b) (thin : b ≤ 2*π)
    (diff : DifferentiableOn ℂ F (strip b))
    (period : ∀ z ∈ strip b, z + turn ∈ strip b → F (z+turn) = F z)
    {M s : ℝ} (sl : s < 1)
    (bound : ∀ z : ℂ, |z.im| ≤ π → ‖F z‖ ≤ M * exp (s * |z.re|)) :
    ∀ z ∈ strip b, F z = F 0 := by
  have H := fun z hz => log_lift wide thin period (z := z) hz
  obtain ⟨c,hc⟩ := punctured_rigid sl (diff_log_descent wide diff H)
    (M := M) (fun z _ => by
      simpa only [Complex.log_re] using bound (Complex.log z) (by rw [Complex.log_im];exact Complex.abs_arg_le_pi z))
  have C (z : ℂ) (hz : z ∈ strip b) : F z = c :=
    (H z hz).symm.trans (hc _ (Complex.exp_ne_zero _))
  exact fun z hz => (C z hz).trans (C 0 (by simp [strip,pi_pos.trans wide])).symm

end Scaling
end KiwiLean.R406
