import KiwiLean.P4a.DipCover
import KiwiLean.P4a.KernelImpulse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A negative quartic with a double zero at each endpoint. Its image under
(D+a) is a trajectory of the driven fast coordinate. Integrating once more
with the slow exponential recovers the quartic exactly. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

def pit (t x : ℝ) := -((x*(t-x))^2)
def slope (t x : ℝ) := -2 * (x*(t-x)) * (t-2*x)
def curvature (t x : ℝ) := -2 * (t-2*x)^2 + 4*(x*(t-x))

theorem pit_deriv (t x : ℝ) : HasDerivAt (pit t) (slope t x) x := by
  have h := ((((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub t)).pow 2).neg)
  convert h using 1
  · rfl
  simp only [slope,Pi.mul_apply]
  ring

theorem slope_deriv (t x : ℝ) : HasDerivAt (slope t) (curvature t x) x := by
  have h := (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub t)).const_mul (-2)).mul
    (((hasDerivAt_id' x).const_mul 2).const_sub t)
  convert h using 1
  · rfl
  simp only [curvature,Pi.mul_apply]
  ring

theorem pit_dip (t : ℝ) {c : ℝ} (hc : 0 < c) : Dip t (fun x ↦ c * pit t x) where
  cont := by unfold pit; fun_prop
  start := by simp [pit]
  finish := by simp [pit]
  nonpos x := mul_nonpos_of_nonneg_of_nonpos hc.le (neg_nonpos.mpr (sq_nonneg _))
  neg x hx := mul_neg_of_pos_of_neg hc
    (neg_neg_of_pos (sq_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2))))

def drive (l : ℝ) (v v' : ℝ → ℝ) (r : ℝ) := (v' r + l * v r)/√(2*l)

variable {v v' g : ℝ → ℝ} {a l : ℝ}

theorem flow_fast (hl : 0 < l) (hv : ∀ r, HasDerivAt v (v' r) r)
    (hw : Continuous v') (hz : v 0 = 0) (x : ℝ) :
    (∫ r in 0..x, impulse l (x-r) * drive l v v' r) = v x := by
  let F := fun r ↦ exp (-l*(x-r)) * v r
  have he (r : ℝ) : HasDerivAt F (impulse l (x-r) * drive l v v' r) r := by
    have h := ((((hasDerivAt_id' r).const_sub x).const_mul (-l)).exp).mul (hv r)
    convert h using 1
    unfold impulse drive
    have hs : √(2*l) ≠ 0 := by positivity
    field_simp
    ring
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun r ↦ (hv r).continuousAt
  have hi : Continuous (fun r ↦ impulse l (x-r) * drive l v v' r) := by
    unfold impulse drive
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ he r) (hi.intervalIntegrable _ _)]
  simp [F,hz]

theorem flow_slow (ha : 0 < a) (hl : a < l) (hv : ∀ r, HasDerivAt v (v' r) r)
    (hw : Continuous v') (hg : ∀ r, HasDerivAt g (v r - a*g r) r)
    (hv₀ : v 0 = 0) (hg₀ : g 0 = 0) (x : ℝ) :
    (∫ r in 0..x, response a l (x-r) * drive l v v' r) = g x := by
  let F := fun r ↦ (exp (-a*(x-r)) - exp (-l*(x-r)))/(l-a) * v r + exp (-a*(x-r))*g r
  have he (r : ℝ) : HasDerivAt F (response a l (x-r) * drive l v v' r) r := by
    have h₀ := (((hasDerivAt_id' r).const_sub x).const_mul (-a)).exp
    have h₁ := (((hasDerivAt_id' r).const_sub x).const_mul (-l)).exp
    have h := ((((h₀.sub h₁).div_const (l-a)).mul (hv r))).add (h₀.mul (hg r))
    convert h using 1
    simp only [response,drive,Pi.sub_apply]
    have hp := ha.trans hl
    have hs : √(2*l) ≠ 0 := by positivity
    have hd := (sub_pos.mpr hl).ne'
    field_simp
    ring
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun r ↦ (hv r).continuousAt
  have hi : Continuous (fun r ↦ response a l (x-r) * drive l v v' r) := by
    unfold response drive
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ he r) (hi.intervalIntegrable _ _)]
  simp [F,hv₀,hg₀]

#print axioms pit_deriv
#print axioms slope_deriv
#print axioms pit_dip
#print axioms flow_fast
#print axioms flow_slow
end
end KiwiLean.P4a
