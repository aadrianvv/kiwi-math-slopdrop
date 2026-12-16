import KiwiLean.R398.TestSpectrum
import KiwiLean.R398.WiredWeight

/-!
# A one-sided test with an exact inversion formula

For this argument compact support to the right is unnecessary: the
comparison in §8 only needs boundedness and vanishing far to the left.
A sixth-order zero at the origin and an exponential right tail suffice
for (14). The transform and its integrability follow by finite
differences of elementary exponential integrals.
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory
open scoped Real
noncomputable section

def window (x : ℝ) : ℝ := Real.exp (-2*x) * (max (1 - Real.exp (-x)) 0)^6

theorem window_neg {x : ℝ} (h : x ≤ 0) : window x = 0 := by
  have le : 1 - Real.exp (-x) ≤ 0 := sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))
  rw [window,max_eq_right le]
  norm_num

theorem window_valid : Window window := by
  refine ⟨?_,fun _ h => window_neg (by linarith)⟩
  intro t
  rcases le_total t 0 with tn|tp
  · rw [window_neg tn]
    exact ⟨le_rfl,zero_le_one⟩
  have b : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have f : max (1 - Real.exp (-t)) 0 ≤ 1 :=
    max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one
  unfold window
  exact ⟨by positivity,(mul_le_of_le_one_left (by positivity) b).trans (pow_le_one₀ (le_max_right _ _) f)⟩

def raw (n : ℕ) (s : ℂ) (x : ℝ) : ℂ := exp ((2-s)*x) * (1-exp x)^n

theorem raw_succ (n : ℕ) (s : ℂ) :
    raw (n+1) s = fun x => raw n s x - raw n (s-1) x := by
  funext x
  unfold raw
  rw [pow_succ,show (2-(s-1))*(x:ℂ) = (2-s)*x + x by ring,Complex.exp_add]
  ring

theorem raw_integral (n : ℕ) {s : ℂ} (lo : s.re ≤ 1) :
    IntegrableOn (raw n s) (Iic 0) ∧ (∫ x in Iic (0:ℝ), raw n s x) = spectrum n s := by
  induction n generalizing s with
  | zero =>
    have p : 0 < (2-s).re := by simp;linarith
    have e : raw 0 s = fun x : ℝ => exp ((2-s)*x) := by ext x;simp [raw]
    rw [e]
    refine ⟨integrableOn_exp_mul_complex_Iic p 0,?_⟩
    rw [integral_exp_mul_complex_Iic p,ofReal_zero,mul_zero,Complex.exp_zero,one_div,spectrum]
  | succ n ih =>
    obtain ⟨a,ia⟩ := ih lo
    obtain ⟨b,ib⟩ := ih (s := s-1) (by rw [sub_re,one_re];linarith)
    rw [raw_succ]
    refine ⟨a.sub b,?_⟩
    rw [integral_sub a b,ia,ib,spectrum_diff n lo]

def reflected (x : ℝ) : ℂ := window (-x)

theorem reflected_cont : Continuous reflected := by unfold reflected window;fun_prop

theorem reflected_formula {s : ℂ} (lo : s.re ≤ 1) :
    Integrable (fun x : ℝ => exp (-s*x) * reflected x) ∧
      laplace reflected s = spectrum 6 s := by
  let f : ℝ → ℂ := fun x => exp (-s*x) * reflected x
  have left : EqOn f (raw 6 s) (Iic 0) := by
    intro x h
    have le : 0 ≤ 1 - Real.exp x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr h)
    unfold f reflected window raw
    rw [neg_neg,max_eq_left le]
    push_cast
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have right : EqOn f (fun _ => (0:ℂ)) (Ioi 0) := by
    intro x h
    simp [f,reflected,window_neg (neg_nonpos.mpr (le_of_lt h))]
  obtain ⟨a,b⟩ := raw_integral 6 lo
  have li := (integrableOn_congr_fun left measurableSet_Iic).mpr a
  have ri : IntegrableOn f (Ioi 0) := (integrableOn_congr_fun right measurableSet_Ioi).mpr (integrable_zero _ _ _)
  constructor
  · have all := li.union ri
    rw [Iic_union_Ioi,integrableOn_univ] at all
    exact all
  · change (∫ x, f x) = _
    rw [← intervalIntegral.integral_Iic_add_Ioi li ri,setIntegral_congr_fun measurableSet_Iic left,
      setIntegral_congr_fun measurableSet_Ioi right,b,integral_zero,add_zero]

theorem back_spectrum (x : ℝ) : back (spectrum 6) x = (2*π:ℂ) * (window (-x) : ℂ) := by
  have ti : Integrable (tilt reflected) := by
    have i := (reflected_formula (s := 1) (by simp)).1
    unfold tilt
    simpa using i
  exact invert reflected_cont ti (fun t => (reflected_formula (point_re 1 t).le).2)
    spectrum_vertical x

end
end KiwiLean.R398.Arm.Transform
