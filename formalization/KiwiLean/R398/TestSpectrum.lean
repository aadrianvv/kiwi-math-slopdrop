import KiwiLean.R398.StripRemainder

/-!
# Rational test spectrum

For the one-sided test exp(-2t)(1-exp(-t))ⁿ, its bilateral transform
has n+1 linear factors. The sixth power supplies the vertical decay
needed against the fourth-degree error in (14).
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Complex MeasureTheory
open scoped Real
noncomputable section

def spectrum : ℕ → ℂ → ℂ
  | 0, s => (2-s)⁻¹
  | n+1, s => (n+1 : ℂ) * spectrum n s / (n+3-s)

theorem shift_ne (n : ℕ) {s : ℂ} (lo : s.re ≤ 1) : (n+3:ℂ)-s ≠ 0 := by
  intro eq
  have e := congrArg Complex.re eq
  simp at e
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem spectrum_shift (n : ℕ) {s : ℂ} (lo : s.re ≤ 1) :
    spectrum n (s-1) * (n+3-s) = (2-s) * spectrum n s := by
  have less : (s-1).re ≤ 1 := by rw [sub_re,one_re];linarith
  induction n with
  | zero =>
    have ne : 2-s ≠ 0 := by
      intro eq
      have e := congrArg Complex.re eq
      simp at e
      linarith
    have ne' : 2-(s-1) ≠ 0 := by
      rw [show (2:ℂ)-(s-1) = ((0:ℕ):ℂ)+3-s by push_cast;ring]
      exact shift_ne 0 lo
    rw [spectrum,spectrum,show ((0:ℕ):ℂ)+3-s = 2-(s-1) by push_cast;ring,
      inv_mul_cancel₀ ne',mul_inv_cancel₀ ne]
  | succ n ih =>
    rw [spectrum,spectrum,Nat.cast_succ,show (n:ℂ)+1+3-s = n+3-(s-1) by ring,
      div_mul_cancel₀ _ (shift_ne _ less)]
    rw [← mul_div_assoc]
    apply (eq_div_iff (shift_ne n lo)).mpr
    linear_combination ((n:ℂ)+1)*ih

theorem spectrum_diff (n : ℕ) {s : ℂ} (lo : s.re ≤ 1) :
    spectrum n s - spectrum n (s-1) = spectrum (n+1) s := by
  rw [spectrum]
  apply (eq_div_iff (shift_ne _ lo)).mpr
  linear_combination -(spectrum_shift n lo)

theorem spectrum_diffOn (n : ℕ) : DifferentiableOn ℂ (spectrum n) strip := by
  induction n with
  | zero =>
    have d : DifferentiableOn ℂ (fun s : ℂ => 2-s) strip := by fun_prop
    exact d.inv (fun _ hs => two_sub_ne hs)
  | succ n ih =>
    have d : DifferentiableOn ℂ (fun s : ℂ => (n:ℂ)+3-s) strip := by fun_prop
    exact (ih.const_mul _).div d (fun _ hs => shift_ne n hs.2)

theorem spectrum_pos (n : ℕ) : ∃ c : ℝ, 0 < c ∧ spectrum n pole = c := by
  induction n with
  | zero =>
    refine ⟨(2+armExponent)⁻¹,by unfold armExponent;positivity,?_⟩
    simp [spectrum,pole,sub_neg_eq_add]
  | succ n ih =>
    obtain ⟨c,cp,h⟩ := ih
    refine ⟨((n:ℝ)+1)*c/(n+3+armExponent),by unfold armExponent;positivity,?_⟩
    rw [spectrum,h];simp [pole,sub_neg_eq_add]

theorem spectrum_bound (n : ℕ) {z : ℂ} (high : 0 < |z.im|) :
    ‖spectrum n z‖ * |z.im|^(n+1) ≤ n.factorial := by
  induction n with
  | zero =>
    have h : |z.im| ≤ ‖2-z‖ := by simpa using abs_im_le_norm (2-z)
    rw [spectrum,norm_inv,pow_one,Nat.factorial_zero,Nat.cast_one]
    rw [inv_mul_le_iff₀ (high.trans_le h),mul_one]
    exact h
  | succ n ih =>
    have h : |z.im| ≤ ‖(n:ℂ)+3-z‖ := by simpa using abs_im_le_norm ((n:ℂ)+3-z)
    rw [spectrum,norm_div,norm_mul,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
      rw [← Nat.cast_one,← Nat.cast_add,Complex.norm_natCast];simp,
      pow_succ _ (n+1),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [div_mul_eq_mul_div,div_le_iff₀ (high.trans_le h)]
    have step := mul_le_mul ih h high.le (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (n:ℝ)+1)]

theorem spectrum_decay : Decays (spectrum 6) := by
  refine ⟨((6:ℕ).factorial : ℝ),by positivity,?_⟩
  intro z _ high
  have p := spectrum_bound 6 (by linarith : 0 < |z.im|)
  rw [← sq_abs]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ |z.im|) (by decide : 2 ≤ 6+1)) (norm_nonneg _)).trans p

theorem spectrum_vertical : Integrable (fun t => spectrum 6 (point 1 t)) :=
  spectrum_decay.vertical (spectrum_diffOn 6).continuousOn (by constructor <;> norm_num)

end
end KiwiLean.R398.Arm.Transform
