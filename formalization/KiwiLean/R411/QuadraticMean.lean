import KiwiLean.R411.TerminalTaylor
import KiwiLean.R411.SecondSplice

/-! # Chebyshev mean bound with a quadratic correction -/
namespace KiwiLean.R411.Terminal
open Set Polynomial Polynomial.Chebyshev
open Spline (sigma eval_iterated_deriv)

variable {m : ℕ} {a b c M : ℝ} {F : ℝ → ℝ}

theorem quadratic_mean (hm : 0 < m) (hf : ContDiff ℝ m F)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |F t| ≤ 1) (hb : 0 ≤ b)
    (hv : ∀ t ∈ Icc (-1:ℝ) 1, M ≤ iteratedDeriv m F t + b*t^2 + c*t) :
    M ≤ sigma m + (b+|c|)/(2*((m:ℝ)+1)) + b/(2*(m+1)*(m+2)) := by
  let G := fun t => (2*b/sigma (m+2))*(T ℝ (m+2:ℕ)).eval t
  let H := fun t => (c/sigma (m+1))*(T ℝ (m+1:ℕ)).eval t
  have hs : 0 < sigma m := by unfold sigma; positivity
  have hs1 : 0 < sigma (m+1) := by unfold sigma; positivity
  have hs2 : 0 < sigma (m+2) := by unfold sigma; positivity
  have hg : ContDiff ℝ m G := contDiff_const.mul (Alternation.smooth_eval _ _)
  have hh : ContDiff ℝ m H := contDiff_const.mul (Alternation.smooth_eval _ _)
  have hbound (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      |F x + G x + H x| ≤ 1 + 2*b/sigma (m+2) + |c|/sigma (m+1) := by
    have hb' : |G x| ≤ 2*b/sigma (m+2) := by
      unfold G
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*b/sigma (m+2))]
      exact mul_le_of_le_one_right (by positivity) (T_bound _ hx)
    have hc' : |H x| ≤ |c|/sigma (m+1) := by
      unfold H
      rw [abs_mul,abs_div,abs_of_pos hs1]
      exact mul_le_of_le_one_right (by positivity) (T_bound _ hx)
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (hu _ hx) hb')) hc')
  obtain ⟨t,ht,ht'⟩ := mean_le hm ((hf.add hg).add hh) hbound
  erw [iteratedDeriv_add (hf.add hg).contDiffAt hh.contDiffAt] at ht'
  erw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt] at ht'
  unfold G H at ht'
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,eval_iterated_deriv,
    eval_iterated_deriv] at ht'
  dsimp only at ht'
  have h1 : (derivative^[m] (T ℝ (m+2:ℕ))).eval t =
      sigma (m+2)*(t^2/2 - 1/(4*((m:ℝ)+1))) := by
    have hh := quadratic_eval (show 0 < m+1 by omega) t
    rw [show ((m+1:ℕ):ℝ) = (m:ℝ)+1 by simp] at hh
    exact hh
  have h2 : (derivative^[m] (T ℝ (m+1:ℕ))).eval t = sigma (m+1)*t :=
    penultimate_eval (Nat.succ_pos m) t
  rw [h1,h2,show 2*b/sigma (m+2)*(sigma (m+2)*(t^2/2 - 1/(4*((m:ℝ)+1)))) =
    b*t^2 - b/(2*(m+1)) by field_simp; ring,
    show c/sigma (m+1)*(sigma (m+1)*t) = c*t by field_simp] at ht'
  have he : (1 + 2*b/sigma (m+2) + |c|/sigma (m+1))*sigma m =
      sigma m + |c|/(2*((m:ℝ)+1)) + b/(2*(m+1)*(m+2)) := by
    rw [sigma_step (Nat.succ_pos m),sigma_step hm,Nat.cast_add_one]
    field_simp
    ring
  rw [he] at ht'
  rw [add_div]
  linarith only [hv _ ht,ht']

theorem quadratic_abs_mean (hm : 0 < m) (hf : ContDiff ℝ m F)
    (hu : ∀ t ∈ Icc (-1:ℝ) 1, |F t| ≤ 1) (hb : 0 ≤ b)
    (hv : ∀ s : ℝ, |s| = 1 → ∃ z, |z| ≤ c ∧
      ∀ t ∈ Icc (-1:ℝ) 1, s*M ≤ s*iteratedDeriv m F t + a + b*t^2 + z*t) :
    |M| ≤ sigma m + a + (b+c)/(2*((m:ℝ)+1)) + b/(2*(m+1)*(m+2)) := by
  obtain ⟨s,hs,hsM⟩ : ∃ s : ℝ, |s| = 1 ∧ s*M = |M| := by
    rcases le_total 0 M with h|h
    · exact ⟨1,abs_one,by simp [abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_nonpos h]⟩
  obtain ⟨z,hz,hv'⟩ := hv s hs
  have hF : ContDiff ℝ m (fun t => s*F t) := contDiff_const.mul hf
  have hh := quadratic_mean (M := s*M-a) (c := z) hm hF
    (fun t ht => by rw [abs_mul,hs,one_mul]; exact hu t ht) hb
    (fun t ht => by rw [iteratedDeriv_const_mul_field]; linarith only [hv' t ht])
  rw [hsM] at hh
  linarith only [hh,div_le_div_of_nonneg_right (add_le_add_right hz b)
    (by positivity : (0:ℝ) ≤ 2*(m+1))]

#print axioms quadratic_abs_mean
end KiwiLean.R411.Terminal
