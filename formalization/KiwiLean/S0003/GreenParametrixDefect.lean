import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Quantitative matrix defect of a radial harmonic fundamental-solution
Hessian away from the pole. The estimate uses entrywise metric and drift
errors; it isolates the local coefficient estimate from the PDE construction. -/
namespace KiwiLean.S0003
open scoped BigOperators
noncomputable section

variable {d : ℕ}

def radialHessian (d : ℕ) (u : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (d:ℝ)*u i*u j - if i=j then 1 else 0

theorem radialHessian_trace (u : Fin d → ℝ) (hu : ∑ i, (u i)^2 = 1) :
    ∑ i, radialHessian d u i i = 0 := by
  simp only [radialHessian,Finset.sum_sub_distrib]
  have E : (∑ i : Fin d, (d:ℝ)*u i*u i) = (d:ℝ)*(∑ i, (u i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [E,hu]
  simp

theorem radialHessian_entry (u : Fin d → ℝ) (hu : ∀ i, |u i| ≤ 1) (i j : Fin d) :
    |radialHessian d u i j| ≤ (d:ℝ)+1 := by
  unfold radialHessian
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  have H : |(d:ℝ)*u i*u j| ≤ (d:ℝ) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ))]
    calc
      (d:ℝ)* |u i| * |u j| ≤ (d:ℝ)*1*1 := mul_le_mul (mul_le_mul_of_nonneg_left (hu i) (by positivity)) (hu j) (abs_nonneg _) (by positivity)
      _ = (d:ℝ) := by ring
  have K : |(if i=j then (1:ℝ) else 0)| ≤ 1 := by split <;> norm_num
  exact add_le_add H K

theorem radialHessian_metric_defect (u : Fin d → ℝ) (g : Fin d → Fin d → ℝ)
    (hu : ∑ i, (u i)^2=1) (hb : ∀ i, |u i|≤1) (ε : ℝ)
    (he : ∀ i j, |g i j - (if i=j then 1 else 0)|≤ε) :
    |∑ i, ∑ j, g i j * radialHessian d u i j| ≤ (d:ℝ)^2*ε*((d:ℝ)+1) := by
  classical
  have htrace : ∑ i, ∑ j, (if i=j then (1:ℝ) else 0)*radialHessian d u i j = 0 := by
    have E (i : Fin d) : (∑ j, (if i=j then (1:ℝ) else 0)*radialHessian d u i j) = radialHessian d u i i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    simp_rw [E]
    exact radialHessian_trace u hu
  have E : (∑ i, ∑ j, g i j * radialHessian d u i j) =
      ∑ i, ∑ j, (g i j-(if i=j then 1 else 0))*radialHessian d u i j := by
    simp only [sub_mul,Finset.sum_sub_distrib,htrace,sub_zero]
  rw [E]
  calc
    _ ≤ ∑ i, |∑ j, (g i j-(if i=j then 1 else 0))*radialHessian d u i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ε*((d:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (he i j) (radialHessian_entry u hb i j) (abs_nonneg _) ((abs_nonneg _).trans (he i j))
    _ = _ := by simp; ring

theorem radialGradient_drift (u b : Fin d → ℝ) (B : ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hb : ∀ i, |b i| ≤ B) :
    |∑ i, b i*u i| ≤ (d:ℝ)*B := by
  calc
    _ ≤ ∑ i, |b i*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, B*1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hb i) (hu i) (abs_nonneg _) ((abs_nonneg _).trans (hb i))
    _ = _ := by simp

/-! Multiplying the normalized Hessian by r⁻ᵈ and the gradient by
r^{1−d}, Lipschitz metric errors give the same physical singular scale. -/
theorem radial_operator_defect (u b : Fin d → ℝ) (g : Fin d → Fin d → ℝ)
    (hu : ∑ i, (u i)^2=1) (hb : ∀ i, |u i|≤1) (A B r : ℝ)
    (hr : 0 < r) (dpos : 1 ≤ d)
    (hg : ∀ i j, |g i j - (if i=j then 1 else 0)| ≤ A*r)
    (hB : ∀ i, |b i| ≤ B) :
    |(∑ i, ∑ j, g i j * radialHessian d u i j)/r^d - (∑ i, b i*u i)/r^(d-1)| ≤
      ((d:ℝ)^2*A*((d:ℝ)+1)+(d:ℝ)*B)/r^(d-1) := by
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ r^d),abs_of_nonneg (by positivity : 0 ≤ r^(d-1))]
  have H := radialHessian_metric_defect u g hu hb (A*r) hg
  have K := radialGradient_drift u b B hb hB
  apply (add_le_add (div_le_div_of_nonneg_right H (by positivity)) (div_le_div_of_nonneg_right K (by positivity))).trans_eq
  have E : d=d-1+1 := by omega
  conv_lhs => rw [show r^d = r^(d-1)*r by nth_rw 1 [E]; rw [pow_succ]]
  field_simp [hr.ne']

#print axioms radialHessian_trace
#print axioms radialHessian_metric_defect
#print axioms radial_operator_defect
end
end KiwiLean.S0003
