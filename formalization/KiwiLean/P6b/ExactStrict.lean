import KiwiLean.P6b.SpreadAbsorb

/-! A loss uniform in the number of exceptions. If one returned vertex
has z−c at least τ, the absorption bound loses a fixed factor strictly
below one. This constant must be chosen before the core size. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

def charge (a τ : ℝ) := (1+τ/a) / Real.exp (τ/a)

variable {a τ : ℝ}

theorem charge_pos (ha : 0 < a) (hτ : 0 < τ) : 0 < charge a τ := by
  unfold charge
  positivity

theorem charge_lt_one (ha : 0 < a) (hτ : 0 < τ) : charge a τ < 1 := by
  apply (div_lt_one (Real.exp_pos _)).mpr
  rw [add_comm]
  exact Real.add_one_lt_exp (div_pos hτ ha).ne'

private theorem strict_single {x : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hx : τ ≤ x) :
    1+x/a ≤ charge a τ * Real.exp (x/a) := by
  have hr := div_pos hτ ha
  have hh := div_le_div_of_nonneg_right hx ha.le
  calc
    _ ≤ (1+τ/a)*(x/a-τ/a+1) := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hh)]
    _ ≤ (1+τ/a)*Real.exp (x/a-τ/a) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
    _ = _ := by rw [Real.exp_sub,charge]; ring

theorem strict_absorb {U : Type} [Fintype U] {s z c : U → ℝ} {R γ d : ℝ}
    (ha : 0 < a) (hτ : 0 < τ) (hc : ∀ i, 0 < c i)
    (hs : ∀ i, c i ≤ s i) (hz : ∀ i, s i ≤ z i)
    (ht : ∀ i, s i = c i ∨ c i = a)
    (hR : R ≤ Real.exp (-γ*d-(∑ i, (z i-c i))/a))
    (u : U) (hu : τ ≤ z u-c u) :
    R*(∏ i, s i/c i) ≤ charge a τ*Real.exp (-γ*d) := by
  classical
  have hl (i : U) : 0 ≤ s i/c i := div_nonneg ((hc i).le.trans (hs i)) (hc i).le
  have he (i : U) : s i/c i ≤ 1+(z i-c i)/a := by
    rcases ht i with h|h
    · rw [h,div_self (hc i).ne']
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ((hs i).trans (hz i))) ha.le)
    · rw [h,sub_div,div_self ha.ne',add_comm,sub_add_cancel]
      exact div_le_div_of_nonneg_right (hz i) ha.le
  have hw : (∏ i, s i/c i) ≤ charge a τ*Real.exp ((∑ i, (z i-c i))/a) := by
    rw [sum_div,Real.exp_sum,← mul_prod_erase _ _ (mem_univ u),
      ← mul_prod_erase _ (fun i ↦ Real.exp ((z i-c i)/a)) (mem_univ u),← mul_assoc]
    exact mul_le_mul ((he u).trans (strict_single ha hτ hu))
      (prod_le_prod₀ (fun i _ ↦ hl i) (fun i _ ↦
        (he i).trans (by rw [add_comm]; exact Real.add_one_le_exp _)))
      (prod_nonneg fun i _ ↦ hl i) (mul_pos (charge_pos ha hτ) (Real.exp_pos _)).le
  refine (mul_le_mul hR hw (prod_nonneg fun i _ ↦ hl i) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,sub_add_cancel]

#print axioms strict_absorb
end
end KiwiLean.P6b.Exact
