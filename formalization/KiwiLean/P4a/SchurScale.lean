import KiwiLean.P4a.ProjectedPositive

/-! A strict Schur budget permits enlarging the covariance block by
one fixed factor greater than one, uniformly in the projection. -/
namespace KiwiLean.P4a
open Real Matrix Finset
noncomputable section

structure Dilation (q m c ρ : ℝ) : Prop where
  diag : q < 1
  scale : 1 < c
  credit : 0 < ρ
  ceiling : ρ ≤ 1
  budget : c^2 * m < ρ
  gap : ∀ x ≤ q, ρ * (1-x) ≤ 1 - c^2*x

variable {q m c ρ x : ℝ}

theorem dilation_exists (hq : 0 ≤ q) (hq' : q < 1) (hm : 0 ≤ m) (hm' : m < 1) :
    ∃ c ρ, Dilation q m c ρ := by
  let d := (1-q)*(1-m)/2
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr hq') (sub_pos.mpr hm')) (by norm_num)
  have he : (√(1+d))^2 = 1+d := sq_sqrt (by positivity)
  have hh : 1 < √(1+d) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (show 1 < 1+d by linarith)
  refine ⟨√(1+d),(1+m)/2,hq',hh,by positivity,by linarith,?_,?_⟩
  · rw [he]
    have hl := mul_lt_of_lt_one_right hd hm'
    have hq0 := mul_nonneg hq (sub_pos.mpr hm').le
    dsimp [d] at *
    nlinarith
  · intro x hx
    rw [he]
    have hl := mul_le_of_le_one_right hd.le (hx.trans hq'.le)
    have hq0 := mul_nonneg (sub_nonneg.mpr hx) (sub_pos.mpr hm').le
    dsimp [d] at *
    nlinarith

theorem Dilation.strict (h : Dilation q m c ρ) (hx : x ≤ q) : 0 < 1 - c^2*x :=
  (mul_pos h.credit (sub_pos.mpr (hx.trans_lt h.diag))).trans_le (h.gap x hx)

theorem Dilation.cost (h : Dilation q m c ρ) (hx : x^2 ≤ q) (y : ℝ) :
    (c*y)^2 / (1 - (c*x)^2) ≤ (c^2/ρ) * (y^2 / (1-x^2)) := by
  have hp := sub_pos.mpr (hx.trans_lt h.diag)
  rw [mul_pow,mul_pow,div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos h.credit hp) (h.gap _ hx)

theorem Dilation.product (h : Dilation q m c ρ)
    (f : ℕ → ℝ) (hs : Summable (fun i ↦ (f i)^2)) (hu : ∀ i, (f i)^2 ≤ q) :
    ∃ p : ℝ, 0 < p ∧ ∀ s : Finset ℕ, p ≤ ∏ i ∈ s, (1 - (c*f i)^2) := by
  have hv : Summable (fun i ↦ (c*f i)^2) := by
    simp_rw [mul_pow]
    exact hs.mul_left _
  have hx (i : ℕ) : (c*f i)^2 ≤ c^2*q := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)
  exact ⟨_,exp_pos _,finite_product_bound hv (fun _ ↦ sq_nonneg _) hx
    (sub_pos.mp (h.strict (le_refl q)))⟩

theorem Dilation.pivot_bound (h : Dilation q m c ρ)
    {ι : Type} [Fintype ι] (f d : ι → ℝ) (a : ℝ) (hu : ∀ i, (f i)^2 ≤ q)
    (hm : a^2 + ∑ i, (d i)^2 / (1 - (f i)^2) ≤ m) :
    1 - (c^2/ρ)*m ≤ pivot (fun i ↦ c*f i) (fun i ↦ c*d i) (c*a) := by
  have hs := Finset.sum_le_sum (s := univ) (fun i _ ↦ h.cost (hu i) (d i))
  rw [← Finset.mul_sum] at hs
  have hp := h.credit
  have hg : (c*a)^2 ≤ (c^2/ρ) * a^2 := by
    rw [mul_pow,div_mul_eq_mul_div,le_div_iff₀ hp]
    exact mul_le_of_le_one_right (by positivity) h.ceiling
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ c^2/ρ by positivity)
  rw [mul_add] at hh
  unfold pivot
  linarith only [hs,hg,hh]

theorem Dilation.slack (h : Dilation q m c ρ) : 0 < 1 - (c^2/ρ)*m := by
  rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ h.credit,one_mul]
  exact h.budget

#print axioms dilation_exists
#print axioms Dilation.pivot_bound
end
end KiwiLean.P4a
