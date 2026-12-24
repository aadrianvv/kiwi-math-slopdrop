import KiwiLean.R007.RobustCount

/-! # Unconditional n^(-1/4) lower bounds for uniform partitions

The area m=n−2⌊√n⌋ supplies an exact-size ballot event. A fixed pad
restores the requested area and absorbs the graphical correction.
The comparison of the two partition counts is uniform in n.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Filter Real SideCLT

private theorem reserve_size {n : ℕ} (h : 16 ≤ n) : n ≤ 2*(n-2*n.sqrt) := by
  have hr : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr h
  have : 4*n.sqrt ≤ n := (Nat.mul_le_mul_right _ hr).trans (Nat.sqrt_le n)
  omega

private theorem reserve_diverges :
    Tendsto (fun n : ℕ => n - 2*n.sqrt) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop (2*b)] with n hn hb
  have := reserve_size hn
  omega

theorem root_price {C : ℝ} (hc : 0 < C) {n m : ℕ} (h : PriceAt m C)
    (hm : 0 < m) (h1 : n ≤ 2*m) (h2 : n ≤ m + 2*n.sqrt) :
    partCount n ≤ C * exp (4 * sqrt (continuumArea b)) * partCount m := by
  have hp := temperature_pos m
  have hs := continuum_area_at_center_pos
  refine (h n).trans ?_
  rw [mul_right_comm C (exp _)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hc (partCount_pos _)).le
  apply exp_le_exp.mpr
  rw [div_le_iff₀ hp]
  have hu : (n:ℝ) ≤ m + 2*(n.sqrt:ℝ) := by exact_mod_cast h2
  have hv : (n.sqrt:ℝ)^2 ≤ 2*(m:ℝ) := by exact_mod_cast (Nat.sqrt_le' n).trans h1
  have hw : (n.sqrt:ℝ) ≤ 2*sqrt (continuumArea b)*temperature m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le]
    nlinarith only [hv,temperature_size m hm,Nat.cast_nonneg (α:=ℝ) m]
  linarith

theorem root_to_quarter {m n : ℕ} (h : m ≤ n) :
    sqrt (m.sqrt:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
  have h1 : (m.sqrt:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast (Nat.sqrt_le' m).trans h
  have h2 := Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le h1)
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _),
    show (1:ℝ)/2*(1/2)=1/4 by norm_num] at h2
  rwa [Real.sqrt_eq_rpow]

theorem robust_power :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (n:ℝ)^(1/4:ℝ) * (robustCount n / partCount n) := by
  obtain ⟨C,hc,h⟩ := partition_price
  let A := C * exp (4 * sqrt (continuumArea b))
  let B := 2 * sqrt (2 + 6 * energyFactor C)
  have he := energyFactor_nonneg hc
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨1/(A*B),by positivity,?_⟩
  filter_upwards [reserve_diverges.eventually h,eventually_ge_atTop 16] with n hn hl
  let m := n - 2*n.sqrt
  have hr : n ≤ 2*m := reserve_size hl
  have hm : 0 < m := by omega
  have hmn : m ≤ n := Nat.sub_le _ _
  have hp := root_price hc (n:=n) hn hm hr (by omega)
  have hp' : partCount n ≤ A * partCount m := hp
  have hpad : allowCount m m.sqrt ≤ robustCount n := by
    apply pad_count (r:=2*n.sqrt) hm _ (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt hmn))
    unfold m
    omega
  have hf : partCount m ≤ B * (n:ℝ)^(1/4:ℝ) * robustCount n := by
    refine (buffered_count hc hm hn).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (root_to_quarter hmn) hb.le) hpad
      (by unfold allowCount; positivity) (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos ha hb) (partCount_pos _),one_mul]
  exact (hp'.trans (mul_le_mul_of_nonneg_left hf ha.le)).trans_eq (by ring)

end KiwiLean.R007.Switch

namespace KiwiLean.R007
open Filter

theorem graphical_quarter_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (n:ℝ)^(1/4:ℝ) * (conjugateProbability n).toReal ∧
      (Even n → c ≤ (n:ℝ)^(1/4:ℝ) * (graphicalProbability n).toReal) := by
  obtain ⟨c,hc,h⟩ := Switch.robust_power
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn.trans (mul_le_mul_of_nonneg_left (Switch.conjugate_fraction n) (by positivity)),
    fun h => by rw [Switch.graphical_fraction h]; exact hn⟩

#print axioms graphical_quarter_lower
end KiwiLean.R007
