import KiwiLean.R552.FixedInsertions
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Discarding patterns with many inserted edges

The explicit cutoff is the one in ABSOLUTE §3. It is sublinear in the
degree as soon as the number of wrong edges is subquadratic. Above it
the insertion estimate is dominated by a geometric tail.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Nat Topology
namespace KiwiLean.R552.Sparse

def tail (R d h : ℕ) : ℝ :=
  ∑ j ∈ Ico (h+1) (R+1), (R.choose j : ℝ) * (Real.exp 1 / d)^j

def cutoff (R d : ℕ) : ℕ := ⌈Real.sqrt ((R : ℝ) + d)⌉₊

lemma choose_exp (R : ℕ) {j : ℕ} (hj : 0 < j) :
    (R.choose j : ℝ) ≤ ((R : ℝ) * Real.exp 1 / j)^j := by
  have hh : (R.choose j : ℝ) * ((j : ℝ)/Real.exp 1)^j ≤ (R : ℝ)^j := by
    refine le_trans (mul_le_mul_of_nonneg_left (exp_factorial j) (Nat.cast_nonneg _)) ?_
    have h := Nat.descFactorial_le_pow R j
    rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm (j !)] at h
    exact_mod_cast h
  rw [← le_div_iff₀ (by positivity)] at hh
  rwa [← div_pow,div_div_eq_mul_div] at hh

lemma geometric_term {R d j : ℕ} (hd : 0 < d) (hj : 0 < j)
    (h : 2 * Real.exp 1 ^ 2 * R ≤ (d : ℝ) * j) :
    (R.choose j : ℝ) * (Real.exp 1 / d)^j ≤ (1/2 : ℝ)^j := by
  refine le_trans (mul_le_mul_of_nonneg_right (choose_exp R hj) (by positivity)) ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  linarith

lemma tail_le {R d h : ℕ} (hd : 0 < d)
    (hR : 2 * Real.exp 1 ^ 2 * R ≤ (d : ℝ) * h) :
    tail R d h ≤ ∑' j, (1/2 : ℝ)^(j+h) := by
  trans ∑ j ∈ Ico h (R+1), (1/2 : ℝ)^j
  · have hs : Ico (h+1) (R+1) ⊆ Ico h (R+1) := by
      intro j hj
      simp only [mem_Ico] at hj ⊢
      omega
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    intro j hj
    have hh := (mem_Ico.mp hj).1
    exact geometric_term hd (by omega) (hR.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show h ≤ j by omega)) (by positivity)))
  · rw [sum_Ico_eq_sum_range]
    simp_rw [Nat.add_comm h]
    have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    exact (hg.comp_injective (i := fun j => j+h)
      (fun _ _ hij => Nat.add_right_cancel hij)).sum_le_tsum _ (fun _ _ => by positivity)

variable {R d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hR : Tendsto (fun n => (R n : ℝ) / (d n : ℝ)^2) atTop (𝓝 0))

include hd
theorem cutoff_diverges (R : ℕ → ℕ) : Tendsto (fun n => cutoff (R n) (d n)) atTop atTop := by
  apply tendsto_nat_ceil_atTop.comp
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_atTop_mono (f := fun n => (d n : ℝ))
    (fun n => le_add_of_nonneg_left (Nat.cast_nonneg _)) (tendsto_natCast_atTop_iff.mpr hd)

include hR
theorem cutoff_small :
    Tendsto (fun n => (cutoff (R n) (d n) : ℝ) / d n) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (d n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_iff.mpr hd)
  have he : Tendsto (fun n => ((R n : ℝ) + d n) / (d n : ℝ)^2) atTop (𝓝 0) := by
    refine (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa only [add_zero] using hR.add hi).congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
  have hup : Tendsto (fun n => (Real.sqrt ((R n : ℝ)+d n)+1) / d n) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => Real.sqrt ((R n : ℝ)+d n) / d n) atTop (𝓝 0) := by
      have hh := he.sqrt
      rw [Real.sqrt_zero] at hh
      refine hh.congr fun n => ?_
      rw [Real.sqrt_div (by positivity),Real.sqrt_sq (Nat.cast_nonneg _)]
    simpa only [add_div,one_div,add_zero] using hs.add hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => by positivity) ?_
  exact fun n => div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le
    (Nat.cast_nonneg _)

theorem tail_negligible :
    Tendsto (fun n => tail (R n) (d n) (cutoff (R n) (d n))) atTop (𝓝 0) := by
  have hl := (tendsto_sum_nat_add (fun j => (1/2 : ℝ)^j)).comp (cutoff_diverges hd R)
  have hp : Tendsto (fun n => 2 * Real.exp 1 ^ 2 *
      ((cutoff (R n) (d n) : ℝ) / d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (cutoff_small hd hR).const_mul (2 * Real.exp 1 ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity) ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    hp.eventually_lt_const zero_lt_one] with n hn h
  apply tail_le hn
  let c := cutoff (R n) (d n)
  have h0 : (R n : ℝ) ≤ (c : ℝ)^2 := by
    have hj : Real.sqrt ((R n : ℝ) + d n) ≤ c := Nat.le_ceil _
    have hx := pow_le_pow_left₀ (Real.sqrt_nonneg _) hj 2
    rw [Real.sq_sqrt (by positivity)] at hx
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hx
  have h1 : 2 * Real.exp 1 ^ 2 * (c : ℝ) ≤ d n := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
    exact h.le
  refine le_trans (mul_le_mul_of_nonneg_left h0 (by positivity)) ?_
  rw [sq (c : ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

#print axioms cutoff_small
#print axioms tail_negligible
end KiwiLean.R552.Sparse
