import KiwiLean.P9a.TotalCosts

/-! The uniform quantitative Helly bound. -/
namespace KiwiLean.P9a
open Filter
open scoped Topology
noncomputable section

theorem finite_total (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ TotalBound d C := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 1
    · subst d
      exact ⟨2, by norm_num, line_total⟩
    let m := (d+1)/2
    have hm : 1 ≤ m := by unfold m; omega
    have hj : m < d := by unfold m; omega
    obtain ⟨A, hA, ha⟩ := ih (d-1) (by omega) (by omega)
    obtain ⟨B, hB, hb⟩ := ih m hj hm
    exact ⟨max (A*thinFee d) (B*bulkFee d),
      le_max_of_le_left (mul_nonneg hA (thinFee_nonneg d)),
      total_step (by omega) hm hj (by unfold m; omega) hA ha hB hb
        (le_max_left _ _) (le_max_right _ _)⟩

private theorem finite_envelope (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → d < N → TotalBound d (C*(3/2:ℝ)^d) := by
  choose! A hA using finite_total
  obtain ⟨C, hC⟩ := (insert (0:ℝ) ((Finset.range N).image A)).finite_toSet.bddAbove
  have hc : 0 ≤ C := hC (Finset.mem_insert_self _ _)
  refine ⟨C, hc, ?_⟩
  intro d hd hlt P
  have hh : A d ≤ C := hC (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem A (Finset.mem_range.mpr hlt)))
  have he := hh.trans (le_mul_of_one_le_right hc (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2)
    (n := d)))
  exact ((hA d hd).2 P).trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem total_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → TotalBound d (C*(3/2:ℝ)^d) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop (2:ℕ)).and (eventual_thin.and eventual_bulk))
  obtain ⟨C, hc, hh⟩ := finite_envelope N
  refine ⟨C, hc, ?_⟩
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases lt_or_ge d N with h | h
    · exact hh d hd h
    obtain ⟨h₂, ht, hb⟩ := hN d h
    let m := (d+1)/2
    have hm : 1 ≤ m := by unfold m; omega
    have hj : m < d := by unfold m; omega
    refine total_step h₂ hm hj (by unfold m; omega)
      (by positivity) (ih (d-1) (by omega) (by omega))
      (by positivity) (ih m hj hm) ?_ ?_
    · refine (mul_le_mul_of_nonneg_left ht (by positivity :
        0 ≤ C*(3/2:ℝ)^(d-1))).trans_eq ?_
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (bulk_payment hj.le (by unfold m; omega) hb) hc

private theorem absorb_envelope (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * (3/2:ℝ)^d ≤ 2^d := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ) < 4/3 by norm_num))
    |>.const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with d hd
  change C * ((d:ℝ)^0/(4/3:ℝ)^d) < 1 at hd
  rw [pow_zero, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul] at hd
  exact (mul_le_mul_of_nonneg_right hd.le (by positivity : 0 ≤ (3/2:ℝ)^d)).trans_eq
    (by rw [← mul_pow]; norm_num)

/-- A single absolute constant works in every positive dimension and for
every positive number of common lattice points. -/
theorem uniform_helly : UniformHelly := by
  obtain ⟨C, hc, h⟩ := total_envelope
  exact uniform_of_total (A := fun d ↦ C * (3/2:ℝ)^d)
    (fun d hd ↦ ⟨by positivity, h d hd⟩) (absorb_envelope C)

#print axioms total_envelope
#print axioms uniform_helly
end
end KiwiLean.P9a
