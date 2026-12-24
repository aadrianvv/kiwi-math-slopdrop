import KiwiLean.P9a.ShiftedStep

/-! Reduction of the uniform Helly inequality to the geometric total-count
estimate and any polynomial layer bound. The latter is needed only eventually. -/
namespace KiwiLean.P9a
open Filter Wave2_6
open scoped Topology
noncomputable section

def EventualWidth : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ D : ℝ, 0 ≤ D ∧ WidthBound d D ∧ 2 * D ≤ (11/10 : ℝ)^d

theorem eventualWidth_of_polynomial {B : ℝ} (hB : 0 ≤ B) (r : ℕ)
    (hw : ∀ᶠ d : ℕ in atTop, WidthBound d (B * (d : ℝ)^r)) : EventualWidth := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt r (show (1 : ℝ) < 11/10 by norm_num))
    |>.const_mul (2 * B)
  rw [mul_zero] at ht
  filter_upwards [hw, ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with d hd h
  refine ⟨B * (d : ℝ)^r, by positivity, hd, ?_⟩
  change 2 * B * ((d : ℝ)^r / (11/10 : ℝ)^d) < 1 at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, mul_assoc] at h
  exact h.le

theorem shifted_induction {A : ℕ → ℝ}
    (ht : ∀ d, 1 ≤ d → 0 ≤ A d ∧ TotalBound d (A d))
    (ha : ∀ᶠ d : ℕ in atTop, A d ≤ 2 ^ d) (hw : EventualWidth) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → ShiftedBound d C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop (5 : ℕ)).and (ha.and hw))
  let s := insert (4 : ℝ) ((Finset.range N).image fun i ↦ 2 * A i)
  obtain ⟨C, hC⟩ := s.finite_toSet.bddAbove
  have hc : 4 ≤ C := hC (Finset.mem_insert_self _ _)
  refine ⟨C, hc, ?_⟩
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    obtain ⟨ha', ht'⟩ := ht (d+1) hd
    by_cases h : d+1 < N
    · have hmem : 2 * A (d+1) ∈ s := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun i ↦ 2 * A i) (Finset.mem_range.mpr h))
      exact fixed_shifted hd ha' ht' (hC hmem)
    obtain ⟨hj, ha'', D, hd', hw', hb⟩ := hN (d+1) (le_of_not_gt h)
    exact shifted_step hj hc ha' ha'' ht' hd' hw' hb (ih (by omega))

theorem shifted_helly {d k : ℕ} {C : ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hc : 0 ≤ C) (h : ShiftedBound d C) :
    IsHellyBound (@standardLattice d) k
      ⌊(2*C) * 2^d * (k : ℝ) ^ (((d : ℝ) - 1) / (d + 1))⌋₊ := by
  apply helly_of_poly
  intro P hp
  apply Nat.le_floor
  have ha := exponent_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  have he : (P.extra : ℝ) + 1 ≤ 2 * k := by
    exact_mod_cast (show P.extra + 1 ≤ 2*k by omega)
  have hb : (2 : ℝ) ^ exponent d ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (exponent_le_one (Nat.cast_nonneg d))).trans_eq (Real.rpow_one _)
  have hi := Real.rpow_le_rpow (by positivity) he ha
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hi
  refine (h P).trans ((mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (by positivity :
      0 ≤ C * 2^d)).trans_eq ?_)
  rw [show ((d : ℝ) - 1) / (d + 1) = exponent d by
    unfold exponent
    field_simp
    ring]
  ring

/-- The uniform quantitative Helly assertion, in terms of actual convex
families and all positive integer dimensions and budgets. -/
def UniformHelly : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
    IsHellyBound (@standardLattice d) k
      ⌊C * 2^d * (k : ℝ) ^ (((d : ℝ) - 1) / (d + 1))⌋₊

/-- Only geometric hypotheses remain. No separate fixed-dimension or
small-budget Helly estimates are assumed. -/
theorem uniform_of_total_and_width {A : ℕ → ℝ}
    (ht : ∀ d, 1 ≤ d → 0 ≤ A d ∧ TotalBound d (A d))
    (ha : ∀ᶠ d : ℕ in atTop, A d ≤ 2 ^ d) (hw : EventualWidth) : UniformHelly := by
  obtain ⟨C, hc, h⟩ := shifted_induction ht ha hw
  exact ⟨2*C, by linarith, fun d _ hd hk ↦ shifted_helly hd hk (by linarith) (h d hd)⟩

#print axioms eventualWidth_of_polynomial
#print axioms uniform_of_total_and_width
end
end KiwiLean.P9a
