module

public import KiwiLean.Wave44_5Support.Wave44_5Counting
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

open scoped BigOperators Topology
open Filter
namespace KiwiLean.Wave44_5

noncomputable def density (q n : ℕ) : ℝ := (unborderedCount q n : ℝ)/(q : ℝ)^n
noncomputable def borderMass (q i : ℕ) : ℝ :=
  (unborderedCount q (i+1) : ℝ)/(q : ℝ)^(2*(i+1))

theorem count_le_all (q n : ℕ) : unborderedCount q n ≤ q^n := by
  have H := total_word_count_range q n
  omega

theorem count_one (q : ℕ) : unborderedCount q 1 = q := by
  simpa [borderedTerms] using total_word_count_range q 1

theorem count_two_add_q (q : ℕ) : unborderedCount q 2 + q = q*q := by
  simpa [count_one] using word_count_recurrence q 1

theorem normalized_density (q n : ℕ) (hq : 0 < q) :
    density q n = 1 - ∑ i ∈ Finset.range (n/2), borderMass q i := by
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have H : (unborderedCount q n : ℝ) +
      (∑ i ∈ Finset.range (n/2),
        (unborderedCount q (i+1) : ℝ)*(q:ℝ)^(n-2*(i+1))) = (q:ℝ)^n := by
    exact_mod_cast total_word_count_range q n
  have HM :
      (∑ i ∈ Finset.range (n/2), (unborderedCount q (i+1) : ℝ)*(q:ℝ)^(n-2*(i+1))) /
        (q:ℝ)^n = ∑ i ∈ Finset.range (n/2), borderMass q i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have H := Finset.mem_range.mp hi
    have hpow : n = (n-2*(i+1)) + 2*(i+1) := by omega
    nth_rw 2 [hpow]
    rw [pow_add,borderMass]
    field_simp [qpos.ne']
  have HH := congrArg (· / (q:ℝ)^n) H
  rw [add_div,HM,div_self (pow_ne_zero _ qpos.ne')] at HH
  unfold density
  linarith

theorem borderMass_le_geometric (q i : ℕ) (hq : 0 < q) :
    borderMass q i ≤ ((q:ℝ)⁻¹)^(i+1) := by
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have H : (unborderedCount q (i+1) : ℝ) ≤ (q:ℝ)^(i+1) := by
    exact_mod_cast count_le_all q (i+1)
  unfold borderMass
  rw [inv_pow, ← one_div, show 2*(i+1) = (i+1)*2 by omega, pow_mul,pow_two,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right H (pow_nonneg qpos.le (i+1))

theorem summable_borderMass (q : ℕ) (hq : 2 ≤ q) : Summable (borderMass q) := by
  have hqr : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hc : Summable (fun i : ℕ => ((q:ℝ)⁻¹)^i) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hqr)
  exact (summable_nat_add_iff 1).2 hc |>.of_nonneg_of_le
    (fun i => by unfold borderMass; positivity)
    (fun i => borderMass_le_geometric q i (by omega))

theorem limiting_density (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (density q) atTop (𝓝 (1 - ∑' i, borderMass q i)) := by
  have H := (summable_borderMass q hq).hasSum.tendsto_sum_nat
  have HT := (tendsto_const_nhds (x := (1:ℝ))).sub (H.comp (Nat.tendsto_div_const_atTop (by decide : (2:ℕ) ≠ 0)))
  exact HT.congr' (Filter.Eventually.of_forall (fun n => (normalized_density q n (by omega)).symm))

theorem pole_numerator_nonzero_at_root (q : ℕ) (hq : 2 ≤ q) :
    (∑' i, borderMass q i) < 1 := by
  have hqr : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hc := summable_geometric_of_lt_one (r := (q:ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hqr)
  have hs : Summable (fun i : ℕ => ((q:ℝ)⁻¹)^(i+1)) := (summable_nat_add_iff 1).2 hc
  have hstrict : borderMass q 1 < ((q:ℝ)⁻¹)^(1+1) := by
    have hlt : unborderedCount q 2 < q*q := by
      have := count_two_add_q q
      omega
    have H : (unborderedCount q 2 : ℝ) < (q:ℝ)^2 := by rw [pow_two]; exact_mod_cast hlt
    change (unborderedCount q 2 : ℝ)/(q:ℝ)^4 < ((q:ℝ)⁻¹)^2
    rw [inv_pow,← one_div,div_lt_div_iff₀ (by positivity) (by positivity)]
    calc
      _ < (q:ℝ)^2*(q:ℝ)^2 := mul_lt_mul_of_pos_right H (by positivity)
      _ = _ := by ring
  have hsum : (∑' i, borderMass q i) < ∑' i : ℕ, ((q:ℝ)⁻¹)^(i+1) :=
    hs.tsum_lt_tsum_of_nonneg (fun i => by unfold borderMass; positivity)
      (fun i => borderMass_le_geometric q i (by omega)) hstrict
  apply hsum.trans_le
  have Hg : (∑' i : ℕ, ((q:ℝ)⁻¹)^(i+1)) = 1/((q:ℝ)-1) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hqr)]
    have qne : (q:ℝ) ≠ 0 := by positivity
    have qne' : (q:ℝ)-1 ≠ 0 := sub_ne_zero.mpr hqr.ne'
    have hden : 1 - (q:ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hqr).ne'
    field_simp
  rw [Hg,div_le_iff₀ (by linarith)]
  have HH : (2:ℝ) ≤ q := by exact_mod_cast hq
  linarith

#print axioms limiting_density
#print axioms pole_numerator_nonzero_at_root
end KiwiLean.Wave44_5
