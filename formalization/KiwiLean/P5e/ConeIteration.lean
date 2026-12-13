import KiwiLean.P5e.ConeRoot
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! A dyadic contraction yields the exact 1/3 tail without any
occupation-time estimate or logarithmic loss. -/
namespace KiwiLean.P5e.Wedge
open Real
open scoped NNReal
noncomputable section

def weight (t : ℝ≥0) : ℝ := (t:ℝ) ^ ((1:ℝ)/3)

theorem weight_nonneg (t : ℝ≥0) : 0 ≤ weight t := by unfold weight; positivity

theorem weight_sqrt (t : ℝ≥0) : weight t = (√(t:ℝ))^p := by
  rw [← Real.rpow_div_two_eq_sqrt p (show 0 ≤ (t:ℝ) from t.property)]
  norm_num [weight,p]

theorem weight_double (t : ℝ≥0) : weight (2*t) ≤ 2 * weight t := by
  unfold weight
  rw [NNReal.coe_mul,NNReal.coe_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ (t:ℝ) from t.property)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

theorem weight_cancel {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ≥0} (ht : 0 < t) :
    weight t * (8 * (2 / (ρ * √(t:ℝ)))^p) = 8 * (2 / ρ)^p := by
  have hh : 0 < (t:ℝ) := ht
  rw [weight_sqrt,show 2 / (ρ * √(t:ℝ)) = 2 / ρ / √(t:ℝ) by ring,Real.div_rpow (by positivity) (by positivity)]
  have he : 0 < (√(t:ℝ))^p := by positivity
  field_simp

theorem iterate_weight {S : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ t, 0 ≤ S t) (hu : ∀ t, S t ≤ 1)
    (hc : ∀ t : ℝ≥0, 0 < t → weight t * S (2*t) ≤ K + weight t * S t / 4) :
    ∀ t : ℝ≥0, weight t * S t ≤ 4*K+1 := by
  suffices hh : ∀ n : ℕ, ∀ t : ℝ≥0, (t:ℝ) ≤ n → weight t * S t ≤ 4*K+1 by
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
    exact hh n t hn.le
  intro n
  induction n with
  | zero =>
    intro t ht
    have hz : (t:ℝ) = 0 := le_antisymm (by simpa using ht) t.property
    rw [weight,hz,Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0),zero_mul]
    positivity
  | succ n ih =>
    intro t ht
    by_cases h : (t:ℝ) ≤ 1
    · have hw : weight t ≤ 1 := Real.rpow_le_one t.property h (by norm_num)
      exact (mul_le_of_le_one_right (weight_nonneg t) (hu t)).trans (by linarith)
    let u : ℝ≥0 := t/2
    have hp : 0 < (t:ℝ) := by linarith
    have hp' : 0 < t := hp
    have hv : 0 < u := by unfold u; positivity
    have he : t = 2*u := (mul_div_cancel₀ _ (by norm_num : (2:ℝ≥0) ≠ 0)).symm
    have hn : (u:ℝ) ≤ n := by
      simp only [u,NNReal.coe_div,NNReal.coe_ofNat]
      push_cast at ht
      cases n with
      | zero => exact (h (by simpa only [Nat.cast_zero,zero_add] using ht)).elim
      | succ n => push_cast at ht ⊢; linarith
    rw [he]
    refine (mul_le_mul_of_nonneg_right (weight_double u) (hs _)).trans ?_
    linarith only [hc u hv,ih u hn]

#print axioms iterate_weight
end
end KiwiLean.P5e.Wedge