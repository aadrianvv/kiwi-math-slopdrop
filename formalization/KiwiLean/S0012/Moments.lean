import KiwiLean.S0012.Offspring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! All finite logarithmic moments but no moment above the first.
The latter obstruction is termwise: individual marker contributions eventually exceed 1. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KiwiLean.S0012

private theorem marker_log_le (j : ℕ) :
    Real.log (1 + (markerDegree j : ℝ)) ≤ 2*((j:ℝ)+2)^2 := by
  have hd : (16:ℝ) ≤ markerDegree j := by exact_mod_cast markerDegree_ge j
  have hb : (0:ℝ) < markerDegree j := by linarith
  calc
    _ ≤ Real.log (2 * (markerDegree j : ℝ)) := Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + (((j:ℝ)+2)^2) * Real.log 2 := by
      rw [Real.log_mul (by norm_num) hb.ne']; simp [markerDegree, Real.log_pow]
    _ ≤ _ := by
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have := mul_le_mul_of_nonneg_left hl (sq_nonneg ((j:ℝ)+2))
      nlinarith [sq_nonneg (j:ℝ), (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]

private theorem weighted_poly_summable (k : ℕ) :
    Summable (fun j => 3 * weight j * (2*((j:ℝ)+2)^2)^k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (2*k)
    (r := (1/2 : ℝ)) (by norm_num)
  have ht := (summable_nat_add_iff 2).mpr h
  convert ht.mul_left (3*2^k) using 1
  funext j
  simp only [weight, Nat.cast_add, Nat.cast_ofNat, mul_pow, ← pow_mul]
  ring

theorem logMoment_summable {s : ℝ} (hs : 0 ≤ s) :
    Summable (fun j => prob j * (degree j : ℝ) * (Real.log (1 + (degree j : ℝ)))^s) := by
  apply (summable_nat_add_iff 1).mp
  let k := ⌈s⌉₊
  apply Summable.of_nonneg_of_le (f := fun j => 3 * weight j * (2*((j:ℝ)+2)^2)^k) _ _ (weighted_poly_summable k)
  · intro j
    have := (prob_pos (j+1)).le
    apply mul_nonneg (mul_nonneg this (Nat.cast_nonneg _))
    apply Real.rpow_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · intro j
    change markerProb j * (markerDegree j : ℝ) * (Real.log (1+(markerDegree j:ℝ)))^s ≤ _
    have hl := marker_log_le j
    have hp : 1 ≤ 2*((j:ℝ)+2)^2 := by nlinarith [sq_nonneg (j:ℝ), (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    have hlog : 0 ≤ Real.log (1+(markerDegree j:ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hpow : (Real.log (1+(markerDegree j:ℝ)))^s ≤ (2*((j:ℝ)+2)^2)^k := by
      calc
        _ ≤ (2*((j:ℝ)+2)^2)^s := Real.rpow_le_rpow hlog hl hs
        _ ≤ (2*((j:ℝ)+2)^2)^(k:ℝ) := Real.rpow_le_rpow_of_exponent_le hp (Nat.le_ceil s)
        _ = _ := Real.rpow_natCast _ _
    have hw : 0 ≤ weight j := by unfold weight; positivity
    apply mul_le_mul _ hpow (Real.rpow_nonneg hlog s) (by positivity)
    rw [marker_size_bias]; linarith [markerProb_le_weight j]

theorem powerMoment_not_summable {ε : ℝ} (hε : 0 < ε) :
    ¬ Summable (fun j => prob j * (degree j : ℝ)^(1+ε)) := by
  intro hs
  have ht := ((summable_nat_add_iff 1).mpr hs).tendsto_atTop_zero
  have hz := (tendsto_order.mp ht).2 (1:ℝ) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hz
  obtain ⟨m, hm⟩ := exists_nat_ge (1/ε)
  let j := max m N
  have hj : N ≤ j := le_max_right _ _
  have h1 : 1 ≤ ε*((j:ℝ)+2) := by
    have hle : (1/ε) ≤ (j:ℝ) := hm.trans (by exact_mod_cast le_max_left m N)
    have he := (div_le_iff₀ hε).mp hle
    nlinarith
  have hd : (16:ℝ) ≤ markerDegree j := by exact_mod_cast markerDegree_ge j
  have hpow : (2:ℝ)^(j+2) ≤ (markerDegree j:ℝ)^ε := by
    rw [show (markerDegree j:ℝ) = (2:ℝ)^((j+2)^2) by simp [markerDegree],
      ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
    rw [← Real.rpow_natCast (2:ℝ) (j+2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (j:ℝ)+2)]
  have hw : 1 = weight j * (2:ℝ)^(j+2) := by
    unfold weight
    rw [← mul_pow]; norm_num
  have hl : 1 ≤ markerProb j * (markerDegree j:ℝ)^(1+ε) := by
    rw [Real.rpow_add (by linarith : 0 < (markerDegree j:ℝ)), Real.rpow_one, ← mul_assoc, hw]
    apply mul_le_mul (b := markerProb j * (markerDegree j:ℝ)) _ hpow (by positivity) (by positivity [markerProb_pos j])
    rw [marker_size_bias]; linarith [markerProb_pos j]
  exact (not_lt_of_ge hl) (hN j hj)

#print axioms KiwiLean.S0012.logMoment_summable
#print axioms KiwiLean.S0012.powerMoment_not_summable
end KiwiLean.S0012
