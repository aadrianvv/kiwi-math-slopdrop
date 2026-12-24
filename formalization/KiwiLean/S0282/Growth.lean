module

public import KiwiLean.S0282.Sequence
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open Filter Topology
open scoped BigOperators Pointwise

noncomputable section

def seqDim (k : ℕ) : ℕ := (k + 200) ^ 10

lemma seqN_lower_dim (k : ℕ) : (k + 200) ^ seqDim k ≤ seqN k := by
  simpa only [seqDim] using seqN_lower k

lemma seqN_upper_dim (k : ℕ) : seqN k ≤ ((k + 200) ^ 2) ^ seqDim k := by
  simpa only [seqN, seqDim] using
    (explicitN_le_D_sq_pow (explicitChoice k) (by omega))

lemma seq_logN_lower (k : ℕ) :
    (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) ≤ Real.log (seqN k) := by
  have h := Real.log_le_log (show 0 < (((k + 200) ^ seqDim k : ℕ) : ℝ) by positivity)
    (show (((k + 200) ^ seqDim k : ℕ) : ℝ) ≤ (seqN k : ℝ) by exact_mod_cast seqN_lower_dim k)
  simpa only [Nat.cast_pow, Real.log_pow] using h

lemma seq_logN_upper (k : ℕ) :
    Real.log (seqN k) ≤ 2 * (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) := by
  have h := Real.log_le_log (show 0 < (seqN k : ℝ) by exact_mod_cast seqN_pos k)
    (show (seqN k : ℝ) ≤ (((k + 200) ^ 2) ^ seqDim k : ℕ) by exact_mod_cast seqN_upper_dim k)
  calc
    Real.log (seqN k) ≤ Real.log (((((k + 200) ^ 2) ^ seqDim k : ℕ) : ℝ)) := h
    _ = 2 * (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) := by
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring

lemma seq_logD_pos (k : ℕ) : 0 < Real.log ((k + 200 : ℕ) : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < k + 200 by omega)

lemma seq_logD_one_lt (k : ℕ) : 1 < Real.log ((k + 200 : ℕ) : ℝ) := by
  apply (Real.lt_log_iff_exp_lt (by positivity)).2
  exact Real.exp_one_lt_three.trans_le (by exact_mod_cast (show 3 ≤ k + 200 by omega))

lemma seq_logN_pos (k : ℕ) : 0 < Real.log (seqN k) := by
  have h := seq_logN_lower k
  have hd : 0 < (seqDim k : ℝ) := by
    dsimp [seqDim]
    positivity
  exact (mul_pos hd (seq_logD_pos k)).trans_le h

lemma seq_logN_one_lt (k : ℕ) : 1 < Real.log (seqN k) := by
  have hd : 1 < (seqDim k : ℝ) := by
    have h : 1 < seqDim k := by
      dsimp [seqDim]
      calc
        1 < k + 200 := by omega
        _ ≤ (k + 200) ^ 10 := Nat.le_pow (by positivity)
    exact_mod_cast h
  have hprod : 1 < (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) := by
    calc
      1 = (1 : ℝ) * 1 := by ring
      _ < (seqDim k : ℝ) * 1 := by gcongr
      _ ≤ (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (seq_logD_one_lt k).le (by positivity)
  exact hprod.trans_le (seq_logN_lower k)

lemma seq_logLogN_pos (k : ℕ) : 0 < Real.log (Real.log (seqN k)) :=
  Real.log_pos (seq_logN_one_lt k)

lemma seq_logLogN_upper (k : ℕ) :
    Real.log (Real.log (seqN k)) ≤ 12 * Real.log ((k + 200 : ℕ) : ℝ) := by
  have hDpos : (0 : ℝ) < ((k + 200 : ℕ) : ℝ) := by positivity
  have hlogle : Real.log ((k + 200 : ℕ) : ℝ) ≤ ((k + 200 : ℕ) : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hDpos
    linarith
  have hprod : 2 * (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) ≤
      ((k + 200 : ℕ) : ℝ) ^ 12 := by
    calc
      2 * (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ) ≤
          2 * (seqDim k : ℝ) * ((k + 200 : ℕ) : ℝ) := by gcongr
      _ = 2 * (((k + 200 : ℕ) : ℝ) ^ 10) * ((k + 200 : ℕ) : ℝ) := by
        dsimp [seqDim]
        push_cast
        ring
      _ = (((k + 200 : ℕ) : ℝ) ^ 11) * 2 := by ring
      _ ≤ (((k + 200 : ℕ) : ℝ) ^ 11) * ((k + 200 : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (show 2 ≤ k + 200 by omega)
      _ = ((k + 200 : ℕ) : ℝ) ^ 12 := by ring
  calc
    Real.log (Real.log (seqN k)) ≤
        Real.log (2 * (seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ)) :=
      Real.log_le_log (seq_logN_pos k) (seq_logN_upper k)
    _ ≤ Real.log (((k + 200 : ℕ) : ℝ) ^ 12) :=
      Real.log_le_log (mul_pos (mul_pos (by norm_num) (by dsimp [seqDim]; positivity))
        (seq_logD_pos k)) hprod
    _ = 12 * Real.log ((k + 200 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num

lemma seq_power_le_exp (k : ℕ) :
    (5 : ℝ) ^ seqDim k ≤ Real.exp (12 * Real.log 5 *
      (Real.log (seqN k) / Real.log (Real.log (seqN k)))) := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (5 : ℝ) ^ seqDim k), Real.log_pow]
  apply Real.exp_le_exp.2
  have hmain : (seqDim k : ℝ) * Real.log 5 * Real.log (Real.log (seqN k)) ≤
      12 * Real.log 5 * Real.log (seqN k) := by
    calc
      (seqDim k : ℝ) * Real.log 5 * Real.log (Real.log (seqN k)) ≤
          (seqDim k : ℝ) * Real.log 5 * (12 * Real.log ((k + 200 : ℕ) : ℝ)) := by
        gcongr
        exact seq_logLogN_upper k
      _ = 12 * Real.log 5 *
          ((seqDim k : ℝ) * Real.log ((k + 200 : ℕ) : ℝ)) := by ring
      _ ≤ 12 * Real.log 5 * Real.log (seqN k) := by
        gcongr
        exact seq_logN_lower k
  have hdiv : (seqDim k : ℝ) * Real.log 5 ≤
      (12 * Real.log 5 * Real.log (seqN k)) / Real.log (Real.log (seqN k)) := by
    apply (le_div_iff₀ (seq_logLogN_pos k)).2
    nlinarith
  convert hdiv using 1
  ring

lemma seq_sumset_exp_bound (k : ℕ) :
    ((seqA k + seqA k).card : ℝ) ≤ (seqN k : ℝ) * Real.exp (12 * Real.log 5 *
      (Real.log (seqN k) / Real.log (Real.log (seqN k)))) := by
  have hcard : ((seqA k + seqA k).card : ℝ) ≤
      (5 : ℝ) ^ seqDim k * (seqN k : ℝ) := by
    exact_mod_cast (show (seqA k + seqA k).card ≤ 5 ^ seqDim k * seqN k by
      simpa only [seqDim] using seqSumset_card_le k)
  calc
    ((seqA k + seqA k).card : ℝ) ≤ (5 : ℝ) ^ seqDim k * (seqN k : ℝ) := hcard
    _ ≤ Real.exp (12 * Real.log 5 *
        (Real.log (seqN k) / Real.log (Real.log (seqN k)))) * (seqN k : ℝ) :=
      mul_le_mul_of_nonneg_right (seq_power_le_exp k) (by positivity)
    _ = (seqN k : ℝ) * Real.exp (12 * Real.log 5 *
        (Real.log (seqN k) / Real.log (Real.log (seqN k)))) := by ring

end

end KiwiLean.S0282
