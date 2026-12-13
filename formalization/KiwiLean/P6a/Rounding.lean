module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Rounding a finite law to integer layer sizes and estimating its multinomial coefficient. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real Filter Topology
noncomputable section

namespace Rounding

private def remainder (n : ℕ) := log (n.factorial : ℝ) - n * log n + n

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at h'
  linarith only [h']

/-- The two logarithm tangents between n and n+1 give an elementary
factorial estimate with a logarithmic error, valid also at zero. -/
private lemma remainder_bounds (n : ℕ) :
    0 ≤ remainder n ∧ remainder n ≤ 1 + log n := by
  induction n with
  | zero => norm_num [remainder]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [remainder]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h := add_pos hn' zero_lt_one
    unfold remainder at *
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul h.ne' hf.ne']
    constructor
    · linarith only [ih.1, tangent h hn']
    · linarith only [ih.2, tangent hn' h]

private lemma log_small : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
  have h := (continuous_mul_log.tendsto 0).comp hi
  simp only [Function.comp_def, one_div, log_inv, mul_neg, zero_mul] at h
  simpa only [neg_neg, neg_zero, div_eq_mul_inv, mul_comm] using h.neg

private lemma remainder_small (m : ℕ → ℕ) (hm : ∀ n, m n ≤ n) :
    Tendsto (fun n => remainder (m n) / n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => (1 + log n) / n) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).add log_small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => div_nonneg (remainder_bounds _).1 (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  refine div_le_div_of_nonneg_right ((remainder_bounds (m n)).2.trans
    (add_le_add le_rfl ?_)) (Nat.cast_nonneg n)
  rcases Nat.eq_zero_or_pos (m n) with he | hp
  · rw [he, Nat.cast_zero, log_zero]
    exact log_nonneg (Nat.one_le_cast.mpr hn)
  exact log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hm n))

private lemma sum_div {I : Type} [Fintype I] (f : I → ℝ) (c : ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by simp only [div_eq_mul_inv, sum_mul]

private lemma normalized {n : ℕ} (hn : 0 < (n : ℝ)) (k : ℕ) :
    log (k.factorial : ℝ) / n = remainder k / n +
      ((k : ℝ) / n) * log ((k : ℝ) / n) + (k : ℝ) / n * (log n - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [remainder]
  rw [log_div (Nat.cast_pos.mpr hk).ne' hn.ne', remainder]
  ring

variable {I : Type} [Fintype I]

private lemma multinomial {n : ℕ} (hn : 0 < (n : ℝ)) (z : I → ℕ) (hz : ∑ i, z i = n) :
    (log (n.factorial : ℝ) - ∑ i, log ((z i).factorial : ℝ)) / n =
      remainder n / n - (∑ i, remainder (z i) / n) -
        ∑ i, (z i : ℝ) / n * log ((z i : ℝ) / n) := by
  have he : ∑ i, (z i : ℝ) / n = 1 := by
    rw [← sum_div, ← Nat.cast_sum, hz, div_self hn.ne']
  rw [sub_div, sum_div]
  simp_rw [normalized hn, div_self hn.ne', log_one, sum_add_distrib, ← sum_mul, he]
  ring

/-- Continuity of u log u at zero allows rounded zero entries without
any positivity condition on the limiting law. -/
theorem entropy_limit (z : ℕ → I → ℕ) (hz : ∀ n, ∑ i, z n i = n) (p : I → ℝ)
    (ht : ∀ i, Tendsto (fun n => (z n i : ℝ) / n) atTop (𝓝 (p i))) :
    Tendsto (fun n => (log (n.factorial : ℝ) - ∑ i, log ((z n i).factorial : ℝ)) / n)
      atTop (𝓝 (-(∑ i, p i * log (p i)))) := by
  have hs : Tendsto (fun n => ∑ i, remainder (z n i) / n) atTop (𝓝 (∑ _ : I, (0:ℝ))) := by
    refine tendsto_finsetSum _ fun i _ => remainder_small (fun n => z n i) ?_
    intro n
    exact (single_le_sum (f := z n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (hz n)
  have he : Tendsto (fun n => ∑ i, (z n i : ℝ) / n * log ((z n i : ℝ) / n))
      atTop (𝓝 (∑ i, p i * log (p i))) :=
    tendsto_finsetSum _ fun i _ => (continuous_mul_log.tendsto (p i)).comp (ht i)
  have h := ((remainder_small (fun n => n) (fun _ => le_rfl)).sub hs).sub he
  rw [sum_const_zero, sub_zero, zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (multinomial (Nat.cast_pos.mpr hn) (z n) (hz n)).symm

/-- Round down and give the unused mass to one fixed index. -/
theorem counts [Nonempty I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ z : ℕ → I → ℕ, (∀ n, ∑ i, z n i = n) ∧
      ∀ i, Tendsto (fun n => (z n i : ℝ) / n) atTop (𝓝 (p i)) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty I›
  let u (n : ℕ) (i : I) := ⌊p i * n⌋₊
  let d (n : ℕ) := n - ∑ i, u n i
  have hle (n : ℕ) (i : I) : (u n i : ℝ) ≤ p i * n :=
    Nat.floor_le (mul_nonneg (hp i) (Nat.cast_nonneg _))
  have hsum (n : ℕ) : ∑ i, u n i ≤ n := by
    have h := sum_le_sum (s := univ) (fun i _ => hle n i)
    rw [← Nat.cast_sum, ← sum_mul, hs, one_mul] at h
    exact Nat.cast_le.mp h
  have hu (i : I) : Tendsto (fun n => (u n i : ℝ) / n) atTop (𝓝 (p i)) := by
    have ht := (tendsto_const_nhds (x := p i)).sub
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
    rw [sub_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' := (Nat.cast_pos (α := ℝ)).mpr hn
      rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
      exact (sub_le_iff_le_add).mpr (Nat.lt_floor_add_one (p i * n)).le
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hle n i)
  have hd : Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_finsetSum univ (fun i _ => hu i))
    rw [hs, sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold d
    rw [Nat.cast_sub (hsum n), Nat.cast_sum, sub_div, sum_div,
      div_self (Nat.cast_pos.mpr hn).ne']
  refine ⟨fun n i => u n i + if i = j then d n else 0, ?_, ?_⟩
  · intro n
    simp [sum_add_distrib, d, Nat.add_sub_of_le (hsum n)]
  intro i
  by_cases hi : i = j
  · simpa only [hi, ↓reduceIte, Nat.cast_add, add_div, add_zero] using (hu i).add hd
  · simpa only [hi, ↓reduceIte, add_zero] using hu i

end Rounding

/-- Layer sizes with exact total n, asymptotically correct collision density,
and multinomial growth rate equal to the entropy of the target law. -/
theorem exists_rounding {I : Type} [Fintype I] [Nonempty I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ z : ℕ → I → ℕ, (∀ n, ∑ i, z n i = n) ∧
      Tendsto (fun n => (∑ i, (z n i : ℝ)^2) / (n:ℝ)^2) atTop (𝓝 (∑ i, p i^2)) ∧
      Tendsto (fun n => (log (n.factorial:ℝ) - ∑ i, log ((z n i).factorial:ℝ)) / n)
        atTop (𝓝 (-(∑ i, p i * log (p i)))) := by
  obtain ⟨z, hz, ht⟩ := Rounding.counts p hp hs
  refine ⟨z, hz, ?_, Rounding.entropy_limit z hz p ht⟩
  simp_rw [Rounding.sum_div, ← div_pow]
  exact tendsto_finsetSum _ (fun i _ => (ht i).pow 2)

end
end KiwiLean.P6a
