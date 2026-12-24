module

public import KiwiLean.P5a.DenseDecodeCorrect
public import KiwiLean.P5a.BlockVariance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Realized estimates for dense scans

For a given path the decoder for its records activates exactly the retained
cuts. Ordered intervals make the conditional square cost additive. Discarding
the ends costs at most four clock spacings per block before the change of scale.
-/

@[expose] public section

namespace KiwiLean.P5a.DenseScan

open Finset MeasureTheory ClockCut
open scoped Classical

variable {P : ℕ → ℕ → ℝ} {s q D : ℝ} {a b : ℕ → ℕ} {M n w : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {G B F : ℕ → Finset ℤ} {σ : ℕ → ℝ}

namespace Valid

variable (v : Valid P s a b M n)
include v

theorem interval_order {i j : ℕ} (hij : i < j) (hj : j < M) : b i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact v.order i hj
  | succ j hij ih =>
    have hj' : j < M := by omega
    exact (ih hj').trans (((v.bounds j hj').1).trans (v.order j hj))

theorem cut_in_range {i : ℕ} (hi : i < M) : cut (P i) s (a i) (b i) ⊆ range n := by
  intro t ht
  exact mem_range.mpr ((mem_Ico.mp (cut_subset _ _ _ _ ht)).2.trans_le (v.bounds i hi).2)

theorem active_exclusive (t : ℕ) :
    ∀ i < M, ∀ j < M, DenseDecode.active P (fun _ => s) (records P s a b M) i t →
      DenseDecode.active P (fun _ => s) (records P s a b M) j t → i = j := by
  intro i hi j hj hti htj
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp (cut_subset _ _ _ _ ((v.decode_active hi t).mp hti))
  obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp (cut_subset _ _ _ _ ((v.decode_active hj t).mp htj))
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hi₂.trans_le (v.interval_order h hj)).not_ge hj₁)
  · exact h
  · exact False.elim ((hj₂.trans_le (v.interval_order h hi)).not_ge hi₁)

theorem sum_decoded (Y : ℕ → ℕ → ℝ) :
    (∑ t ∈ range n, ∑ i ∈ range M,
      if DenseDecode.active P (fun _ => s) (records P s a b M) i t then Y i t else 0) =
    ∑ i ∈ range M, ∑ t ∈ cut (P i) s (a i) (b i), Y i t := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [v.decode_active hi', sum_ite_mem, inter_eq_right.mpr (v.cut_in_range hi')]

/-- A conditional variance budget for an arbitrary family of single-label
increments. The measure integrates only the fresh increment. -/
theorem decoded_variance (μ : Measure Ω) (Y : ℕ → ℕ → Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hY : ∀ i < M, ∀ t, (∫ ω, (Y i t ω) ^ 2 ∂μ) ≤ C * P i t)
    (hD : ∑ i ∈ range M, ∑ t ∈ Ico (a i) (b i), P i t ≤ D) :
    (∑ t ∈ range n, ∫ ω, (∑ i ∈ range M,
      if DenseDecode.active P (fun _ => s) (records P s a b M) i t
      then Y i t ω else 0) ^ 2 ∂μ) ≤ C * D := by
  calc
    _ ≤ ∑ t ∈ range n, ∑ i ∈ range M,
        if DenseDecode.active P (fun _ => s) (records P s a b M) i t
        then C * P i t else 0 := by
      refine sum_le_sum fun t _ => ?_
      let A := fun i => DenseDecode.active P (fun _ => s) (records P s a b M) i t
      by_cases h : ∃ i < M, A i
      · obtain ⟨i, hi, ha⟩ := h
        have he (Z : ℕ → ℝ) : (∑ j ∈ range M, if A j then Z j else 0) = Z i := by
          rw [sum_eq_single_of_mem i (mem_range.mpr hi), ite_eq_left ha]
          exact fun j hj hji => ite_eq_right fun hj' =>
            hji (v.active_exclusive t j (mem_range.mp hj) i hi hj' ha)
        rw [he (fun j => C * P j t)]
        refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall ?_))) (hY i hi t)
        exact fun ω => congrArg (· ^ 2) (he (fun j => Y j t ω))
      · have he (Z : ℕ → ℝ) : (∑ j ∈ range M, if A j then Z j else 0) = 0 :=
          sum_eq_zero fun j hj => ite_eq_right fun hj' => h ⟨j, mem_range.mp hj, hj'⟩
        rw [he (fun j => C * P j t)]
        apply integral_nonpos
        intro ω
        change (∑ j ∈ range M, if A j then Y j t ω else 0) ^ 2 ≤ (0 : ℝ)
        rw [he (fun j => Y j t ω)]
        simp
    _ ≤ _ := by
      rw [v.sum_decoded (fun i t => C * P i t)]
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      refine le_trans (sum_le_sum fun i hi => ?_) hD
      exact sum_le_sum_of_subset_of_nonneg (cut_subset _ _ _ _)
        (fun t _ _ => (v.clock i (mem_range.mp hi)).nonneg t)

/-- Conditional square cost of the recovered block differences along the
path, charged to the original assigned intervals. -/
theorem realized_variance [IsProbabilityMeasure μ] (hX : MemLp X 2 μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ KiwiLean.P5a.clock μ X u)
    (S : ℕ → ℝ) (hP : ∀ i < M, ∀ t, P i t = blockClock (KiwiLean.P5a.clock μ X) (G i) (S t))
    (hσ : ∀ i < M, |σ i| ≤ 1) (hG : ∀ i < M, ∃ l : ℤ, G i = Ico l (l+w))
    (hB : ∀ i < M, (B i).Nonempty) (hF : ∀ i < M, (F i).Nonempty)
    (hb : ∀ i < M, B i ⊆ G i) (hf : ∀ i < M, F i ⊆ G i)
    (hD : ∑ i ∈ range M, ∑ t ∈ Ico (a i) (b i), P i t ≤ D) :
    (∑ t ∈ range n, ∫ ω, (∑ i ∈ range M,
      if DenseDecode.active P (fun _ => s) (records P s a b M) i t then
        σ i * (blockNoiseAt μ X (S t) (B i) (X ω) - blockNoiseAt μ X (S t) (F i) (X ω))
      else 0) ^ 2 ∂μ) ≤ 8 * (1 + ∫ ω, X ω ^ 2 ∂μ) * w * D := by
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine v.decoded_variance μ (fun i t ω => σ i *
    (blockNoiseAt μ X (S t) (B i) (X ω) - blockNoiseAt μ X (S t) (F i) (X ω)))
    (by positivity) ?_ hD
  intro i hi t
  obtain ⟨l, hl⟩ := hG i hi
  rw [hP i hi t, hl]
  simp only [mul_pow, integral_const_mul]
  apply (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
    ((sq_le_one_iff_abs_le_one _).mpr (hσ i hi))).trans
  exact integral_blockNoiseAt_sub_sq_le hX hμ hpos (S t) (hB i hi) (hF i hi)
    (hl ▸ hb i hi) (hl ▸ hf i hi)

end Valid

/-- Loss in a single subblock from removing the two ends of the interval. -/
theorem lost_subblock {K : ℝ → ℝ} {Q : ℕ → ℝ} {A : Finset ℤ} {l : ℤ}
    (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ) (v : ClockCut.Valid Q s)
    (hQ : ∀ t, Q t = blockClock K (Ico l (l+w)) (S t))
    (hA : A.Nonempty) (ha : A ⊆ Ico l (l+w)) (hq : (w : ℝ) ≤ q * A.card)
    (i j : ℕ) :
    |∑ t ∈ Ico i j \ cut Q s i j, blockClock K A (S t)| ≤ 4 * q * s := by
  have hAp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hq' : 0 ≤ q := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg w).trans hq) hAp
  rw [abs_of_nonneg (sum_nonneg fun _ _ => blockClock_nonneg hK _ _)]
  calc
    _ ≤ ∑ t ∈ Ico i j \ cut Q s i j, q * Q t := by
      refine sum_le_sum fun t _ => ?_
      have h := subblock_clock_le hK hA ha (S t)
      rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at h
      rw [hQ t]
      exact h.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hAp).mpr hq)
        (blockClock_nonneg hK _ _))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (v.lost_mass i j) hq').trans_eq (by ring)

/-- Each label incurs comparison error on the retained cut and a loss
from the discarded parts of both subblock clocks. -/
theorem single_error [IsProbabilityMeasure μ] {Q : ℕ → ℝ} {A H : Finset ℤ} {l : ℤ}
    (hX : Integrable X μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (S : ℕ → ℝ) (v : ClockCut.Valid Q s)
    (hQ : ∀ t, Q t = blockClock (clock μ X) (Ico l (l+w)) (S t))
    (hA : A.Nonempty) (hH : H.Nonempty)
    (ha : A ⊆ Ico l (l+w)) (hh : H ⊆ Ico l (l+w))
    (hqa : (w : ℝ) ≤ q * A.card) (hqh : (w : ℝ) ≤ q * H.card) (i j : ℕ) :
    |(∑ t ∈ Ico i j, (blockClock (clock μ X) A (S t) - blockClock (clock μ X) H (S t))) -
      (∑ t ∈ cut Q s i j, (blockNoise μ X S A t - blockNoise μ X S H t))| ≤
        2 * w + 8 * q * s := by
  let C (t : ℕ) := blockClock (clock μ X) A (S t) - blockClock (clock μ X) H (S t)
  apply (abs_sub_le _ (∑ t ∈ cut Q s i j, C t) _).trans
  rw [add_comm (2 * (w : ℝ)), ← sum_sdiff_eq_sub (cut_subset Q s i j)]
  apply add_le_add
  · rw [sum_sub_distrib]
    refine (abs_sub _ _).trans ?_
    have hK := clock_nonneg hX hμ
    exact (add_le_add (lost_subblock hK S v hQ hA ha hqa i j)
      (lost_subblock hK S v hQ hH hh hqh i j)).trans_eq (by ring)
  · refine block_noise_comparison μ X S hA hH ?_ _ _
    intro u hu z hz
    have h₁ := mem_Ico.mp (ha hu)
    have h₂ := mem_Ico.mp (hh hz)
    exact_mod_cast (show |u - z| ≤ (w : ℤ) from abs_le.mpr ⟨by omega, by omega⟩)

/-- Full assigned intervals compared to the observations of the policy
decoded from this path. -/
theorem Valid.realized_error [IsProbabilityMeasure μ] (v : Valid P s a b M n)
    (hX : Integrable X μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (S : ℕ → ℝ) (hP : ∀ i < M, ∀ t, P i t = blockClock (KiwiLean.P5a.clock μ X) (G i) (S t))
    (hσ : ∀ i < M, |σ i| ≤ 1) (hG : ∀ i < M, ∃ l : ℤ, G i = Ico l (l+w))
    (hB : ∀ i < M, (B i).Nonempty) (hF : ∀ i < M, (F i).Nonempty)
    (hb : ∀ i < M, B i ⊆ G i) (hf : ∀ i < M, F i ⊆ G i)
    (hqb : ∀ i < M, (w : ℝ) ≤ q * (B i).card)
    (hqf : ∀ i < M, (w : ℝ) ≤ q * (F i).card) :
    |(∑ i ∈ range M, σ i * ∑ t ∈ Ico (a i) (b i),
        (blockClock (KiwiLean.P5a.clock μ X) (B i) (S t) - blockClock (KiwiLean.P5a.clock μ X) (F i) (S t))) -
      (∑ t ∈ range n, ∑ i ∈ range M,
        if DenseDecode.active P (fun _ => s) (records P s a b M) i t then
          σ i * (blockNoise μ X S (B i) t - blockNoise μ X S (F i) t) else 0)| ≤
      M * (2 * (w : ℝ) + 8 * q * s) := by
  rw [v.sum_decoded (fun i t => σ i * (blockNoise μ X S (B i) t - blockNoise μ X S (F i) t)),
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range M, (2 * (w : ℝ) + 8 * q * s) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      obtain ⟨l, hl⟩ := hG i hi'
      rw [← mul_sum, ← mul_sub, abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hσ i hi')).trans
      have he := hP i hi'
      rw [hl] at he
      exact single_error hX hμ S (v.clock i hi') he (hB i hi') (hF i hi')
        (hl ▸ hb i hi') (hl ▸ hf i hi') (hqb i hi') (hqf i hi') _ _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end KiwiLean.P5a.DenseScan
