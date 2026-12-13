module

public import KiwiLean.P5a.Scale

/-! Interpolating almost sure estimates between consecutive powers of two. -/

@[expose] public section

namespace KiwiLean.P5a

open Real Filter MeasureTheory

/-- Both endpoint factors for `2^m ≤ n < 2^(m+1)` are controlled by
`log (log n)`, including integer rounding. -/
private lemma ceil_log_bound {m n t : ℕ} (hm : 4 ≤ m) (hn : 2^m ≤ n)
    (ht : m ≤ t) (ht' : t ≤ m + 1) :
    (⌈6 * log (t : ℝ)⌉₊ : ℝ) ≤ 20 * log (log (n : ℝ)) := by
  have htwo : 1 / 2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast hm
  have ht₀ : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have ht₁ : (t : ℝ) ≤ m + 1 := by exact_mod_cast ht'
  have hn' : (2 : ℝ)^m ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log (by positivity) hn'
  rw [Real.log_pow] at hlog
  have hsmall : (m : ℝ) / 2 ≤ log n := by
    linarith only [hlog, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hbase := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ log n by linarith)
  have hcomp := Real.log_le_log (by linarith : (0 : ℝ) < t)
    (show (t : ℝ) ≤ 2^2 * log n by linarith)
  rw [Real.log_mul (by norm_num) (by linarith : log (n : ℝ) ≠ 0), Real.log_pow] at hcomp
  norm_num at hcomp
  have hround := Nat.ceil_lt_add_one
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.log_nonneg ht₀))
  linarith only [hround, hcomp, hbase, htwo]

/-- A monotone quantity and its monotone comparison scale only need to be
compared on dyadic arguments, provided doubling the scale costs at most two. -/
theorem interpolate_dyadic {L M : ℕ → ℝ} (hL : Monotone L) (hM : Monotone M)
    (hL₀ : ∀ n, 0 ≤ L n) (hM₀ : ∀ n, 0 ≤ M n)
    (hd : ∀ n, M (n + n) ≤ 2 * M n)
    (he : ∀ᶠ m : ℕ in atTop,
      M (2^m) ≤ 8 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * L (2^m) ∧
      L (2^m) ≤ 3 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * M (2^m)) :
    ∀ᶠ n : ℕ in atTop,
      M n ≤ 400 * log (log (n : ℝ)) * L n ∧
      L n ≤ 400 * log (log (n : ℝ)) * M n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨2^(max k 4), fun n hn => ?_⟩
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))).trans hn) (by decide : 1 < (2 : ℕ))
  have hmk : max k 4 ≤ m := by
    have h := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hn.trans_lt hm')
    omega
  have h₀ := (hk m (by omega)).1
  have h₁ := (hk (m + 1) (by omega)).2
  have hb : M (2^(m + 1)) ≤ 2 * M (2^m) := by
    rw [pow_succ, mul_two]
    exact hd _
  have hc := ceil_log_bound (by omega : 4 ≤ m) hm le_rfl (by omega)
  have hc' := ceil_log_bound (by omega : 4 ≤ m) hm (Nat.le_succ m) le_rfl
  have hpos : 0 ≤ log (log (n : ℝ)) := by
    linarith only [hc, Nat.cast_nonneg (α := ℝ) ⌈6 * log (m : ℝ)⌉₊]
  constructor
  · calc
      _ ≤ 2 * M (2^m) := (hM hm'.le).trans hb
      _ ≤ 2 * (8 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * L n) :=
        mul_le_mul_of_nonneg_left (h₀.trans (mul_le_mul_of_nonneg_left (hL hm)
          (by positivity))) (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hc, hpos]) (hL₀ n)
  · calc
      _ ≤ 3 * (⌈6 * log ((m + 1 : ℕ) : ℝ)⌉₊ : ℝ) * M (2^(m + 1)) :=
        (hL hm'.le).trans h₁
      _ ≤ 3 * (⌈6 * log ((m + 1 : ℕ) : ℝ)⌉₊ : ℝ) * (2 * M n) := by
        exact mul_le_mul_of_nonneg_left
          (hb.trans (mul_le_mul_of_nonneg_left (hM hm) (by norm_num))) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hc', hpos]) (hM₀ n)

/-- Almost surely a dyadic comparison to the expected LIS implies the
corresponding comparison at every sufficiently large horizon. -/
theorem IID.ae_of_dyadic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (h : IID X μ)
    (he : ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      let L := (lis (2^m) (sample X ω) : ℝ)
      let M := meanLis X μ (2^m)
      M ≤ 8 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * L ∧ L ≤ 3 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * M) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      let L := (lis n (sample X ω) : ℝ)
      let M := meanLis X μ n
      M ≤ 400 * log (log (n : ℝ)) * L ∧ L ≤ 400 * log (log (n : ℝ)) * M := by
  refine he.mono fun ω hω => interpolate_dyadic
    (L := fun n => (lis n (sample X ω) : ℝ)) (M := meanLis X μ)
    (fun _ _ hij => Nat.cast_le.mpr (lis_mono _ hij))
    (fun _ _ hij => h.mean_mono hij) (fun _ => Nat.cast_nonneg _) ?_ h.mean_double hω
  intro n
  exact integral_nonneg fun ω => Nat.cast_nonneg _

end KiwiLean.P5a
