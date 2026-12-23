import KiwiLean.R200.Uniform
import KiwiLean.R209.SmallOrderCounting
import KiwiLean.R209.SmallOrderNumerics

namespace KiwiLean.R200

open KiwiLean.R209

theorem cast_eq_sum_range_indicators (L p : ℕ) (hL : L ≤ p) :
    (L : ℝ) = ∑ h ∈ Finset.range p, if h < L then (1 : ℝ) else 0 := by
  classical
  rw [Finset.sum_boole]
  have hfilter : (Finset.range p).filter (fun h => h < L) = Finset.range (min L p) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.card_range, min_eq_left hL]

theorem uniformAvg_eq_sum_tail {α : Type*} [Fintype α] [Nonempty α]
    (L : α → ℕ) (p : ℕ) (hL : ∀ a, L a ≤ p) :
    uniformAvg (fun a => (L a : ℝ)) =
      ∑ h ∈ Finset.range p,
        (((Finset.univ.filter fun a => h < L a).card : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
  classical
  unfold uniformAvg
  simp_rw [cast_eq_sum_range_indicators _ _ (hL _)]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_boole]
  simp only [div_eq_mul_inv, Finset.sum_mul]

abbrev Order (p : ℕ) := Equiv.Perm (Fin p)

noncomputable def orderLCS {p : ℕ} (reference candidate : Order p) : ℕ :=
  commonOrderLength reference candidate

noncomputable def uniformOrderMean {p : ℕ} (reference : Order p) : ℝ :=
  uniformAvg (fun candidate : Order p => (orderLCS reference candidate : ℝ))

theorem orderLCS_le {p : ℕ} (reference candidate : Order p) : orderLCS reference candidate ≤ p := by
  apply commonOrderLength_le
  intro s _
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ s

theorem mem_tail_iff {p : ℕ} (reference candidate : Order p) (h : ℕ) :
    h ≤ orderLCS reference candidate ↔
      candidate ∈ forbiddenPermutations ({reference} : Finset (Order p)) h := by
  rw [mem_forbiddenPermutations]
  simp only [Finset.mem_singleton, exists_eq_left]
  rfl

theorem tail_card_mul_factorial_le {p : ℕ} (reference : Order p) (h : ℕ) :
    ((Finset.univ.filter fun candidate : Order p => h ≤ orderLCS reference candidate).card) *
        h.factorial ≤
      p.choose h * p.factorial := by
  classical
  have hset : (Finset.univ.filter fun candidate : Order p => h ≤ orderLCS reference candidate) =
      forbiddenPermutations ({reference} : Finset (Order p)) h := by
    ext candidate
    rw [Finset.mem_filter, mem_tail_iff]
    simp only [Finset.mem_univ, true_and]
  rw [hset]
  simpa only [Finset.card_singleton, one_mul, Fintype.card_fin] using
    (forbiddenPermutations_card_mul_le ({reference} : Finset (Order p)) h)

theorem tail_probability_le_choose_ratio {p : ℕ} (reference : Order p) (h : ℕ) :
    (((Finset.univ.filter fun candidate : Order p => h ≤ orderLCS reference candidate).card : ℕ) : ℝ) /
        (p.factorial : ℝ) ≤
      (p.choose h : ℝ) / (h.factorial : ℝ) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [Nat.cast_mul] using
    (Nat.cast_le (α := ℝ)).mpr (tail_card_mul_factorial_le reference h)

theorem uniformOrderMean_eq_sum_tail {p : ℕ} (reference : Order p) :
    uniformOrderMean reference =
      ∑ h ∈ Finset.range p,
        (((Finset.univ.filter fun candidate : Order p =>
          h + 1 ≤ orderLCS reference candidate).card : ℕ) : ℝ) / (p.factorial : ℝ) := by
  classical
  have h := uniformAvg_eq_sum_tail (fun candidate : Order p => orderLCS reference candidate)
    p (orderLCS_le reference)
  simpa only [uniformOrderMean, Fintype.card_perm, Fintype.card_fin, Nat.lt_iff_add_one_le] using h

theorem tail_probability_le_one {p : ℕ} (reference : Order p) (h : ℕ) :
    (((Finset.univ.filter fun candidate : Order p => h ≤ orderLCS reference candidate).card : ℕ) : ℝ) /
        (p.factorial : ℝ) ≤ 1 := by
  classical
  apply (div_le_one (by positivity)).mpr
  have hcard := Finset.card_le_card
    (Finset.filter_subset (fun candidate : Order p => h ≤ orderLCS reference candidate) Finset.univ)
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using
    (Nat.cast_le (α := ℝ)).mpr hcard

theorem tail_probability_le_exp {p : ℕ} (reference : Order p) {h : ℕ} (hh : 0 < h)
    (threshold : 16 * (p : ℝ) ≤ (h : ℝ) ^ 2) :
    (((Finset.univ.filter fun candidate : Order p => h ≤ orderLCS reference candidate).card : ℕ) : ℝ) /
        (p.factorial : ℝ) ≤ Real.exp (-(h : ℝ) / 2) := by
  exact (tail_probability_le_choose_ratio reference h).trans
    (small_order_choose_ratio_le_decay hh threshold)

theorem uniformOrderMean_le_of_sixteen_le {p : ℕ} (hp : 16 ≤ p) (reference : Order p) :
    uniformOrderMean reference ≤ 8 * Real.sqrt (p : ℝ) := by
  classical
  let H : ℕ := ⌈4 * Real.sqrt (p : ℝ)⌉₊
  let tail (h : ℕ) : ℝ :=
    (((Finset.univ.filter fun candidate : Order p =>
      h + 1 ≤ orderLCS reference candidate).card : ℕ) : ℝ) / (p.factorial : ℝ)
  have hpR : (16 : ℝ) ≤ (p : ℝ) := (Nat.cast_le (α := ℝ)).mpr hp
  have h16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx4 : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← h16]
    exact Real.sqrt_le_sqrt hpR
  have hsquare : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hHp : H ≤ p := by
    apply Nat.ceil_le.mpr
    have hprod : 0 ≤ Real.sqrt (p : ℝ) * (Real.sqrt (p : ℝ) - 4) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    nlinarith
  have hHlow : 4 * Real.sqrt (p : ℝ) ≤ (H : ℝ) := by
    simpa only [H] using Nat.le_ceil (4 * Real.sqrt (p : ℝ))
  have hHhigh : (H : ℝ) < 4 * Real.sqrt (p : ℝ) + 1 := by
    simpa only [H] using Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.sqrt (p : ℝ) by positivity)
  have hmean : uniformOrderMean reference = ∑ h ∈ Finset.range p, tail h := by
    simpa only [tail] using uniformOrderMean_eq_sum_tail reference
  have hfirst : (∑ h ∈ Finset.range H, tail h) ≤ (H : ℝ) := by
    calc
      (∑ h ∈ Finset.range H, tail h) ≤ ∑ _h ∈ Finset.range H, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro h _
        exact tail_probability_le_one reference (h + 1)
      _ = (H : ℝ) := by simp
  have hsecond : (∑ h ∈ Finset.Ico H p, tail h) ≤ 3 := by
    calc
      (∑ h ∈ Finset.Ico H p, tail h) ≤
          ∑ h ∈ Finset.Ico H p, Real.exp (-((h + 1 : ℕ) : ℝ) / 2) := by
        apply Finset.sum_le_sum
        intro h hh
        apply tail_probability_le_exp reference (by omega)
        have hhH : H ≤ h + 1 := by
          have := (Finset.mem_Ico.mp hh).1
          omega
        have hhHreal : (H : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := (Nat.cast_le (α := ℝ)).mpr hhH
        have hbase : 4 * Real.sqrt (p : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := hHlow.trans hhHreal
        have hpow := pow_le_pow_left₀ (show 0 ≤ 4 * Real.sqrt (p : ℝ) by positivity) hbase 2
        nlinarith
      _ ≤ 3 := sum_exp_neg_half_tail_le_three H p
  rw [hmean, ← Finset.sum_range_add_sum_Ico tail hHp]
  calc
    (∑ h ∈ Finset.range H, tail h) + (∑ h ∈ Finset.Ico H p, tail h) ≤ (H : ℝ) + 3 :=
      add_le_add hfirst hsecond
    _ ≤ 8 * Real.sqrt (p : ℝ) := by nlinarith [Real.sqrt_nonneg (p : ℝ)]

theorem uniformOrderMean_le_of_lt_sixteen {p : ℕ} (hp : p < 16) (reference : Order p) :
    uniformOrderMean reference ≤ 8 * Real.sqrt (p : ℝ) := by
  have hmean : uniformOrderMean reference ≤ (p : ℝ) := by
    calc
      uniformOrderMean reference ≤ uniformAvg (fun _ : Order p => (p : ℝ)) := by
        apply uniformAvg_mono
        intro candidate
        exact (Nat.cast_le (α := ℝ)).mpr (orderLCS_le reference candidate)
      _ = (p : ℝ) := uniformAvg_const _
  have hpR : (p : ℝ) ≤ 16 := (Nat.cast_le (α := ℝ)).mpr (show p ≤ 16 by omega)
  have h16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx4 : Real.sqrt (p : ℝ) ≤ 4 := by
    rw [← h16]
    exact Real.sqrt_le_sqrt hpR
  have hsquare : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hprod : 0 ≤ Real.sqrt (p : ℝ) * (4 - Real.sqrt (p : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hp_le : (p : ℝ) ≤ 4 * Real.sqrt (p : ℝ) := by nlinarith
  exact hmean.trans (by nlinarith [Real.sqrt_nonneg (p : ℝ)])

theorem uniformOrderMean_le {p : ℕ} (reference : Order p) :
    uniformOrderMean reference ≤ 8 * Real.sqrt (p : ℝ) := by
  by_cases hp : 16 ≤ p
  · exact uniformOrderMean_le_of_sixteen_le hp reference
  · exact uniformOrderMean_le_of_lt_sixteen (by omega) reference

end KiwiLean.R200
