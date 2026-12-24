module

public import KiwiLean.P16a.QuantileOne

/-! Dense families in which each integer has at most one large prime.
Count the small supports by their squarefree products and use one
representative of each large prime. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Real Filter Asymptotics
open scoped Nat.Prime

namespace Dense

/-- Below the transition, any fixed multiple of U²/log U is at most log n.
For small U we compare directly to the exponential of half the iterated log. -/
lemma support_room {U : ℕ → ℝ} (htop : Tendsto U atTop atTop)
    (hu : U =o[atTop] (fun n => √(log n * log (log n)))) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * (U n)^2 ≤ log n * log (U n) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := hu.bound (sqrt_pos_of_pos (by positivity : 0 < 1 / (4*K)))
  filter_upwards [hL.eventually_gt_atTop 0, (tendsto_log_atTop.comp hL).eventually_ge_atTop (2*K),
    htop.eventually_gt_atTop 0, (tendsto_log_atTop.comp htop).eventually_ge_atTop 1,
    hs] with n hl hj hv hh h
  let L := log n
  let J := log L
  change 0 < L at hl
  change 2*K ≤ J at hj
  change 1 ≤ log (U n) at hh
  change ‖U n‖ ≤ √(1/(4*K)) * ‖√(L*J)‖ at h
  have hj' : 0 < J := by linarith
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos hv, abs_of_nonneg (sqrt_nonneg _)] at h
  rcases le_total J (4 * log (U n)) with hJ | hJ
  · have hh' := pow_le_pow_left₀ hv.le h 2
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)] at hh'
    field_simp at hh'
    change _ ≤ L * _
    linarith only [hh', mul_le_mul_of_nonneg_left hJ hl.le]
  have h₁ : K ≤ exp (J/2) := by linarith only [hj, add_one_le_exp (J/2)]
  have h₂ : (U n)^2 ≤ exp (J/2) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [hJ]
  calc
    _ ≤ exp (J/2) * exp (J/2) := mul_le_mul h₁ h₂ (sq_nonneg _) (exp_pos _).le
    _ = L := by rw [← exp_add, add_halves, exp_log hl]
    _ ≤ L * log (U n) := le_mul_of_one_le_right hl.le hh

private lemma enough_pairs {U L C ε t : ℝ} (ht : 0 < t) (hL : log t = L - U)
    (hv : 0 < U) (hh : 0 < log U)
    (hroom : (2*(1+ε)*C+42) * U^2 ≤ L * log U) :
    exp ((1+ε)*U/log U * (C*U)) ^ 2 * (10*U) < t/4 := by
  have h : (1+ε)*U/log U * (C*U) + (1+ε)*U/log U * (C*U) + 40*U < log t := by
    rw [hL]
    field_simp
    linarith only [hroom, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hv) hv.le,
      hv, sq_nonneg U]
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_assoc, show 10*U*4 = 40*U by ring]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (show 40*U ≤ exp (40*U) by linarith only [add_one_le_exp (40*U)]) (sq_nonneg _)) ?_
  rw [sq, ← exp_add, ← exp_add]
  exact (exp_lt_exp.mpr h).trans_eq (exp_log ht)

end Dense

/-- The dense upper bound for a family with at most one large prime per member.
No restriction on prime multiplicities is necessary. -/
theorem dense_one {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    (hu : (fun n : ℕ => log ((n:ℝ)/t n)) =o[atTop] (fun n => √(log n * log (log n))))
    {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      ∀ R : ℕ, (1+2*ε)*4*U/log U ≤ (R:ℝ) → (R:ℝ) ≤ 10*U →
        ∀ A ⊆ Icc 1 n, (π n:ℝ)+(t n:ℝ)/4 ≤ (A.card:ℝ) →
        (∀ x ∈ A, ((x.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ exp (C*U))).card:ℝ) ≤
          (1+ε)*U/log U ∧ (x.primeFactors.filter (fun p : ℕ => exp (C*U) < (p:ℝ))).card ≤ 1) →
        Witness A R := by
  let V (n : ℕ) := log ((n:ℝ)/t n)
  have htop : Tendsto V atTop atTop := by
    have hJ := tendsto_log_atTop.comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_atTop_mono' atTop ?_ hJ
    filter_upwards [ht, hj.bound (by norm_num : (0:ℝ) < 1)] with n hn h
    have ht' : 0 < (t n:ℝ) := Nat.cast_pos.mpr hn.1
    have hv : 0 ≤ V n := log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr hn.2))
    change ‖log (log n)‖ ≤ 1 * ‖V n‖ at h
    rw [norm_eq_abs, norm_eq_abs, one_mul, abs_of_nonneg hv] at h
    exact (le_abs_self _).trans h
  filter_upwards [ht, eventually_ge_atTop 2, htop.eventually_gt_atTop 1,
    htop.eventually (isLittleO_log_id_atTop.bound he),
    Dense.support_room htop hu (by positivity : 0 < 2*(1+ε)*C+42)]
    with n ht' hn hv hlog hroom
  intro U R hlo hhi A hA hcard hgood
  change 1 < U at hv
  have hh := log_pos hv
  have hv' := zero_lt_one.trans hv
  have ht'' : 0 < (t n:ℝ) := Nat.cast_pos.mpr ht'.1
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  change ‖log U‖ ≤ ε * ‖U‖ at hlog
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos hh, abs_of_pos hv'] at hlog
  have hL : log (t n) = log n - U := by
    unfold U
    rw [log_div hn'.ne' ht''.ne', sub_sub_cancel]
  have hpair := Dense.enough_pairs ht'' hL hv' hh (C := C) (ε := ε) hroom
  let S (x : ℕ) := x.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ exp (C*U))
  have hsize (x : ℕ) (hx : x ∈ A) : ((S x).card:ℝ) ≤ (1+ε)*U/log U := (hgood x hx).1
  have hprime (x : ℕ) (_ : x ∈ A) (z : ℕ) (hz : z ∈ S x) : z.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hz).1
  have hlabel (x : ℕ) (hx : x ∈ A) :
      ∃ p ∈ Nat.primesLE n, x.primeFactors ⊆ insert p (S x) :=
    QuantileOne.label hn (mem_Icc.mp (hA hx)).2 (hgood x hx).2
  choose! p hp hc using hlabel
  have hfit (x : ℕ) (hx : x ∈ A) : 4*(S x).card + 2 ≤ R := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    have hslack : 4*((1+ε)*U/log U) + 2 ≤ (1+2*ε)*4*U/log U := by
      field_simp
      linarith only [hlog, hh]
    linarith only [hlo, hslack, hsize x hx]
  let Z := exp ((1+ε)*U/log U * (C*U))
  have hprod (x : ℕ) (hx : x ∈ A) : ∏ z ∈ S x, z ≤ ⌊Z⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_prod]
    refine le_trans (b := ∏ _z ∈ S x, exp (C*U))
      (prod_le_prod₀ (fun _ _ => by positivity) (fun z hz => (mem_filter.mp hz).2)) ?_
    unfold Z
    rw [prod_const, ← exp_nat_mul, exp_le_exp]
    exact mul_le_mul_of_nonneg_right (hsize x hx) (by positivity)
  have hc' : ((A.image S).card:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (QuantileOne.support_count hprime hprod)).trans
      (Nat.floor_le (exp_pos _).le)
  have hcnt : π n + (A.image S).card ^ 2 * R < A.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    exact lt_of_lt_of_le (add_lt_add_right
      (lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (by positivity) hc' 2) hhi
        (by positivity) (sq_nonneg _)) hpair) _) hcard
  obtain ⟨P,hP,hpr,hs⟩ := QuantileOne.finite p S hp hprime hc hfit hcnt
  obtain ⟨Q,hQ,hq,hqr⟩ := pad_primes hpr hP
  exact ⟨Q,hq,hqr,hs.trans_le (card_le_card (supported_mono Subset.rfl hQ))⟩

end KiwiLean.P16a
