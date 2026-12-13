module

public import KiwiLean.P16a.DenseLowerMoment

/-! A pool consisting of the multiples of a primorial. -/
@[expose] public section
namespace KiwiLean.P16a.Dense
open Finset Filter Real
open scoped Nat.Prime
noncomputable section

private lemma enough_multiples {m t : ℕ} (ht : 1 ≤ t) (hm : 8*t ≤ m) :
    π m + t ≤ m := by
  have he := Nat.primeCounting_add_le (a := 2) (k := 2) (by decide) le_rfl (m-2)
  have hc : π 2 = 1 := by decide
  rw [hc, Nat.totient_two, one_mul, show 2 + (m-2) = m by omega] at he
  omega

private lemma from_multiples {Q n t : ℕ} (ht : 1 ≤ t) (hq : 0 < Q)
    (hqq : Q * Q ≤ n) (htq : 8*t * Q ≤ n) :
    Q.primeFactors.card ≤ f (π n+t) n := by
  let m := n / Q
  have hqm : Q ≤ m := (Nat.le_div_iff_mul_le hq).mpr hqq
  have hm := enough_multiples ht ((Nat.le_div_iff_mul_le hq).mpr htq)
  have hc : (Nat.primesLE m).card + t ≤ (multiples n Q).card := by
    rw [multiples_card _ hq, Nat.primesLE_card_eq_primeCounting]
    exact hm
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hc
  by_cases hp : Q.primeFactors.card = 0
  · omega
  suffices hh : Q.primeFactors.card - 1 + 1 ≤ f (π n+t) n by omega
  refine f_lower_pool (Nat.primesLE_mono (Nat.div_le_self n Q))
    (hX.trans (filter_subset _ _)) ?_ hc ht ?_
  · intro x hx p hp
    obtain ⟨hi,hd⟩ := mem_filter.mp (hX hx)
    obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hi
    obtain ⟨j,rfl⟩ := hd
    rw [Nat.primeFactors_mul hq.ne' (Nat.ne_of_gt (Nat.pos_of_mul_pos_left hx₁))] at hp
    refine Nat.mem_primesLE.mpr ⟨?_, ?_⟩
    · rcases mem_union.mp hp with h | h
      · exact (Nat.le_of_mem_primeFactors h).trans hqm
      · exact (Nat.le_of_mem_primeFactors h).trans
          ((Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm]))
    · exact (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  · intro S _ hs
    suffices he : supported X S = ∅ by simp [he]
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨hx,hw⟩ := mem_supported.mp hx
    obtain ⟨hi,hd⟩ := mem_filter.mp (hX hx)
    have hsub : Q.primeFactors ⊆ x.primeFactors := by
      intro p hp
      obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hp,hdp.trans hd,Nat.ne_of_gt (mem_Icc.mp hi).1⟩
    have := card_le_card (hsub.trans hw)
    omega

private lemma product_bound {x u : ℝ} (hx : 8 ≤ x) (hxu : x * log x ≤ u/2) :
    ∃ Q : ℕ, 0 < Q ∧ Q.primeFactors.card = π ⌊x⌋₊ ∧ (Q:ℝ) ≤ exp (u/2) := by
  let P := Nat.primesLE ⌊x⌋₊
  let Q := ∏ p ∈ P, p
  have hp (p) (h : p ∈ P) := Nat.prime_of_mem_primesLE h
  have hc : P.card ≤ ⌊x⌋₊ := by
    have hsub : P ⊆ Icc 1 ⌊x⌋₊ := fun p h =>
      mem_Icc.mpr ⟨(hp p h).pos, Nat.le_of_mem_primesLE h⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hq : 0 < Q := prod_pos fun p h => (hp p h).pos
  refine ⟨Q,hq, (congrArg Finset.card (primeFactors_pool_prod hp)).trans
    (Nat.primesLE_card_eq_primeCounting _), ?_⟩
  have hfl := Nat.floor_le (by linarith : 0 ≤ x)
  have he : (Q:ℝ) ≤ x ^ P.card := by
    have hh : Q ≤ ⌊x⌋₊ ^ P.card := P.prod_le_pow_card (fun p => p) _
      (fun p hp => Nat.le_of_mem_primesLE hp)
    exact le_trans (by exact_mod_cast hh : (Q:ℝ) ≤ (⌊x⌋₊ : ℝ)^P.card)
      (pow_le_pow_left₀ (by positivity) hfl _)
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr hq)).mp
  refine (log_le_log (Nat.cast_pos.mpr hq) he).trans ?_
  rw [log_pow]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hfl)
    (log_nonneg (by linarith))).trans hxu

private lemma exp_budget {n t Q : ℕ} {u : ℝ} (ht : 1 ≤ t)
    (hu : u = log ((n:ℝ)/t)) (hu' : 2*log 8 ≤ u)
    (hn : 0 < n) (hq : (Q:ℝ) ≤ exp (u/2)) :
    Q*Q ≤ n ∧ 8*t*Q ≤ n := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₈ : 8 ≤ exp (u/2) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ)<8)).mp (by linarith)
  have hh : exp (u/2) * exp (u/2) = (n:ℝ) / t := by
    rw [← exp_add, add_halves, hu, exp_log (by positivity)]
  have he : (Q:ℝ) * Q ≤ n := by
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) hq).trans ?_
    rw [hh]
    exact div_le_self (Nat.cast_nonneg _) ht'
  have he' : 8 * (t:ℝ) * Q ≤ n := by
    rw [mul_right_comm]
    exact (le_div_iff₀ (by positivity : 0 < (t:ℝ))).mp
      ((mul_le_mul h₈ hq (by positivity) (exp_pos _).le).trans_eq hh)
  exact ⟨by exact_mod_cast he, by exact_mod_cast he'⟩

lemma eventually_log_linear {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, log u ≤ ε * u := by
  filter_upwards [isLittleO_log_id_atTop.bound he, eventually_gt_atTop 0] with u hu hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hp] at hu
  exact (le_abs_self _).trans hu

/-- The parameter `u` only has to exceed an absolute constant. Using
the elementary estimate for the primorial loses a second log factor. -/
theorem from_product : ∀ᶠ u : ℝ in atTop, ∀ n t : ℕ, 0 < n → 1 ≤ t →
    u = log ((n:ℝ)/t) →
    log 2 / 8 * u ≤ (f (π n+t) n : ℝ) * (log u)^2 := by
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_log_linear (by norm_num : (0:ℝ) < 1 / 16),
    eventually_ge_atTop (2*log 8)] with u hu hl hsmall hlarge
  intro n t hn ht he
  let x := u / (2 * log u)
  have hl' : 0 < log u := by linarith
  have hx : 8 ≤ x := (le_div_iff₀ (by positivity : 0 < 2*log u)).mpr (by linarith)
  have hx' : x ≤ u := div_le_self hu.le (by linarith)
  have hxp : 0 < x := by linarith
  have heq : x * (2 * log u) = u := div_mul_cancel₀ _ (by positivity)
  have hxu : x * log x ≤ u/2 := by
    linarith only [heq, mul_le_mul_of_nonneg_left (log_le_log hxp hx') hxp.le]
  obtain ⟨Q,hq,hc,hQ⟩ := product_bound hx hxu
  obtain ⟨hq₁,hq₂⟩ := exp_budget ht he hlarge hn hQ
  have hf := from_multiples ht hq hq₁ hq₂
  rw [hc] at hf
  have hf' : x * (log 2 / 4) ≤ (f (π n+t) n:ℝ) * log u :=
    (primeCounting_mul_log_lower hx).trans
      (mul_le_mul (Nat.cast_le.mpr hf) (log_le_log hxp hx') (log_nonneg (by linarith))
        (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hf' hl'.le,
    congrArg (fun z => z * log 2) heq]

end
end KiwiLean.P16a.Dense
