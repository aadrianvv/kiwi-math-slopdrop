module

public import KiwiLean.P16a.DenseFirstSupply
public import KiwiLean.P16a.QuantileLower

/-! The first dense lower bound. Members of one sufficiently large
prime-factor level have all their primes below n/k!. The factorial
in the level count cancels the cost of this entire prime pool. -/
@[expose] public section

namespace KiwiLean.P16a
open Finset Filter Real Asymptotics
open scoped Nat.Prime

namespace DenseFirst

private lemma from_level {n k t : ℕ} (ht : 0 < t)
    (hc : n / k.factorial + t ≤ #{x ∈ Icc 1 n | x.primeFactors.card = k+1}) :
    k + 1 ≤ f (π n+t) n := by
  let P := Nat.primesLE (n/k.factorial)
  let A := {x ∈ Icc 1 n | x.primeFactors.card = k+1}
  have hp : P.card ≤ n / k.factorial := by
    have hh : P ⊆ Icc 1 (n/k.factorial) := fun p h =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩
    simpa using card_le_card hh
  obtain ⟨X,hX,hcard⟩ := exists_subset_card_eq ((Nat.add_le_add_right hp t).trans hc)
  have he (x : ℕ) (hx : x ∈ X) : x.primeFactors.card = k+1 := (mem_filter.mp (hX hx)).2
  have hsub : X ⊆ Icc 1 n := hX.trans (filter_subset _ _)
  have hP : P ⊆ Nat.primesLE n := Nat.primesLE_mono (Nat.div_le_self _ _)
  refine f_lower_pool hP hsub ?_ hcard ht ?_
  · intro x hx
    exact quantile_prime_cutoff (r := k+2) (hsub hx) (he x hx).ge
  · intro S _ hs
    have hz : supported X S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨h₁,h₂⟩ := mem_supported.mp hx
      have := (he x h₁).symm.trans_le ((card_le_card h₂).trans hs)
      omega
    simp [hz]

/-- At the chosen level k, the logarithm of the reciprocal weight
is at most k log(U/J) plus a constant times k. -/
private lemma level_cost {U J ε : ℝ} {k : ℕ} (hj : 0 < J) (he : 0 < ε)
    (hJ : J ≤ ε/4*U) (hlog : 1 ≤ log (U/J)) (hlarge : 2*log 8/ε ≤ log (U/J))
    (hk : 0 < (k:ℝ)) (hk' : k * log (U/J) ≤ (1-ε)*U) :
    log (k.factorial:ℝ) - k * log (J/8) + 2*J ≤ U := by
  have hU : 0 < U := by
    have hpos := hj.trans_le hJ
    exact pos_of_mul_pos_right hpos (by positivity)
  have hkU : (k:ℝ) ≤ U := by
    linarith only [hk',mul_le_mul_of_nonneg_left hlog hk.le,mul_pos he hU]
  have hmain : (k:ℝ) * log (U/J) ≤ U := by linarith only [hk',mul_pos he hU]
  have h₈ : (k:ℝ)*log 8 ≤ ε/2*U := by
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hlarge) hk.le,
      mul_le_mul_of_nonneg_left hmain he.le]
  have hf := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos k))
    (show (k.factorial:ℝ) ≤ (k:ℝ)^k by exact_mod_cast Nat.factorial_le_pow k)
  rw [log_pow] at hf
  rw [log_div hU.ne' hj.ne'] at hk'
  rw [log_div hj.ne' (by norm_num)]
  linarith only [h₈,hf,hk',hJ,mul_le_mul_of_nonneg_left (log_le_log hk hkU) hk.le]

private lemma level_large {n k t : ℕ} (ht : 0 < (t:ℝ)) (hn : 1 < (n:ℝ))
    (hj : 0 < log (log n)) (hc : log 2 - log (log 2/8) ≤ log (log n))
    (hw : 2*log (log n) ≤ k*log (log (log n)/8))
    (hb : log (k.factorial:ℝ) - k * log (log (log n)/8) + 2*log (log n) ≤ log ((n:ℝ)/t)) :
    ((n / k.factorial:ℕ):ℝ) + t ≤
      (n:ℝ)*(log 2/8)/log n * ((log (log n)/8)^k / k.factorial) := by
  let M := (n:ℝ)*(log 2/8)/log n * ((log (log n)/8)^k / k.factorial)
  have hl := log_pos hn
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hM : 0 < M := by unfold M; positivity
  have he : log M = log n + log (log 2/8) - log (log n) +
      (k * log (log (log n)/8) - log k.factorial) := by
    unfold M
    rw [log_mul (by positivity) (by positivity),log_div (by positivity) hl.ne',
      log_mul (by positivity) (by positivity),log_div (by positivity) hf.ne',log_pow]
  have hpool : 2*((n:ℝ)/k.factorial) ≤ M := by
    rw [← log_le_log_iff (by positivity) hM,log_mul (by positivity) (by positivity),
      log_div (by positivity) hf.ne',he]
    linarith only [hc,hw]
  have hex : 2*(t:ℝ) ≤ M := by
    rw [log_div (by positivity) ht.ne'] at hb
    rw [← log_le_log_iff (by positivity) hM,log_mul (by positivity) ht.ne',he]
    linarith only [hc,hb]
  exact (add_le_add_left Nat.cast_div_le _).trans (show (n:ℝ)/k.factorial+t ≤ M by
    linarith only [hpool,hex])

end DenseFirst

open DenseFirst

/-- A fixed target accuracy only needs a fixed lower bound on U/J.
The supply estimate permits all U up to the transition scale. -/
theorem dense_first_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let U := log ((n:ℝ)/t)
      let J := log (log n)
      D*J ≤ U → U ≤ √(log n*J) → (1-ε)*(U/log (U/J)) ≤ (f (π n+t) n:ℝ) := by
  let e := min ε (1/2)
  have he : 0 < e := lt_min hε (by norm_num)
  have he' : e ≤ 1/2 := min_le_right _ _
  have hx : ∀ᶠ x : ℝ in atTop,
      1 ≤ log x ∧ 2*log 8/e ≤ log x ∧ log x ≤ (1/4)*x :=
    (tendsto_log_atTop.eventually_ge_atTop _).and
      ((tendsto_log_atTop.eventually_ge_atTop _).and
        (Dense.eventually_log_linear (by norm_num)))
  obtain ⟨B,hB⟩ := eventually_atTop.1 hx
  let D := max B (max (4/e) 2)
  have hd : 4/e ≤ D := (le_max_left ..).trans (le_max_right ..)
  refine ⟨D, le_trans (le_max_right ..) (le_max_right ..), ?_⟩
  have hJ := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [DenseFirst.supply, eventually_gt_atTop 1,
    hJ.eventually_ge_atTop 1,hJ.eventually_ge_atTop (8 * exp 2),
    hJ.eventually_ge_atTop (log 2 - log (log 2/8))] with n hs hn hj hj' hc
  intro t htn htle U J h₁ h₃
  let w := log (U/J)
  change 1 ≤ J at hj
  change 8 * exp 2 ≤ J at hj'
  have htpos : 0 < (t:ℝ) := Nat.cast_pos.mpr htn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hj₀ := zero_lt_one.trans_le hj
  have hu : 0 ≤ U := log_nonneg ((one_le_div htpos).mpr (Nat.cast_le.mpr htle))
  have hD : D ≤ U/J := (le_div_iff₀ hj₀).mpr h₁
  have h₂ : J ≤ e/4*U := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hd) hj₀.le,
      mul_le_mul_of_nonneg_left h₁ he.le]
  obtain ⟨hw,hw',hwsmall⟩ := hB (U/J) ((le_max_left ..).trans hD)
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hbig : 2*J ≤ (1-e)*(U/w) := by
    rw [← mul_div_assoc,le_div_iff₀ hw₀]
    have h : w * J ≤ 1/4 * U := by
      convert mul_le_mul_of_nonneg_right hwsmall hj₀.le using 1
      rw [mul_assoc,div_mul_cancel₀ _ hj₀.ne']
    linarith only [h,mul_le_mul_of_nonneg_right he' hu]
  let k := ⌊(1-e)*(U/w)⌋₊
  have hk : (k:ℝ) ≤ (1-e)*(U/w) := Nat.floor_le ((by positivity : 0 ≤ 2*J).trans hbig)
  have hk' : (1-e)*(U/w) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hkJ : J ≤ k := by linarith only [hbig,hk',hj]
  have hkU : (k:ℝ) ≤ U := hk.trans
    ((mul_le_of_le_one_left (div_nonneg hu hw₀.le) (by linarith only [he])).trans (div_le_self hu hw))
  have hkcost : k*w ≤ (1-e)*U := (le_div_iff₀ hw₀).mp (by rwa [mul_div_assoc])
  have hwgt : 2*J ≤ k*log (J/8) := by
    have hh := (le_log_iff_exp_le (show 0 < J/8 by positivity)).mpr
      (show exp 2 ≤ J/8 by linarith only [hj'])
    rw [mul_comm]
    exact mul_le_mul hkJ hh (by norm_num) (Nat.cast_nonneg _)
  have hcount := (level_large htpos hn' hj₀ hc hwgt
    (level_cost hj₀ he h₂ hw hw' (hj₀.trans_le hkJ) hkcost)).trans (hs k (hkU.trans h₃))
  have hnat := from_level htn (k := k) (n := n) (by exact_mod_cast hcount)
  change (1-ε)*(U/w) ≤ _
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ε (1/2)) 1)
    (div_nonneg hu hw₀.le)).trans (hk'.le.trans ?_)
  exact_mod_cast hnat

/-- At deficits J ≪ U ≪ √(LJ), the squarefree construction realizes
the first term U/log(U/J) up to arbitrarily small relative loss. -/
theorem dense_first_lower {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hlo : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ) / t n)))
    (hhi : (fun n : ℕ => log ((n:ℝ) / t n)) =o[atTop] (fun n => √(log n * log (log n)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1-ε) *
      (log ((n:ℝ)/t n) / log (log ((n:ℝ)/t n) / log (log n))) ≤ (f (π n+t n) n:ℝ) := by
  intro ε hε
  obtain ⟨D,hD,hs⟩ := dense_first_uniform ε hε
  have hd : 0 < D := by linarith
  filter_upwards [ht,hs,hlo.bound (inv_pos.mpr hd),hhi.bound zero_lt_one]
    with n ht' hs' h₁ h₂
  have hu := log_nonneg ((one_le_div (Nat.cast_pos.mpr ht'.1 : (0:ℝ) < t n)).mpr
    (Nat.cast_le.mpr ht'.2))
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg hu] at h₁
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg (sqrt_nonneg _),one_mul] at h₂
  exact hs' _ ht'.1 ht'.2 ((le_inv_mul_iff₀ hd).mp ((le_abs_self _).trans h₁)) h₂

end KiwiLean.P16a
