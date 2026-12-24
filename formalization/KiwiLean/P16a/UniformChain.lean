module

public import KiwiLean.P16a.ChainGrowth

/-! Uniform logarithmic losses for the prime-support chain construction. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

private lemma log_add_bound {a b : ℕ} {x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : log a ≤ x) (hb' : log b ≤ x) : log (a + b : ℕ) ≤ x + 1 := by
  have ha'' := (log_le_iff_le_exp (by positivity : 0 < (a : ℝ))).mp ha'
  have hb'' := (log_le_iff_le_exp (by positivity : 0 < (b : ℝ))).mp hb'
  rw [log_le_iff_le_exp (by positivity), Nat.cast_add, exp_add]
  have h : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  exact (show (a : ℝ) + b ≤ exp x * 2 by linarith).trans (mul_le_mul_of_nonneg_left h (exp_pos x).le)

private lemma nat_of_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : log a ≤ log b) : a ≤ b := by
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp h

/-- Rounding an exponential costs at most one in its log. Restricting to
primes costs at most J + 8, uniformly over the cutoffs used below. -/
private lemma pick_cutoff {L J y : ℝ} (hL : 8 ≤ L) (hJ : J = log L)
    (hy : 8 ≤ y) (hy' : y ≤ L) :
    ∃ k : ℕ, 4 ≤ k ∧ y - 1 ≤ log k ∧ log k ≤ y ∧
      ∀ a : ℕ, 0 < a → log a ≤ y - J - 8 → a ≤ π k := by
  have he : 8 ≤ exp y := by linarith [add_one_le_exp y]
  let k := ⌊exp y⌋₊
  have hk : 4 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by linarith
  refine ⟨k, hk, ?_, (log_le_iff_le_exp hk₀).mpr (Nat.floor_le (exp_pos y).le), ?_⟩
  · rw [le_log_iff_exp_le hk₀, exp_sub, div_le_iff₀ (exp_pos _)]
    have h : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h' : exp y < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  · intro a ha h
    have hp := primeCounting_mul_log_lower he
    rw [log_exp] at hp
    change exp y * (log 2 / 4) ≤ (π k : ℝ) * y at hp
    have h₁ : exp y * (1 / 8) ≤ (π k : ℝ) * L :=
      (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : 1/8 ≤ log 2 / 4)
        (exp_pos y).le).trans (hp.trans (mul_le_mul_of_nonneg_left hy' (by positivity)))
    have h₀ : 0 < L := by linarith
    have hh : log a ≤ y - (J+8) := by linarith
    rw [log_le_iff_le_exp (by positivity), exp_sub, exp_add, hJ, exp_log h₀,
      le_div_iff₀ (by positivity), ← mul_assoc] at hh
    have hu : (a:ℝ)*L*8 ≤ exp y :=
      (mul_le_mul_of_nonneg_left (show 8 ≤ exp 8 by linarith [add_one_le_exp (8:ℝ)])
        (show 0 ≤ (a:ℝ)*L by positivity)).trans hh
    exact_mod_cast (le_of_mul_le_mul_right
      (show (a:ℝ)*L ≤ (π k:ℝ)*L by linarith only [hu,h₁]) h₀)

private lemma chain_counts {t N m K l U W n : ℕ}
    (ht : 0 < t) (hm : m = N + t) (hN : N ≤ π U) (h₄ : 4 ≤ N) (hK : 4 ≤ K)
    (hs : 4^4 * m * K ^ 2 ≤ N ^ 3)
    (hW : N + 2 * m ≤ π W) (hS : N + m * (l + 2) ≤ π (Nat.sqrt n))
    (hw : W ≤ Nat.sqrt n) (hn : U ^ 2 * W ≤ n) :
    K * (l + 2) ≤ f (π n + t) n := by
  obtain ⟨P, hp, hcard⟩ := exists_prime_pool hN
  subst N
  obtain ⟨A, _, ha, h₁, h₂⟩ := exists_sparse_of_size (by decide : 3 ≤ 4) h₄ hK hs
  obtain ⟨b, hi, h₃, h₅⟩ := supply_private_primes hW hS hw
  exact chain_lower ht hm hp ha h₁ h₂ hi h₃ h₅ hn

private lemma log_chain {n t : ℕ} {L J T : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hL : L = log n) (hJ : J = log L) (hj : 100 ≤ J) (hl : 10000*J ≤ L)
    (h₀ : log t + J ≤ T) (h₁ : L / 3 ≤ T) (h₂ : T ≤ 7 * L / 15 + J) :
    (5*L - 9*T)/4 - J - 1000 ≤ log (f (π n + t) n) := by
  have pick := @pick_cutoff L J
  have hL₈ : 8 ≤ L := by linarith
  obtain ⟨N, hN, hNa, hNb, _⟩ := @pick ((L-T)/2 - J - 60) hL₈ hJ (by linarith) (by linarith)
  obtain ⟨U, hU, _, hUb, hUp⟩ := @pick ((L-T)/2 - 30) hL₈ hJ (by linarith) (by linarith)
  obtain ⟨W, hW, _, hWb, hWp⟩ := @pick (T + 30) hL₈ hJ (by linarith) (by linarith)
  obtain ⟨R, hR, _, hRb, hRp⟩ := @pick (L/2) hL₈ hJ (by linarith) (by linarith)
  obtain ⟨l, hl₄, hla, hlb, _⟩ := @pick (L/2 - T - 30) hL₈ hJ (by linarith) (by linarith)
  obtain ⟨K, hK, hKa, hKb, _⟩ := @pick ((3*L-5*T)/4 - J - 120) hL₈ hJ
    (by linarith) (by linarith)
  have hN₀ : 0 < N := by omega
  have hU₀ : 0 < U := by omega
  have hW₀ : 0 < W := by omega
  have hK₀ : 0 < K := by omega
  have hl₀ : 0 < l := by omega
  let m := N+t
  have hm₀ : 0 < m := by unfold m; omega
  have hm : log m ≤ T - J + 1 :=
    log_add_bound hN₀ ht (by linarith only [hNb,h₁]) (by linarith only [h₀])
  have hlog2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog4 : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hlen : log (l+2 : ℕ) ≤ L/2 - T - 30 + 1 :=
    log_add_bound hl₀ (by decide : 0 < 2) hlb (by
      push_cast
      linarith only [hl,h₂,hj,hlog2])
  have hsqrt : ∀ a : ℕ, 0 < a → log a ≤ L/2 → a ≤ Nat.sqrt n := by
    intro a ha ha'
    rw [Nat.le_sqrt, ← sq]
    apply nat_of_log (by positivity) hn
    rw [Nat.cast_pow, log_pow]
    push_cast
    linarith only [ha',hL]
  have hu : N ≤ π U := hUp _ hN₀ (by linarith only [hNb])
  have hw : W ≤ Nat.sqrt n := hsqrt W hW₀ (by linarith only [hWb,h₂,hl,hj])
  have hn' : U^2 * W ≤ n := by
    apply nat_of_log (by positivity) hn
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith only [hUb,hWb,hL]
  have hs : 4^4 * m * K ^ 2 ≤ N ^ 3 := by
    apply nat_of_log (by positivity) (by positivity)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow]
    push_cast
    linarith only [hlog4, hNa, hm, hKb]
  have hend : N + 2*m ≤ π W := by
    apply hWp _ (by positivity)
    refine (log_add_bound hN₀ (by positivity : 0 < 2*m)
      (x := T-J+2) (by linarith only [hNb,h₁]) ?_).trans (by linarith only)
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    linarith only [hm, hlog2]
  have htotal : N + m*(l+2) ≤ π (Nat.sqrt n) := by
    refine le_trans (hRp _ (by positivity) ?_)
      (Nat.monotone_primeCounting (hsqrt R (by omega) hRb))
    refine (log_add_bound hN₀ (by positivity : 0 < m*(l+2))
      (x := L/2-J-28) (by linarith only [hNb,h₁,hj,hl]) ?_).trans (by linarith only)
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    linarith only [hm, hlen]
  have hf := chain_counts ht (m := m) rfl hu hN hK hs hend htotal hw hn'
  have hf' : K*l ≤ f (π n + t) n := (Nat.mul_le_mul_left K (by omega : l ≤ l+2)).trans hf
  refine le_trans ?_ (log_le_log (by positivity : 0 < ((K*l : ℕ) : ℝ)) (Nat.cast_le.mpr hf'))
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  linarith only [hKa,hla]

/-- The shifted chain estimate is uniform over all log cutoffs T in the
indicated range. The extra J at the upper end allows the same bound to
also give a uniform estimate for the polynomial exponent. -/
theorem shifted_chain_lower :
    ∀ᶠ n : ℕ in atTop, 0 < log n ∧ 100 ≤ log (log n) ∧
      ∀ t : ℕ, 1 ≤ t → ∀ T : ℝ, log t + log (log n) ≤ T → log n / 3 ≤ T →
        T ≤ 7 * log n / 15 + log (log n) →
          (5*log n - 9*T)/4 - log (log n) - 1000 ≤ log (f (π n + t) n) := by
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := isLittleO_log_id_atTop.bound (show (0:ℝ) < 1 / 10000 by norm_num)
  filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_gt_atTop 0),
    hL.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 100)),
    hL.eventually hsmall] with n hn hn' hj hsmall'
  change 0 < log n at hn'
  change 100 ≤ log (log n) at hj
  change ‖log (log n)‖ ≤ 1 / 10000 * ‖log n‖ at hsmall'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn',
    abs_of_pos (by linarith : 0 < log (log n))] at hsmall'
  have hl : 10000 * log (log n) ≤ log n := by linarith
  exact ⟨hn', hj, fun t ht _ => log_chain hn ht rfl rfl hj hl⟩

/-- Uniform in the integer parameter, including the flat part of the exponent.
The maximum in the choice of T sizes the pools for the transition point
whenever the requested excess is smaller. -/
theorem uniform_chain_lower :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n → log t / log n ≤ 7/15 →
      B (log t / log n) - 1000 * (log (log n) / log n) ≤ log (f (π n + t) n) / log n := by
  filter_upwards [shifted_chain_lower] with n hn
  obtain ⟨hn', hj, hchain⟩ := hn
  intro t ht _ hθ
  have hm : max (log n / 3) (log t) ≤ 7 * log n / 15 :=
    max_le (by linarith) (by linarith [(div_le_iff₀ hn').mp hθ])
  have hf := hchain t ht (max (log n / 3) (log t) + log (log n))
    (by linarith only [le_max_right (log n / 3) (log t)])
    (by linarith only [hj, le_max_left (log n / 3) (log t)])
    (by linarith only [hm])
  rw [le_div_iff₀ hn']
  rcases le_total (log t / log n) (1/3) with hd | hd
  · rw [B_eq_half hd]
    rw [max_eq_left (by linarith [(div_le_iff₀ hn').mp hd] : log t ≤ log n / 3)] at hf
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
    linarith
  · rw [B_eq_chain hd hθ]
    rw [max_eq_right (by linarith [(le_div_iff₀ hn').mp hd] : log n / 3 ≤ log t)] at hf
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div, sub_mul, mul_assoc,
      div_mul_cancel₀ _ hn'.ne']
    linarith

end KiwiLean.P16a
