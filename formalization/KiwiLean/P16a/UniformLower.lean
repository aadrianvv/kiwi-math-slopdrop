module

public import KiwiLean.P16a.UniformLowerCore
public import KiwiLean.P16a.Exponent

/-! A uniform lower estimate in the range governed by the prime pool. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real
open scoped Nat.Prime

private theorem pool_arity {L T d J : ℝ} (hL : 0 < L)
    (hT : 1/3 ≤ T / L) (hT' : T < L) (hJ : 1 ≤ J)
    (he : d = D (T/L) * L) (hd : 100*J ≤ d) :
    ∃ (r : ℕ) (x : ℝ), 3 ≤ r ∧ (r:ℝ)*x = L ∧ 50*J ≤ x ∧ x ≤ T ∧
      T + ((r:ℝ)-2)*d = ((r:ℝ)-1)*x := by
  obtain ⟨r, hr, hterm⟩ := D_attained ((div_lt_one hL).mpr hT')
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hr₁ : 0 < (r:ℝ)-1 := by linarith
  have hr₂ : 0 < (r:ℝ)-2 := by linarith
  let x := L / r
  have hx : (r:ℝ)*x = L := mul_div_cancel₀ _ hr₀.ne'
  have hb : T + ((r:ℝ)-2)*d = ((r:ℝ)-1)*x := by
    rw [he, hterm, term]
    unfold x
    field_simp
    ring
  have hx' : 0 < x := div_pos hL hr₀
  have hxt : x ≤ T := by
    linarith only [(le_div_iff₀ hL).mp hT, hx, mul_le_mul_of_nonneg_right hr' hx'.le]
  refine ⟨r, x, hr, hx, ?_, hxt, hb⟩
  apply (mul_le_mul_iff_right₀ hr₁).mp
  linarith only [hb, mul_le_mul_of_nonneg_left hd hr₂.le,
    mul_le_mul_of_nonneg_right hr' (by linarith : 0 ≤ J), hx'.trans_le hxt]

private theorem pool_from_arity {n t r : ℕ} {d x J : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hJ : J = log (log n)) (hJ₁ : 1 ≤ J) (hJ₂ : log 32 ≤ J)
    (hJ₃ : -log (log 2 / 4) ≤ J) (hd : 100*J ≤ d)
    (hr : 3 ≤ r) (he : (r:ℝ)*x = log n) (hx : 50*J ≤ x) (hxt : x ≤ log t)
    (hb : log t + ((r:ℝ)-2)*d = ((r:ℝ)-1)*x) :
    d-100*J ≤ log (f (π n+t) n) := by
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hx' : 1 ≤ x := by linarith
  have hlr : log r ≤ J := by
    rw [hJ, ← he]
    exact log_le_log hr₀ (le_mul_of_one_le_right hr₀.le hx')
  have hlx : log x ≤ J := by
    rw [hJ, ← he]
    exact log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
  have h₈ : log 8 ≤ x := by
    have hh := log_le_log (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) ≤ 32)
    linarith only [hh,hJ₂,hJ₁,hx]
  obtain ⟨hp,hlp⟩ := log_pool_supply h₈ hlx hJ₃
  let U := ⌊exp x⌋₊
  let N := min (π U) t
  let R := ⌊exp (d-100*J)⌋₊
  have hN : 0 < N := lt_min hp ht
  have hR : 0 < R := Nat.floor_pos.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr hd))
  have hlN : x-2*J ≤ log N := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    unfold N
    rw [Nat.cast_min]
    apply le_min ((le_log_iff_exp_le (Nat.cast_pos.mpr hp)).mp hlp)
    exact (le_log_iff_exp_le (Nat.cast_pos.mpr ht)).mp (by linarith only [hxt,hJ₁])
  have hlm : log (↑(N+t:ℕ) : ℝ) ≤ log t + J := by
    have hm : N + t ≤ 2*t := by unfold N; omega
    apply (log_le_log (by positivity) (Nat.cast_le.mpr hm)).trans
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity)]
    linarith only [hJ₂, log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 32)]
  have hlR : log R ≤ d-100*J :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr hR)).mpr (Nat.floor_le (exp_pos _).le)
  have hU : U^r ≤ n := by
    have hh : (U:ℝ)^r ≤ n := by
      apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos x).le) r).trans
      rw [← exp_nat_mul, he, exp_log (by positivity)]
    exact_mod_cast hh
  obtain ⟨hrN, hchoose, hsize⟩ := pool_log_bounds hr hN (Nat.add_pos_left hN t) hR
    hJ₂ hx hd hb hlr hlN hlm hlR
  have hf := f_lower_sparse (min_le_left (π U) t) hr hrN hchoose hsize hU ht
  apply (le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos R) hf))).mpr
  exact (Nat.lt_floor_add_one (exp (d-100*J))).le.trans (by exact_mod_cast hf)

/-- Uniform in the excess, including the case when every optimizing arity
is large. When the main term is small the nonnegativity of the log suffices. -/
theorem uniform_pool_lower_of_third :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n → 1/3 ≤ log t / log n →
      D (log t / log n) - 100 * (log (log n) / log n) ≤ log (f (π n+t) n) / log n := by
  have hlim := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, hlim.eventually_ge_atTop 1,
    hlim.eventually_ge_atTop (log 32), hlim.eventually_ge_atTop (-log (log 2 / 4))]
    with n hn hJ₁ hJ₂ hJ₃
  intro t ht hk hθ
  have ht' : 0 < t := ht
  have hL : 0 < log n := log_pos (by exact_mod_cast hn)
  have hT : log t < log n := log_lt_log (by positivity) (Nat.cast_lt.mpr (by omega))
  rw [le_div_iff₀ hL, sub_mul, mul_assoc, div_mul_cancel₀ _ hL.ne']
  by_cases hd : 100 * log (log n) ≤ D (log t / log n) * log n
  · obtain ⟨r,x,hr,he,hx,hxt,hb⟩ := pool_arity hL hθ hT hJ₁ rfl hd
    exact pool_from_arity (by omega) ht' rfl hJ₁ hJ₂ hJ₃ hd hr he hx hxt hb
  exact (sub_nonpos.mpr (le_of_not_ge hd)).trans
    (log_nonneg (Nat.one_le_cast.mpr (f_pos (by omega) hk)))

/-- The uniform lower bound throughout the range where the pool exponent
equals the optimal exponent. -/
theorem uniform_pool_lower :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → π n + t < n → 7/15 ≤ log t / log n →
      D (log t / log n) - 100 * (log (log n) / log n) ≤ log (f (π n+t) n) / log n := by
  filter_upwards [uniform_pool_lower_of_third] with n hn
  exact fun t ht hk hθ => hn t ht hk (le_trans (by norm_num) hθ)

end KiwiLean.P16a
