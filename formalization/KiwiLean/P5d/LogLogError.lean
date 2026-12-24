import KiwiLean.P5d.GapCertificate

/-! A logarithmic dyadic error in the means implies an iterated
logarithmic error at all times, also almost surely. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
noncomputable section

/-- Error in natural logarithms, on dyadic horizons. -/
def DyadicLogBound (s : ℕ → ℝ) (γ C : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop,
    |log (s (2^m)) - γ * (m * log 2)| ≤ C * log (m:ℝ)

def LogLogBound (s : ℕ → ℝ) (γ C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    |log (s n) - γ * log n| ≤ C * log (log n)

def DyadicLogError (s : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ DyadicLogBound s γ C

def LogLogError (s : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ LogLogBound s γ C

variable {s t : ℕ → ℝ} {γ C : ℝ}

theorem dyadicLogBound_of_logb
    (h : ∀ᶠ m : ℕ in atTop,
      |logb 2 (s (2^m)) / m - γ| ≤ C * logb 2 m / m) : DyadicLogBound s γ C := by
  filter_upwards [h,eventually_gt_atTop 0] with m hm hp
  have hh : 0 < (m:ℝ) * log 2 := mul_pos (Nat.cast_pos.mpr hp) (log_pos (by norm_num))
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hn : (0:ℝ) < m := Nat.cast_pos.mpr hp
  rw [show logb 2 (s (2^m)) / m - γ =
    (log (s (2^m)) - γ * (m * log 2)) / (m * log 2) by
      unfold logb
      field_simp,
    abs_div,abs_of_pos hh,show C * logb 2 m / m = C * log m / (m * log 2) by
      unfold logb
      field_simp] at hm
  exact (div_le_div_iff_of_pos_right hh).mp hm

theorem dyadicLogError_of_logb (hC : 0 ≤ C)
    (h : ∀ᶠ m : ℕ in atTop,
      |logb 2 (s (2^m)) / m - γ| ≤ C * logb 2 m / m) : DyadicLogError s γ :=
  ⟨C,hC,dyadicLogBound_of_logb h⟩

theorem DyadicLogBound.all_horizons (h : DyadicLogBound s γ C) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hp : ∀ n : ℕ, 0 < n → 1 ≤ s n) (hm : Monotone s) :
    LogLogBound s γ (2*C + γ * log 2) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2^(M+1):ℕ),
    ht.eventually (eventually_ge_atTop (2 / log 2)),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with n hn hb he
  let m := Nat.log 2 n
  have hn' := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(M+1)) hn
  have hm' : M+1 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h₀ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlo : (2:ℕ)^m ≤ n := Nat.pow_log_le_self _ hn'.ne'
  have hhi : n ≤ (2:ℕ)^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h₁ := log_le_log (by positivity : 0 < (2:ℝ)^m)
    (show (2:ℝ)^m ≤ n by exact_mod_cast hlo)
  have h₂ := log_le_log (Nat.cast_pos.mpr hn' : 0 < (n:ℝ))
    (show (n:ℝ) ≤ (2:ℝ)^(m+1) by exact_mod_cast hhi)
  rw [log_pow] at h₁ h₂
  have hnlog : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn')
  have hlog : log ((m+1:ℕ):ℝ) ≤ 2 * log (log n) := by
    have hh := (div_le_iff₀ hl).mp hb
    have ha := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have hc := mul_le_mul_of_nonneg_right h₁ hnlog
    have hr : ((m+1:ℕ):ℝ) ≤ log n ^ 2 := by
      push_cast
      linarith only [h₀,ha,hc]
    have hv := log_le_log (by positivity : 0 < ((m+1:ℕ):ℝ)) hr
    rw [log_pow] at hv
    norm_num at hv ⊢
    exact hv
  have hlog' := (log_le_log (zero_lt_one.trans_le h₀)
    (show (m:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ m)).trans hlog
  have hlow := (abs_le.mp (hM m (by omega))).1
  have hhigh := (abs_le.mp (hM (m+1) (by omega))).2
  have ha := log_le_log (zero_lt_one.trans_le (hp _ (by positivity : 0 < (2:ℕ)^m))) (hm hlo)
  have hc := log_le_log (zero_lt_one.trans_le (hp n hn')) (hm hhi)
  change 1 ≤ log (log n) at he
  have hd := mul_le_mul_of_nonneg_left he (mul_nonneg hγ hl.le)
  have hu := mul_le_mul_of_nonneg_left hlog hC
  have hu' := mul_le_mul_of_nonneg_left hlog' hC
  have hv := mul_le_mul_of_nonneg_left h₁ hγ
  have hv' := mul_le_mul_of_nonneg_left h₂ hγ
  push_cast at hhigh hu hv'
  exact abs_le.mpr ⟨by linarith only [hlow,ha,hd,hu',hv'],by
    linarith only [hhigh,hc,hd,hu,hv]⟩

theorem DyadicLogError.all_horizons (h : DyadicLogError s γ) (hγ : 0 ≤ γ)
    (hp : ∀ n : ℕ, 0 < n → 1 ≤ s n) (hm : Monotone s) : LogLogError s γ := by
  obtain ⟨A,hA,h⟩ := h
  have hl : 0 < log 2 := log_pos (by norm_num)
  exact ⟨2*A + γ * log 2,by positivity,h.all_horizons hA hγ hp hm⟩

private theorem log_charge {x y : ℝ} {m : ℕ} (hm : 56 ≤ m) (hx : 0 < x)
    (hy : 0 < y) (h : x ≤ 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * y) :
    log x ≤ 2 * log m + log y := by
  have hm' : (56:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (1:ℝ) ≤ m := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hc : (⌈6 * log (m:ℝ)⌉₊:ℝ) < 6*log (m:ℝ)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (log_nonneg h₁))
  have hq : 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) ≤ 56 * m := by
    linarith only [hc,h₁,log_le_sub_one_of_pos hp]
  have hl := log_le_log hx (h.trans (mul_le_mul_of_nonneg_right hq hy.le))
  rw [log_mul (by positivity) hy.ne',log_mul (by norm_num : (56:ℝ) ≠ 0) hp.ne'] at hl
  linarith only [hl,log_le_log (by norm_num : (0:ℝ) < 56) hm']

theorem DyadicLogBound.comparison (h : DyadicLogBound s γ C)
    (hs : ∀ n, 0 < n → 1 ≤ s n) (ht : ∀ n, 0 < n → 1 ≤ t n)
    (hc : ∀ᶠ m : ℕ in atTop,
      s (2^m) ≤ 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * t (2^m) ∧
      t (2^m) ≤ 3 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * s (2^m)) :
    DyadicLogBound t γ (C+2) := by
  filter_upwards [hc,h,eventually_ge_atTop 56] with m hm h' hm'
  have h₁ := zero_lt_one.trans_le (hs _ (by positivity : 0 < (2:ℕ)^m))
  have h₂ := zero_lt_one.trans_le (ht _ (by positivity : 0 < (2:ℕ)^m))
  have hlo := log_charge hm' h₁ h₂ hm.1
  have hhi := log_charge hm' h₂ h₁ (hm.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 8) (Nat.cast_nonneg _)) h₁.le))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h').1,hlo],
    by linarith only [(abs_le.mp h').2,hhi]⟩

theorem DyadicLogError.comparison (h : DyadicLogError s γ)
    (hs : ∀ n, 0 < n → 1 ≤ s n) (ht : ∀ n, 0 < n → 1 ≤ t n)
    (hc : ∀ᶠ m : ℕ in atTop,
      s (2^m) ≤ 8 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * t (2^m) ∧
      t (2^m) ≤ 3 * (⌈6 * log (m:ℝ)⌉₊:ℝ) * s (2^m)) :
    DyadicLogError t γ := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A+2,by positivity,h.comparison hs ht hc⟩

#print axioms dyadicLogError_of_logb
#print axioms DyadicLogError.all_horizons
#print axioms DyadicLogError.comparison
end
end KiwiLean.P5d
