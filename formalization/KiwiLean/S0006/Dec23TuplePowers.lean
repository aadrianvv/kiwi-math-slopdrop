import KiwiLean.S0006.Exponential

/-! Explicit exponential detection constants in the proportional-dimensional
regime. The estimates use only Bernoulli and integer powers. -/
namespace KiwiLean.S0006.Proportional

/-- Select the concentration parameter uniformly in both dimensions.
If k≤γn then at least a 1/J fraction of the ambient directions remain
transverse. -/
theorem exists_transverse_order {γ : ℝ} (hγ : γ < 1) :
    ∃ J : ℕ, 0 < J ∧ ∀ n k : ℕ, (k:ℝ) ≤ γ*n → n ≤ J*(n-k) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge ((1-γ)⁻¹)
  have hpos : 0 < 1-γ := sub_pos.mpr hγ
  have hJp : 0 < (J:ℝ) := (inv_pos.mpr hpos).trans_le hJ
  have hJ1 : 1 ≤ (J:ℝ)*(1-γ) := by
    calc
      _ = (1-γ)⁻¹*(1-γ) := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ hpos.le
  refine ⟨J,by exact_mod_cast hJp,?_⟩
  intro n k hk
  have hnr : 0 ≤ (n:ℝ) := by positivity
  have hkn : k ≤ n := by exact_mod_cast hk.trans (mul_le_of_le_one_left hnr hγ.le)
  have hs : (1-γ)*(n:ℝ) ≤ (n:ℝ)-(k:ℝ) := by nlinarith
  have hr : (n:ℝ) ≤ (J:ℝ)*((n:ℝ)-(k:ℝ)) := by
    calc
      _ ≤ ((J:ℝ)*(1-γ))*(n:ℝ) := (by simpa using mul_le_mul_of_nonneg_right hJ1 hnr)
      _ = (J:ℝ)*((1-γ)*(n:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hJp.le
  exact_mod_cast ((show (n:ℝ) ≤ (J:ℝ)*(↑(n-k):ℝ) by simpa [Nat.cast_sub hkn] using hr))

/-- The probability prefactor is at most 2^n, uniformly in the number of
independent points. -/
theorem thin_outer_pow {α : ℝ} (_ha : 0 ≤ α) (ha' : α ≤ 1) {m k : ℕ}
    (hm : 0 < m) (hmk : 2*k ≤ m) (hε : α/(m:ℝ) < 1) :
    ((1-α/(m:ℝ))⁻¹)^k ≤ 2 := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmk' : (2:ℝ)*(k:ℝ) ≤ m := by exact_mod_cast hmk
  have hkα := mul_le_mul_of_nonneg_left ha' (show 0 ≤ (k:ℝ) by positivity)
  have hhalf : (k:ℝ)*(α/(m:ℝ)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hmr]; linarith
  have hb := one_add_mul_le_pow (a := -(α/(m:ℝ))) (by linarith : -2 ≤ -(α/(m:ℝ))) k
  have hl : (1/2:ℝ) ≤ (1-α/(m:ℝ))^k := by
    rw [sub_eq_add_neg]
    linarith
  have hp := pow_pos (sub_pos.mpr hε) k
  rw [inv_pow,inv_eq_one_div,div_le_iff₀ hp]; linarith

/-- The crude tube estimate, including the complete change-of-volume cost,
still gives an explicit exponential rate of 2⁻ⁿ. -/
theorem two_pow_tube (J k n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrk : r^k ≤ 2)
    (hJ : n ≤ J*(n-k)) :
    r^(n*k)*((2:ℝ)^n*(((1/8:ℝ)^J)^(n-k))) ≤ (1/2:ℝ)^n := by
  have h₁ : r^(n*k) ≤ (2:ℝ)^n := by
    rw [Nat.mul_comm,pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hr _) hrk n
  have h₂ : ((1/8:ℝ)^J)^(n-k) ≤ (1/8:ℝ)^n := by
    rw [←pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ
  calc
    _ ≤ (2:ℝ)^n*((2:ℝ)^n*((1/8:ℝ)^n)) := by gcongr
    _ = _ := by rw [←mul_pow,←mul_pow]; norm_num

end KiwiLean.S0006.Proportional
