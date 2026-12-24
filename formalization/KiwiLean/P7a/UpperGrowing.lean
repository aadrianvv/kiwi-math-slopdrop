import KiwiLean.P7a.Cover

/-! The square grid gives the growing-deficit upper bound of §4. -/

namespace KiwiLean.P7a
open Filter Topology

private lemma grid_budget {a b k n f : ℝ} (hk : 1 ≤ k)
    (hka : k ≤ a) (hkb : k ≤ b) (he : a + b + k * k = n)
    (hab : a ≤ b) (hba : b ≤ a + 1) (hf : k ^ 2 ≤ 2 * f) :
    n ^ 2 / 4 - f * n < a * b + k * a + k * b := by
  have hn : 0 ≤ n := by linarith [sq_nonneg k]
  have h₂ : (b - a) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (sub_nonneg.mpr hab) zero_le_one).mpr (show b - a ≤ 1 by linarith)
  have h₃ : (n - k * k) ^ 2 = 4 * (a * b) + (b - a) ^ 2 := by rw [← he]; ring
  have h₄ : 1 ≤ k * a := one_le_mul_of_one_le_of_one_le hk (hk.trans hka)
  have h₅ : 1 ≤ k * b := one_le_mul_of_one_le_of_one_le hk (hk.trans hkb)
  linarith only [mul_le_mul_of_nonneg_right hf hn, h₂, h₃, h₄, h₅, sq_nonneg (k * k)]

private lemma grid_error {n k r d ε : ℝ} (hn : 4 * r ^ 2 ≤ n) (hk : 0 < k)
    (hkr : k ≤ r) (hrk : r ≤ k + 1) (hd : k * d ≤ n / 2 + k) (hε : 2 ≤ ε * k) :
    d ≤ (1 + ε) * n / (2 * r) := by
  have hr := hk.trans_le hkr
  have hn₀ : 0 ≤ n := by linarith [sq_nonneg r]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right hd hr.le, mul_le_mul_of_nonneg_right hrk hn₀,
    mul_le_mul_of_nonneg_right hε hn₀, mul_le_mul_of_nonneg_right hkr hr.le, hn, hn₀]

/-- A finite form using a balanced bipartition and k² new vertices.
The exact grid places each original edge in a unique triangle. -/
theorem upper_grid {n k : ℕ} {f ε : ℝ} (hk : 0 < k)
    (hkn : 4 * (Real.sqrt (2 * f)) ^ 2 ≤ (n : ℝ))
    (hf : 0 ≤ f) (hkr : (k : ℝ) ≤ Real.sqrt (2 * f))
    (hrk : Real.sqrt (2 * f) ≤ (k : ℝ) + 1) (hε : 2 ≤ ε * k) :
    Attains n ((n : ℝ) ^ 2 / 4 - f * n) ((1 + ε) * n / (2 * Real.sqrt (2 * f))) := by
  let a := (n - k * k) / 2
  let b := n - k * k - a
  let d := ⌈(b : ℝ) / k⌉₊
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsq := (sq_le_sq₀ hk'.le (Real.sqrt_nonneg _)).mpr hkr
  have hn : 4 * (k * k) ≤ n := by
    have : 4 * ((k : ℝ) * k) ≤ n := by linarith
    exact_mod_cast this
  have hk₂ : k ≤ k * k := Nat.le_mul_of_pos_right _ hk
  have hka : k ≤ a := by unfold a; omega
  have hab : a ≤ b := by unfold b a; omega
  have hba : b ≤ a + 1 := by unfold b a; omega
  have he : a + b + k * k = n := by unfold b a; omega
  have hkb := hka.trans hab
  have hbd : b ≤ k * d := by
    have : (b : ℝ) ≤ (k : ℝ) * d := (div_le_iff₀' hk').mp (Nat.le_ceil _)
    exact_mod_cast this
  have hdp : 0 < d := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr (hk.trans_le hkb)) hk')
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hm := grid_budget (Nat.one_le_cast.mpr hk) (Nat.cast_le.mpr hka)
    (Nat.cast_le.mpr hkb) (n := n) (by exact_mod_cast he)
    (Nat.cast_le.mpr hab) (by exact_mod_cast hba) hsq
  have h := attains_grid_exact hk hk hka hkb (hab.trans hbd) hbd hm
  rw [he, max_eq_right (Nat.one_le_cast.mpr hdp)] at h
  have hdb : (d : ℝ) < (b : ℝ) / k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbn : 2 * (b : ℝ) ≤ n := by
    have : 2 * b ≤ n := by omega
    exact_mod_cast this
  have hkd : (k : ℝ) * d ≤ (n : ℝ) / 2 + k := by
    have hlt : (d : ℝ) - 1 < (b : ℝ) / k := by linarith
    linarith only [hbn, (lt_div_iff₀' hk').mp hlt]
  have hdu := grid_error hkn hk' hkr hrk hkd hε
  obtain ⟨W, F, D, G, E, hW, hG, hM, hB⟩ := h
  exact ⟨W, F, D, G, E, hW, hG, hM, fun x y hxy => (hB x y hxy).trans hdu⟩

/-- Growing deficits in the regime f³ / n² → 0. -/
theorem upper_growing {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto (fun n => f n ^ 3 / (n : ℝ) ^ 2) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Attains n ((n : ℝ) ^ 2 / 4 - f n * n) ((1 + ε) * n / (2 * Real.sqrt (2 * f n))) := by
  filter_upwards [hf.eventually_ge_atTop 64, hf.eventually_ge_atTop ((2 / ε + 1) ^ 2),
    hg.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n hf₀ hf₁ hg₀ hn
  have hf' : 0 ≤ f n := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hg' := (div_lt_iff₀ (pow_pos hn' 2)).mp hg₀
  have hsmall : 8 * f n ≤ (n : ℝ) := by
    apply (sq_le_sq₀ (by positivity) hn'.le).mp
    linarith only [mul_le_mul_of_nonneg_right hf₀ (sq_nonneg (f n)), hg']
  have hroot : 2 / ε + 1 ≤ Real.sqrt (2 * f n) := Real.le_sqrt_of_sq_le (by linarith)
  let k := ⌊Real.sqrt (2 * f n)⌋₊
  have hkr : (k : ℝ) ≤ Real.sqrt (2 * f n) := Nat.floor_le (Real.sqrt_nonneg _)
  have hrk : Real.sqrt (2 * f n) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 0 < k := Nat.floor_pos.mpr (by linarith [show 0 < 2 / ε by positivity])
  refine upper_grid hk ?_ hf' hkr hrk.le ?_
  · rw [Real.sq_sqrt (by positivity)]
    linarith
  · exact (div_le_iff₀' hε).mp (by linarith)

end KiwiLean.P7a
