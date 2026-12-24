import KiwiLean.P7a.Lower
import KiwiLean.P7a.Upper
import KiwiLean.P7a.Baseline

/-! The two-sided estimate for a fixed positive linear deficit. -/
namespace KiwiLean.P7a
open Filter

lemma Attains.weak {n : ℕ} {m b : ℝ} (h : Attains n m b) : WeakAttains n m b := by
  obtain ⟨V, F, D, G, E, hcard, cov, hm, book⟩ := h
  exact ⟨V, F, D, G, E, hcard, cov, hm.le, book⟩

private lemma relax {n : ℕ} {m m' b b' : ℝ}
    (h : Attains n m b) (hm : m' ≤ m) (hb : b ≤ b') : Attains n m' b' := by
  obtain ⟨V, F, D, G, E, hcard, cov, he, book⟩ := h
  exact ⟨V, F, D, G, E, hcard, cov, hm.trans_lt he, fun x y h => (book x y h).trans hb⟩

/-- Choose the array or rectangle construction in accordance with the optimizer
and the sign of the square-root correction. -/
theorem fixed_upper {c q : ℝ} {k : ℕ} (hc : 0 < c) (o : Optimal c q) (hk : 3 ≤ k) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Attains n ((n : ℝ) ^ 2 / 4 - c * n)
        (q * n / 2 - correction c q k * Real.sqrt n + C) := by
  by_cases hz : correction c q k = 0
  · simp only [hz, zero_mul, sub_zero]
    rcases o.attain with hq | ⟨r, j, hr, hj, hjq, hrq, hcost⟩
    · refine ⟨2, ?_⟩
      filter_upwards [eventually_ge_atTop 12, eventually_ge_atTop ⌈100 / c⌉₊] with n hn hn'
      have h := (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn'))
      exact relax (baseline n hn) (by linarith only [h]) (by rw [hq]; linarith)
    · exact upper_linear o.pos o.third hr hj hjq hrq hcost
  have heq : (k : ℝ) * q = 1 := by
    by_contra h
    exact hz (ite_eq_right h)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq : q = 1 / k := (eq_div_iff hkpos.ne').mpr (by rwa [mul_comm])
  rw [correction, ite_eq_left heq, hq] at hz ⊢
  have hpos : 0 < c - (k : ℝ) * (k + 1) * (1 / 2 - 1 / k) := by
    by_contra! h
    exact hz (by rw [Real.sqrt_eq_zero_of_nonpos h, zero_div])
  obtain ⟨C, hC⟩ := upper_sqrt hk hpos
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  rw [show (1 : ℝ) / k * n / 2 = n / (2 * (k : ℝ)) by ring]
  exact hn

/-- The upper bound is attained above the strict edge threshold. The lower
bound holds even when the allowed edge count includes the threshold. -/
theorem fixed_bounds {c q : ℝ} {k : ℕ} (hc : 0 < c) (o : Optimal c q) (hk : 3 ≤ k)
    (hkq : (k : ℝ) * q ≤ 1) (hnq : 1 < ((k : ℝ) + 1) * q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Attains n ((n : ℝ) ^ 2 / 4 - c * n)
        (q * n / 2 - correction c q k * Real.sqrt n + C) ∧
      ∀ b : ℝ, WeakAttains n ((n : ℝ) ^ 2 / 4 - c * n) b →
        q * n / 2 - correction c q k * Real.sqrt n - C ≤ b := by
  obtain ⟨A, hA⟩ := fixed_upper hc o hk
  obtain ⟨B, hB⟩ := fixed_lower hc o hk hkq hnq
  refine ⟨max 0 (max A B), le_max_left _ _, ?_⟩
  filter_upwards [hA, hB] with n hu hl
  have ha := (le_max_left A B).trans (le_max_right 0 _)
  have hb := (le_max_right A B).trans (le_max_right 0 _)
  exact ⟨relax hu le_rfl (add_le_add le_rfl ha),
    fun b h => (sub_le_sub le_rfl hb).trans (hl b h)⟩

end KiwiLean.P7a
