import KiwiLean.P11a.PrimeSupply
import KiwiLean.P11a.SmallPrimeMass
import KiwiLean.P11a.Separation

/-! Assemble the lower bound from actual prime tuples, not weighted proxies. -/

namespace KiwiLean.P11a
open Finset Filter

noncomputable def lastPrimes (x m : ℕ) : Finset ℕ :=
  intervalPrimes ((x : ℝ) / m / 2) ((x : ℝ) / m)

theorem mem_lastPrimes {x m P : ℕ} (h : P ∈ lastPrimes x m) :
    P.Prime ∧ (x : ℝ) / m / 2 < P ∧ (m * P : ℕ) ≤ x := by
  obtain ⟨hp, hl, hu⟩ := (mem_intervalPrimes (by positivity)).mp h
  refine ⟨hp, hl, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact_mod_cast (mul_comm (m : ℝ) P ▸ (le_div_iff₀ (by exact_mod_cast hm :
      (0 : ℝ) < m)).mp hu)

theorem lastPrimes_card_lower {x m : ℕ} {X₀ : ℝ}
    (hSupply : ∀ X ≥ X₀, X / (4 * Real.log X) ≤ ((intervalPrimes (X/2) X).card : ℝ))
    (hm : 0 < m) (hX : X₀ ≤ (x : ℝ) / m) (h₁ : 1 < (x : ℝ) / m) :
    (x : ℝ) / (4 * Real.log x * m) ≤ ((lastPrimes x m).card : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (x : ℝ) / m ≤ x := div_le_self (by positivity) hm₁
  have hL : 0 < Real.log ((x : ℝ) / m) := Real.log_pos h₁
  have hlog := Real.log_le_log (show (0 : ℝ) < (x : ℝ) / m by linarith) hx
  calc
    _ = ((x : ℝ) / m) / (4 * Real.log x) := by ring
    _ ≤ ((x : ℝ) / m) / (4 * Real.log ((x : ℝ) / m)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hlog (by norm_num))
    _ ≤ _ := hSupply _ hX

/-- Count the actual first-endpoint witnesses by summing their prime fibres.
The boundedness assumptions only ensure that the chosen prime ranges fit. -/
theorem firstEndpoint_weighted_lower {x y z : ℕ} {b X₀ : ℝ}
    (hSupply : ∀ X ≥ X₀, X / (4 * Real.log X) ≤ ((intervalPrimes (X/2) X).card : ℝ))
    (hy : 2^10 ≤ y)
    (hsize : ∀ p ∈ intervalPrimes y b,
      2^10 * p ≤ z ∧ (z : ℝ) < (x : ℝ) / ((2^10 * p : ℕ) : ℝ) / 2 ∧
        X₀ ≤ (x : ℝ) / ((2^10 * p : ℕ) : ℝ)) :
    (x : ℝ) / (4096 * Real.log x) * primeMass y b ≤ (counted 11 x y z).card := by
  let S := intervalPrimes y b
  let T := S.sigma (fun p => lastPrimes x (2^10 * p))
  let f : (_ : ℕ) × ℕ ↪ ℕ × ℕ :=
    ⟨fun u => (u.1,u.2), by rintro ⟨a,b⟩ ⟨c,d⟩ he; cases he; rfl⟩
  have hcard := firstEndpoint_card_le (T.map f) hy (by
    intro t ht
    obtain ⟨⟨p,P⟩, hu, rfl⟩ := mem_map.mp ht
    obtain ⟨hp, hP⟩ := mem_sigma.mp hu
    obtain ⟨hp', hyp, _⟩ := (mem_intervalPrimes (by positivity)).mp hp
    obtain ⟨hz, hPz, _⟩ := hsize p hp
    obtain ⟨hP', hlt, hmul⟩ := mem_lastPrimes hP
    exact ⟨hp', hP', by exact_mod_cast hyp, hz, by exact_mod_cast hPz.trans hlt, hmul⟩)
  have hl : (x : ℝ) / (4096 * Real.log x) * primeMass y b ≤ (T.card : ℝ) := by
    rw [primeMass, mul_sum, card_sigma, Nat.cast_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hz, hPz, hX⟩ := hsize p hp
    have hp' := ((mem_intervalPrimes (by positivity)).mp hp).1
    have hm : 0 < 2 ^ 10 * p := Nat.mul_pos (by decide) hp'.pos
    have h₁ : 1 < (x : ℝ) / ((2^10 * p : ℕ) : ℝ) := by
      have hz₁ : 1 ≤ z := (by decide : 1 ≤ 2^10).trans (le_trans (Nat.le_mul_of_pos_right _ hp'.pos) hz)
      have hz₁' : (1 : ℝ) ≤ z := by exact_mod_cast hz₁
      linarith
    have hh := lastPrimes_card_lower hSupply hm hX h₁
    push_cast at hh
    convert hh using 1
    ring_nf
  exact hl.trans (by exact_mod_cast (card_map f).symm.trans_le hcard)

/-- The asserted (J/L) lower bound at the actual endpoint (x=z^2). -/
theorem firstEndpoint_lower :
    ∀ᶠ z : ℕ in atTop, J z / (16384 * L z) ≤ normalizedCount 2 z := by
  obtain ⟨X₀,hSupply⟩ := eventually_atTop.mp dyadic_primeSupply
  have hLL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hLL
  have hp := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    primeMass_small_eventually
  have hz : ∀ᶠ z : ℕ in atTop, max X₀ (4096^2) ≤ (z : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hp, hz, hJ.eventually (eventually_ge_atTop 2)] with z hp hz hj
  have hz₀ : (1 : ℝ) < z := by linarith [le_max_right X₀ (4096^2 : ℝ)]
  have hzr : (4096^2 : ℝ) ≤ z := (le_max_right _ _).trans hz
  have hl := Real.log_pos hz₀
  let b := (z : ℝ) ^ (J z ^ 30)⁻¹
  have hc : (2^10 : ℕ) ≤ cutoff z := by
    have hh : (2 : ℝ)^100 ≤ J z ^ 100 := by gcongr
    apply (Nat.le_floor_iff (by positivity)).mpr
    norm_num at hh ⊢
    linarith
  have hscale : b ≤ (z : ℝ) / 4096 := by
    have he : (J z ^ 30)⁻¹ ≤ 1/2 := by
      have hh : (2 : ℝ)^30 ≤ J z ^ 30 := by gcongr
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      norm_num at hh
      linarith
    have h₁ := Real.rpow_le_rpow_of_exponent_le hz₀.le he
    rw [← Real.sqrt_eq_rpow] at h₁
    have hs : (4096 : ℝ) ≤ Real.sqrt z := by
      have h := Real.sqrt_le_sqrt hzr
      rwa [Real.sqrt_sq (by norm_num)] at h
    apply h₁.trans
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg z)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4096)).mpr
    nlinarith only [h, Real.sq_sqrt (show (0 : ℝ) ≤ z by positivity)]
  have hCount := firstEndpoint_weighted_lower (x := z^2) (y := cutoff z)
    (z := z) (b := b) hSupply hc (by
      intro p hp
      obtain ⟨hprime, _, hpb⟩ := (mem_intervalPrimes (by positivity)).mp hp
      have hm : ((2^10 * p : ℕ) : ℝ) ≤ (z : ℝ) / 4 := by
        push_cast
        calc
          _ ≤ 1024 * b := mul_le_mul_of_nonneg_left hpb (by positivity)
          _ ≤ _ := by linarith
      have hm₀ : (0 : ℝ) < ((2^10 * p : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by decide : 0 < 2 ^ 10) hprime.pos
      have hm₁ : 4 * (z : ℝ) ≤ ((z^2 : ℕ) : ℝ) / ((2^10 * p : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm₀, Nat.cast_pow]
        calc
          _ ≤ 4 * (z : ℝ) * ((z : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
          _ = _ := by ring
      refine ⟨?_, by linarith, ((le_max_left _ _).trans hz).trans (by linarith)⟩
      exact_mod_cast (hm.trans (show (z : ℝ) / 4 ≤ z by linarith)))
  have hmass : J z / 2 ≤ primeMass (cutoff z) b := by
    change J z / 2 ≤ primeMass (J z ^ 100) b at hp
    simpa [primeMass, intervalPrimes, cutoff] using hp
  have hprod := (mul_le_mul_of_nonneg_left hmass
    (show (0 : ℝ) ≤ ((z^2 : ℕ) : ℝ) / (4096 * Real.log (z^2 : ℕ)) by
      rw [Nat.cast_pow, Real.log_pow]; positivity)).trans hCount
  rw [Nat.cast_pow, Real.log_pow] at hprod
  unfold normalizedCount L
  apply (le_div_iff₀ (by positivity)).mpr
  convert hprod using 1
  norm_num
  ring

#print axioms firstEndpoint_lower

end KiwiLean.P11a
