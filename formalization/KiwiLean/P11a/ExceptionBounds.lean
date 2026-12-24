import KiwiLean.P11a.ExceptionalCover
import KiwiLean.P11a.UpperMasses

/-! The two remaining exceptional profiles cost O(x/log z), without
needing bounds on how many small primes their factorizations contain. -/

namespace KiwiLean.P11a
open Finset Filter
open scoped BigOperators

private theorem slot_nonneg (s : FactorSlot) : 0 ≤ slotMass s := by
  exact sum_nonneg fun _ _ => by positivity

private theorem slot_interval (a b : ℝ) :
    slotMass (intervalPrimes a b,1) = primeMass a b := by
  simp [slotMass, primeMass, one_div]

theorem exceptionalCover_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, ∀ (x : ℕ) (E : FactorSlot) (K : ℝ),
      (∀ a ∈ E.1, 0 < a) → 0 ≤ K → slotMass E ≤ K / J z ^ 12 →
      ((exceptionalCover x z E).card : ℝ) ≤ C * K * x / L z := by
  let B : ℝ := 2 + |Real.log (Real.log 2)| + upperMassError / Real.log 2
  let D : ℝ := 1 + Real.log 4 + upperMassError
  let F : ℝ := 20 * (Real.log 4 + 1)
  have he := upperMassError_nonneg
  have hB : 0 < B := by
    dsimp [B]
    have h := div_nonneg he (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    linarith [abs_nonneg (Real.log (Real.log 2))]
  have hD : 0 < D := by
    dsimp [D]
    have h : 0 ≤ Real.log 4 := by positivity
    linarith
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨F * (1201 * B^11 * D^3), by positivity, ?_⟩
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  have hcov := tendsto_natCast_atTop_atTop.eventually finalPrimeCover_card_le
  filter_upwards [hcov, upper_low_mass, upper_middle_mass, upper_high_mass,
    hL.eventually (eventually_gt_atTop 0),
    hJ.eventually (eventually_ge_atTop 2)] with z hz hlow hmid hhigh hLz hJz
  intro x E K hE _ hEk
  have hj : 0 < J z := by linarith
  have hla : slotMass (lowChoices z,1) ≤ 1201 * J z := by
    exact hlow.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hj.le) (by norm_num))
  have hma : slotMass (middleChoices z,1) ≤ B * J z := by
    have H := slotMass_insert_one_le (intervalPrimes (cutoff z) z)
    rw [slot_interval] at H
    exact H.trans (by dsimp [B]; linarith)
  have hha : slotMass (highChoices z,1) ≤ D := by
    have H := slotMass_insert_one_le (intervalPrimes z ((z : ℝ)^4))
    rw [slot_interval] at H
    exact H.trans (by dsimp [D]; linarith)
  have hpos : ∀ s ∈ exceptionalProfile z E, ∀ a ∈ s.1, 0 < a := by
    intro s hs a ha
    simp only [exceptionalProfile, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | rfl | h | h
    · have h := (mem_Icc.mp ha).1
      omega
    · exact hE a ha
    · obtain rfl := List.eq_of_mem_replicate h
      rcases mem_insert.mp ha with rfl | hp
      · decide
      · exact ((mem_intervalPrimes (by positivity)).mp hp).1.pos
    · obtain rfl := List.eq_of_mem_replicate h
      rcases mem_insert.mp ha with rfl | hp
      · decide
      · exact ((mem_intervalPrimes (by positivity)).mp hp).1.pos
  have h := hz x (exceptionalProfile z E) hpos
  have hbound :
      ((exceptionalProfile z E).map slotMass).prod ≤ 1201 * B^11 * D^3 * K := by
    simp only [exceptionalProfile, List.map_cons, List.prod_cons, List.map_append,
      List.map_replicate, List.prod_append, List.prod_replicate]
    calc
      _ ≤ (1201 * J z) * ((K / J z^12) * ((B * J z)^11 * D^3)) := by
        have h1 := slot_nonneg (lowChoices z,1)
        have h2 := slot_nonneg E
        have h3 := slot_nonneg (middleChoices z,1)
        have h4 := slot_nonneg (highChoices z,1)
        gcongr
      _ = _ := by
        rw [mul_pow]
        field_simp
  refine h.trans ?_
  have hfx : 0 ≤ F * (x : ℝ) / L z := by positivity
  calc
    _ ≤ (F * (x : ℝ) / L z) * (1201 * B^11 * D^3 * K) :=
      mul_le_mul_of_nonneg_left hbound hfx
    _ = _ := by ring

theorem topCover_card_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, ∀ x : ℕ,
      ((exceptionalCover x z (topChoices z,1)).card : ℝ) ≤ C * x / L z := by
  obtain ⟨C,hC,h⟩ := exceptionalCover_uniform
  let K := 40 + 2 * upperMassError
  have hK : 0 < K := by dsimp [K]; linarith [upperMassError_nonneg]
  refine ⟨C*K, mul_pos hC hK, ?_⟩
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [h, upper_top_mass, hJ.eventually (eventually_ge_atTop 1)] with z hz ht hj x
  have ht' : slotMass (topChoices z,1) ≤ K * eta z := by
    exact (slot_interval _ _).le.trans ht
  have he : eta z ≤ (J z ^ 12)⁻¹ := by
    unfold eta
    exact inv_anti₀ (pow_pos (by linarith : 0 < J z) _)
      (pow_le_pow_right₀ hj (by decide : 12 ≤ (30 : ℕ)))
  exact hz x (topChoices z,1) K
    (fun p hp => ((mem_intervalPrimes (Real.rpow_nonneg (Nat.cast_nonneg z) _)).mp hp).1.pos)
    hK.le (ht'.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left he hK.le))

theorem repeatedCover_card_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, ∀ x : ℕ,
      ((exceptionalCover x z (intervalPrimes (cutoff z) z,2)).card : ℝ) ≤ C * x / L z := by
  obtain ⟨C,hC,h⟩ := exceptionalCover_uniform
  refine ⟨C*2, by positivity, ?_⟩
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [h, hJ.eventually (eventually_ge_atTop 2)] with z hz hj x
  have hj0 : 0 < J z := by linarith
  have hc : (J z)^100 < (cutoff z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : (2 : ℝ) ≤ (J z)^100 := by
    have H := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj 100
    norm_num at H ⊢
    linarith
  have hc' : (J z)^100 / 2 ≤ (cutoff z : ℝ) := by linarith
  have hc0 : (0 : ℝ) < cutoff z := by linarith
  have hcz : 0 < cutoff z := by exact_mod_cast hc0
  have hsub : intervalPrimes (cutoff z) z ⊆ Ioc (cutoff z) z := by
    intro p hp
    obtain ⟨_,hpy,hpz⟩ := (mem_intervalPrimes (by positivity)).mp hp
    exact mem_Ioc.mpr ⟨by exact_mod_cast hpy,by exact_mod_cast hpz⟩
  have hmass := repeatedSlotMass_le hcz hsub
  have hη : (cutoff z : ℝ)⁻¹ ≤ 2 / J z^12 := by
    rw [← one_div]
    apply (div_le_div_iff₀ hc0 (pow_pos hj0 12)).mpr
    simp only [one_mul]
    have H := pow_le_pow_right₀ (show 1 ≤ J z by linarith) (by decide : 12 ≤ (100 : ℕ))
    linarith
  exact hz x (intervalPrimes (cutoff z) z,2) 2
    (fun p hp => ((mem_intervalPrimes (by positivity)).mp hp).1.pos) (by norm_num) (hmass.trans hη)

#print axioms topCover_card_eventually
#print axioms repeatedCover_card_eventually

end KiwiLean.P11a
