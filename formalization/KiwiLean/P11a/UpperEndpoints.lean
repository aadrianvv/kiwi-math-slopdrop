import KiwiLean.P11a.ExceptionBounds
import KiwiLean.P11a.ResidualCover

/-! The two upper endpoint bounds. Every counted integer is covered by
one of the five exceptions or the residual profile. -/

namespace KiwiLean.P11a
open Finset Filter

noncomputable def endpointCover (x z j : ℕ) : Finset ℕ :=
  smallIntegerDiscard x z ∪ oversizePowerMultiples x z ∪
    largeSquareDiscard x (finalThreshold z) ∪
    exceptionalCover x z (topChoices z,1) ∪
    exceptionalCover x z (intervalPrimes (cutoff z) z,2) ∪ residualCover x z j

theorem counted_subset_endpointCover :
    ∀ᶠ z : ℕ in atTop, ∀ e : ℕ, e = 2 ∨ e = 4 →
      counted 11 (z ^ e) (cutoff z) z ⊆ endpointCover (z ^ e) z (if e = 2 then 1 else 2) := by
  filter_upwards [topFactor_mem_cover, repeatedFactor_mem_cover, residual_mem_cover] with z htop hrep hres
  intro e he n hn
  simp only [endpointCover, mem_union]
  by_cases h0 : n ∈ smallIntegerDiscard (z ^ e) z
  · exact .inl (.inl (.inl (.inl (.inl h0))))
  by_cases h1 : n ∈ oversizePowerMultiples (z ^ e) z
  · exact .inl (.inl (.inl (.inl (.inr h1))))
  by_cases h2 : n ∈ largeSquareDiscard (z ^ e) (finalThreshold z)
  · exact .inl (.inl (.inl (.inr h2)))
  by_cases h3 : ∃ p ∈ middleFactors n (cutoff z) z, p ∈ topChoices z
  · obtain ⟨p,hp,ht⟩ := h3
    have H := htop e he n hn h0 h1 p hp ht
    exact .inl (.inl (.inr H))
  by_cases h4 : ∃ p, 2 ≤ (middleFactors n (cutoff z) z).count p
  · obtain ⟨p,hp⟩ := h4
    have H := hrep e he n hn h0 h1 h2 p hp
    exact .inl (.inr H)
  · have hm : (middleFactors n (cutoff z) z).Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      intro p
      by_contra! h
      exact h4 ⟨p,by omega⟩
    have ht : ∀ p ∈ middleFactors n (cutoff z) z, p ∉ topChoices z :=
      fun p hp h => h3 ⟨p,hp,h⟩
    exact Or.inr (hres e he n hn h0 h1 hm ht)

private theorem cover_card_le (x z j : ℕ) :
    (endpointCover x z j).card ≤
      (smallIntegerDiscard x z).card + (oversizePowerMultiples x z).card +
      (largeSquareDiscard x (finalThreshold z)).card +
      (exceptionalCover x z (topChoices z,1)).card +
      (exceptionalCover x z (intervalPrimes (cutoff z) z,2)).card +
      (residualCover x z j).card := by
  have H (a b : Finset ℕ) := Finset.card_union_le (s := a) (t := b)
  unfold endpointCover
  exact (H _ _).trans (Nat.add_le_add_right
    ((H _ _).trans (Nat.add_le_add_right
      ((H _ _).trans (Nat.add_le_add_right
        ((H _ _).trans (Nat.add_le_add_right (H _ _) _)) _)) _)) _)

theorem normalized_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, ∀ (e : ℕ), e = 2 ∨ e = 4 →
      normalizedCount e z ≤ C * J z ^ (if e = 2 then 1 else 2 : ℕ) *
        Real.log (J z) ^ 12 / L z := by
  obtain ⟨Ctop,htop0,htop⟩ := topCover_card_eventually
  obtain ⟨Crep,hrep0,hrep⟩ := repeatedCover_card_eventually
  obtain ⟨Cres,hres0,hres⟩ := residualCover_card_eventually
  have hCpow : 0 ≤ oversizePowerConstant := by
    have H := (Nat.cast_nonneg (oversizePowerMultiples 1 1).card :
      (0 : ℝ) ≤ (oversizePowerMultiples 1 1).card).trans
      (oversizePowerMultiples_card_le 1 1 (by decide))
    simpa using H
  let C := 2 + oversizePowerConstant + Ctop + Crep + Cres
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ : Tendsto J atTop atTop := Real.tendsto_log_atTop.comp hL
  filter_upwards [counted_subset_endpointCover, oversizePowerDiscard_card_eventually,
    largeSquareDiscard_card_eventually, htop, hrep, hres, hL.eventually (eventually_ge_atTop 1),
    hJ.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hJ).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℕ)] with z hz hp hsq ht hr hg hLz hJz hlog hz₀
  intro e he
  let x := z^e
  let j : ℕ := if e = 2 then 1 else 2
  have hj : j ≤ 2 := by dsimp [j]; split <;> omega
  have hx : (0 : ℝ) < x := by exact_mod_cast (show 0 < x from Nat.pow_pos hz₀)
  have hL0 : 0 < L z := by linarith
  let w := J z ^ j * Real.log (J z)^12
  change 1 ≤ Real.log (J z) at hlog
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJz) (one_le_pow₀ hlog)
  have hc : ((counted 11 x (cutoff z) z).card : ℝ) ≤
      ((smallIntegerDiscard x z).card : ℝ) + ((oversizePowerMultiples x z).card : ℝ) +
      ((largeSquareDiscard x (finalThreshold z)).card : ℝ) +
      ((exceptionalCover x z (topChoices z,1)).card : ℝ) +
      ((exceptionalCover x z (intervalPrimes (cutoff z) z,2)).card : ℝ) +
      ((residualCover x z j).card : ℝ) := by
    exact_mod_cast (card_le_card (hz e he)).trans (cover_card_le x z j)
  have hsmall := smallIntegerDiscard_card_le (x := x) hLz
  have H : ((counted 11 x (cutoff z) z).card : ℝ) ≤ C * w * x / L z := by
    calc
      _ ≤ x / L z + x / L z * oversizePowerConstant + x / L z +
          Ctop * x / L z + Crep * x / L z +
          Cres * x * J z^j * Real.log (J z)^12 / L z := hc.trans
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hsmall (hp x))
          (hsq x)) (ht x)) (hr x)) (hg x j hj))
      _ = ((2 + oversizePowerConstant + Ctop + Crep) + Cres * w) * x / L z := by
        dsimp only [w]
        ring
      _ ≤ _ := by
        have hK : 0 ≤ 2 + oversizePowerConstant + Ctop + Crep := by linarith
        have hk := mul_le_mul_of_nonneg_left hw hK
        have hh : (2 + oversizePowerConstant + Ctop + Crep) + Cres * w ≤ C*w := by
          dsimp only [C]
          nlinarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx.le) hL0.le
  have H' : ((counted 11 x (cutoff z) z).card : ℝ) / x ≤ C * w / L z := by
    apply (div_le_iff₀ hx).mpr
    convert H using 1
    ring
  simpa only [normalizedCount, x, Nat.cast_pow, w, j, mul_assoc] using H'

theorem firstEndpoint_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop,
      normalizedCount 2 z ≤ C * J z * Real.log (J z)^12 / L z := by
  obtain ⟨C,hC,h⟩ := normalized_upper
  exact ⟨C,hC,h.mono fun z hz => by simpa using hz 2 (Or.inl rfl)⟩

theorem secondEndpoint_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop,
      normalizedCount 4 z ≤ C * J z^2 * Real.log (J z)^12 / L z := by
  obtain ⟨C,hC,h⟩ := normalized_upper
  exact ⟨C,hC,h.mono fun z hz => by simpa using hz 4 (Or.inr rfl)⟩

#print axioms firstEndpoint_upper
#print axioms secondEndpoint_upper

end KiwiLean.P11a
