import QuotientTaylor
namespace KiwiLean.P3a
open PowerSeries Filter
open scoped BigOperators

noncomputable def radialIndicatorTerm (A : Set ℕ) (r : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then r^n else 0

noncomputable def radialIndicator (A : Set ℕ) (r : ℝ) : ℝ :=
  ∑' n, radialIndicatorTerm A r n

theorem radialIndicator_summable (A : Set ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r<1) :
    Summable (radialIndicatorTerm A r) := by
  refine (summable_geometric_of_lt_one h0 h1).of_nonneg_of_le ?_ ?_
  · intro j
    unfold radialIndicatorTerm
    split_ifs
    · positivity
    · exact le_rfl
  · intro j
    unfold radialIndicatorTerm
    split_ifs
    · exact le_rfl
    · positivity

theorem radialIndicator_mono (A : Set ℕ) {r s : ℝ} (h0 : 0 ≤ r) (hs : s<1) (hle : r≤s) :
    radialIndicator A r ≤ radialIndicator A s := by
  apply (radialIndicator_summable A h0 (hle.trans_lt hs)).tsum_le_tsum _
    (radialIndicator_summable A (h0.trans hle) hs)
  intro j
  unfold radialIndicatorTerm
  split_ifs
  · exact pow_le_pow_left₀ h0 hle _
  · exact le_rfl

theorem radialIndicator_one_le (A : Set ℕ) (hA : 0 ∈ A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r<1) :
    1 ≤ radialIndicator A r := by
  have H := (radialIndicator_summable A h0 h1).le_tsum 0 (fun j _ => by
    unfold radialIndicatorTerm
    split_ifs <;> positivity)
  simpa only [radialIndicator,radialIndicatorTerm,ite_eq_left hA,pow_zero] using H

theorem characteristic_at_real (A : Set ℕ) (r : ℝ) :
    evalAbsSeries (characteristicSeries A) (r:ℂ) = (radialIndicator A r : ℂ) := by
  classical
  rw [radialIndicator,Complex.ofReal_tsum,evalAbsSeries]
  apply tsum_congr
  intro n
  unfold evalTerm characteristicSeries radialIndicatorTerm
  rw [PowerSeries.coeff_mk]
  by_cases hn : n ∈ A <;>
    simp [hn]

theorem characteristic_norm_le_radial (A : Set ℕ) {z : ℂ} (hz : ‖z‖<1) :
    ‖evalAbsSeries (characteristicSeries A) z‖ ≤ radialIndicator A ‖z‖ := by
  classical
  have H (j : ℕ) : ‖evalTerm (characteristicSeries A) z j‖ = radialIndicatorTerm A ‖z‖ j := by
    unfold evalTerm characteristicSeries radialIndicatorTerm
    rw [PowerSeries.coeff_mk]
    by_cases hj : j ∈ A <;> simp [hj,norm_pow]
  unfold radialIndicator evalAbsSeries
  have he := radialIndicator_summable A (norm_nonneg z) hz
  have hn : Summable (fun j => ‖evalTerm (characteristicSeries A) z j‖) := by simpa only [H] using he
  simpa only [H] using norm_tsum_le_tsum_norm hn

theorem positive_radial_product {ι : Type*} [Fintype ι] (A : Set ℕ)
    (w : ι → ℕ) (Q : Polynomial ℤ)
    (h : ∀ z, ‖z‖<1 → (1-z)*∏ i,evalAbsSeries (characteristicSeries A) (z^w i) =
      Q.eval₂ (Int.castRingHom ℂ) z)
    {r : ℝ} (h0 : 0≤r) (hr : r<1) :
    (1-r)*∏ i,radialIndicator A (r^w i) = Q.eval₂ (Int.castRingHom ℝ) r := by
  have H := h (r:ℂ) (by rwa [Complex.norm_real,Real.norm_of_nonneg h0])
  simp_rw [← Complex.ofReal_pow,characteristic_at_real, ← Complex.ofReal_prod,
    ← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul] at H
  apply Complex.ofReal_injective
  rw [H]
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

#print axioms positive_radial_product
end KiwiLean.P3a
