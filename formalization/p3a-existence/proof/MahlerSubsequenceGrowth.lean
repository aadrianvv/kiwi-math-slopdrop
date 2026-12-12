import MahlerDigitSection
import PositiveRadialAsymptotic

namespace KiwiLean.P3a
open PowerSeries Filter
open scoped BigOperators Classical

/-- A fixed arithmetic subsequence inherits the sharp radial growth exponent
of the original indicator, uniformly in the angle. -/
theorem arithmetic_subsequence_radial_bound (A : Set ℕ) (F : ℤ⟦X⟧)
    (k a d : ℕ) (hk : 0 < k)
    (hF : ∀ n, coeff n F = coeff (k*n+a) (characteristicSeries A))
    (r₀ C : ℝ) (hr₀ : 0 ≤ r₀) (hr₀' : r₀ < 1)
    (hA : ∀ r : ℝ, r₀ ≤ r → r < 1 → (1-r)*(radialIndicator A r)^d ≤ C) :
    ∃ r₁ C' : ℝ, 0 ≤ r₁ ∧ r₁ < 1 ∧ ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ < 1 →
      (1-‖z‖)*‖evalAbsSeries F z‖^d ≤ C' := by
  let r₁ := max r₀ (1/2)
  refine ⟨r₁,(k:ℝ)*(2^a)^d*C,hr₀.trans (le_max_left _ _),max_lt hr₀' (by norm_num),?_⟩
  intro z hz₁ hz
  obtain ⟨s,hs0,hs1,hs,hrs⟩ := exists_nonneg_real_nth_root (norm_nonneg z) hz hk
  let φ (n : ℕ) := k*n+a
  have hφ : Function.Injective φ := fun _ _ h => Nat.eq_of_mul_eq_mul_left hk (by simpa [φ] using h)
  have he (n : ℕ) : s^a * ‖evalTerm F z n‖ = radialIndicatorTerm A s (φ n) := by
    unfold evalTerm radialIndicatorTerm
    rw [hF]
    simp only [characteristicSeries,PowerSeries.coeff_mk,φ]
    split_ifs
    · simp [norm_pow,←hs,pow_add,pow_mul,mul_comm]
    · simp
  have hsum : Summable (fun n => ‖evalTerm F z n‖) := by
    apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    unfold evalTerm
    rw [hF]
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split_ifs <;> simp [norm_pow]
  have hcomp := tsum_comp_le_tsum_of_inj (radialIndicator_summable A hs0 hs1)
    (fun n => by unfold radialIndicatorTerm; split_ifs <;> positivity) hφ
  have hθ : s^a * ‖evalAbsSeries F z‖ ≤ radialIndicator A s := by
    apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) (pow_nonneg hs0 _)).trans
    rw [←tsum_mul_left]
    simpa only [he,Function.comp_def,radialIndicator] using hcomp
  have hsHalf : (1/2 : ℝ) ≤ s := (le_max_right r₀ _).trans (hz₁.trans hrs)
  have hbound : ‖evalAbsSeries F z‖ ≤ 2^a * radialIndicator A s := by
    have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hsHalf a)
      (norm_nonneg (evalAbsSeries F z))
    have HH := H.trans hθ
    rw [div_pow,one_pow,one_div,mul_comm,←div_eq_mul_inv] at HH
    exact (div_le_iff₀ (by positivity)).mp HH |>.trans_eq (mul_comm _ _)
  have hgap : 1-‖z‖ ≤ (k:ℝ)*(1-s) := by
    rw [←hs]
    exact one_sub_pow_le_mul_gap hs0 hs1.le k
  have hprod := mul_le_mul hgap (pow_le_pow_left₀ (norm_nonneg _) hbound d)
    (pow_nonneg (norm_nonneg _) _) (by positivity : 0 ≤ (k:ℝ)*(1-s))
  rw [mul_pow] at hprod
  refine hprod.trans ?_
  calc
    _ = (k:ℝ)*(2^a)^d*((1-s)*(radialIndicator A s)^d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA s ((le_max_left r₀ _).trans (hz₁.trans hrs)) hs1) (by positivity)

#print axioms arithmetic_subsequence_radial_bound
end KiwiLean.P3a
