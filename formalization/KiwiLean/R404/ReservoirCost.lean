import KiwiLean.R404.ReservoirChangeOfLaw
import KiwiLean.R404.ReservoirLocalLimit

/-! The retained reservoir costs no change of law; for the remaining
coordinates a uniform unconditional mass bound follows from the tilted one. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

variable {ι : Type*} [Fintype ι]

theorem original_atom_ge_of_retained_tilt
    (P Q : ι → Measure ℕ)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (a : ι) (tail : ι → Set ℕ) {t δ : ℝ≥0∞}
    (ht : t ≤ 1) (hδ : δ ≠ 0) (hm : ∀ i, i ≠ a → δ ≤ P i (tail i))
    (hAnchor : Q a = P a)
    (hQ : ∀ i, i ≠ a → Q i = tiltedReservoir (P i) (tail i) t) (n : ℕ) :
    reservoirProductMass Q n ≤
      (1+δ⁻¹).toReal ^ (Fintype.card ι - 1) * reservoirProductMass P n := by
  classical
  let D (i : ι) : ℝ≥0∞ := if i=a then 1 else 1+δ⁻¹
  have hd : 1+δ⁻¹ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hδ⟩
  have hh (i : ι) : Q i ≤ D i • P i := by
    by_cases hi : i=a
    · subst i
      simpa only [D,ite_true,one_smul,hAnchor] using (le_rfl : P a ≤ P a)
    · rw [hQ i hi, show D i = 1+δ⁻¹ by simp [D,hi]]
      exact tiltedReservoir_le_of_tail _ _ _ _ ht (hm i hi)
  have he : (∏ i,D i) = (1+δ⁻¹) ^ (Fintype.card ι - 1) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    have H : (∏ i ∈ Finset.univ.erase a,D i) =
        ∏ _i ∈ (Finset.univ : Finset ι).erase a, (1+δ⁻¹) :=
      Finset.prod_congr rfl fun i hi => by simp [D,Finset.ne_of_mem_erase hi]
    rw [H,Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp [D]
  have H := product_shell_le_of_marginal D (fun i => by by_cases hi : i=a <;> simp [D,hi,hd]) hh n
  rwa [he,ENNReal.toReal_pow] at H

theorem eventually_positive_from_scaled_reservoir_limit
    (X S : ℕ → ℝ)
    (hS : ∀ k, 0 < S k)
    (H : Tendsto (fun k => S k * X k) atTop
      (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi)))) :
    ∀ᶠ k in atTop, Real.sqrt (2*Real.pi)/(4*Real.pi*S k) ≤ X k := by
  have hL : 0 < Real.sqrt (2*Real.pi)/(2*Real.pi) := by positivity
  filter_upwards [H.eventually (Ici_mem_nhds (half_lt_self hL))] with k hk
  apply (div_le_iff₀ (mul_pos (by positivity : 0 < 4*Real.pi) (hS k))).2
  have hm := mul_le_mul_of_nonneg_left (show
    (Real.sqrt (2*Real.pi)/(2*Real.pi))/2 ≤ S k * X k from hk)
    (show 0 ≤ 4*Real.pi by positivity)
  have he : 4*Real.pi*((Real.sqrt (2*Real.pi)/(2*Real.pi))/2) =
      Real.sqrt (2*Real.pi) := by field_simp [Real.pi_ne_zero]; norm_num
  rw [he] at hm
  exact hm.trans_eq (by ring)

#print axioms original_atom_ge_of_retained_tilt
#print axioms eventually_positive_from_scaled_reservoir_limit

end KiwiLean.R404
