import KiwiLean.R404.ReservoirFourthMomentLimit

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404
variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

theorem reservoirArrayScale_sq_upper
    (c : ∀ k, ι k → ℝ) (L : ℕ → ℝ) (k : ℕ) {B : ℝ}
    (h4 : ∀ i, Integrable (fun j : ℕ => normalizedDeviation (c k i) (L k) j ^ 4) (ν k i))
    (hFourth : (∑ i, ∫ j : ℕ, normalizedDeviation (c k i) (L k) j ^ 4 ∂ν k i) ≤
      B * (Fintype.card (ι k):ℝ)) :
    (reservoirArrayScale ν c L k)^2 ≤ (1+B) * (Fintype.card (ι k):ℝ) := by
  let X (i : ι k) (j : ℕ) := normalizedDeviation (c k i) (L k) j
  have hn : 0 ≤ ∑ i, ∫ j, X i j ^ 2 ∂ν k i :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rw [reservoirArrayScale,Real.sq_sqrt hn]
  have hi (i : ι k) : (∫ j, X i j ^ 2 ∂ν k i) ≤ 1 + ∫ j, X i j ^ 4 ∂ν k i := by
    have H4 : Integrable (fun j => X i j^4) (ν k i) := h4 i
    have H2 : Integrable (fun j => X i j^2) (ν k i) := by
      simpa only [sq_abs] using integrable_lowerMoment_of_fourth (measurable_of_countable _) H4
        (by decide : 2 ≤ 4)
    have H := integral_mono H2 ((integrable_const (1:ℝ)).add H4) (fun j => by
      change X i j ^ 2 ≤ 1 + X i j ^ 4
      simpa only [sq_abs] using abs_pow_le_one_add_fourth (X i j) 2 (by decide))
    change _ ≤ (∫ j, 1 + X i j^4 ∂ν k i) at H
    rwa [integral_add (integrable_const _) H4,integral_const,probReal_univ,one_smul] at H
  refine (sum_le_sum (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one]
  change (∑ i, ∫ j, X i j^4 ∂ν k i) ≤ _ at hFourth
  linarith only [hFourth]

theorem reservoirArrayScale_pos
    (c : ∀ k, ι k → ℝ) (L : ℕ → ℝ) (k : ℕ) [Nonempty (ι k)] {a : ℝ} (ha : 0 < a)
    (h4 : ∀ i, Integrable (fun j : ℕ => normalizedDeviation (c k i) (L k) j ^ 4) (ν k i))
    (hNear : ∀ i, ‖centeredPhaseMean (ν k i) (1/L k) (c k i)‖ ≤ 1-a) :
    0 < reservoirArrayScale ν c L k := by
  rw [reservoirArrayScale, Real.sqrt_pos]
  have hp (i : ι k) : 2*a ≤ ∫ j : ℕ, normalizedDeviation (c k i) (L k) j ^ 2 ∂ν k i :=
    by
      have H := integrable_lowerMoment_of_fourth (measurable_of_countable _) (h4 i) (by decide : 2 ≤ 4)
      exact variance_lower_of_phase_gap _ _ _ a (by simpa only [sq_abs] using H) (hNear i)
  have he : 0 < (Fintype.card (ι k):ℝ) := by exact_mod_cast Fintype.card_pos
  refine (mul_pos (by positivity : 0 < 2*a) he).trans_le ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card (ι k):ℝ)]
    using sum_le_sum (s := Finset.univ) (fun i _ => hp i)

#print axioms reservoirArrayScale_sq_upper
#print axioms reservoirArrayScale_pos
end KiwiLean.R404
