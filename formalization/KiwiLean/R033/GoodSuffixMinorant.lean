import KiwiLean.R033.SequenceRefresh

/-! A common component of refreshed prefixes only needs to be present
on a good set of suffixes under the original laws. The same estimate
then holds for every nonzero stationary remainder. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem good_suffix_component
    {P σ : Measure (X × Y)} [IsFiniteMeasure P] [IsFiniteMeasure σ] (dom : σ ≤ P)
    (γ : Measure X) [IsProbabilityMeasure γ] {A : Set (X × Y)} (ma : MeasurableSet A)
    (inv : prefixUpdateKernel γ A ∘ₘ σ = σ)
    (R : Measure X) {G : Set Y} (mg : MeasurableSet G)
    {δ a c : ℝ} (mass : 2*δ ≤ σ.real univ)
    (loss : P.real (Prod.snd ⁻¹' Gᶜ) ≤ δ) (ap : 0 < a) (cp : 0 < c)
    (lower : ∀ B : Set X, MeasurableSet B → ∀ y ∈ G,
      c * a * R.real B ≤ γ.real {u | (u,y) ∈ A ∧ u ∈ B})
    (upper : ∀ y ∈ G, γ.real {u | (u,y) ∈ A} ≤ a)
    (B : Set X) (mb : MeasurableSet B) :
    c * δ * R.real B ≤ σ.real (Prod.fst ⁻¹' B) := by
  have bad : σ.real (Prod.snd ⁻¹' Gᶜ) ≤ δ :=
    (ENNReal.toReal_mono (measure_ne_top P _) (dom _)).trans loss
  rw [Set.preimage_compl, measureReal_compl (measurable_snd mg)] at bad
  have good : δ ≤ σ.real (Prod.snd ⁻¹' G) := by linarith
  have price := prefix_good_overlap σ γ ma mb mg inv ap.le (lower B mb) upper
  apply le_of_mul_le_mul_left _ ap
  calc a * (c * δ * R.real B) = c * a * R.real B * δ := by ring
       _ ≤ c * a * R.real B * σ.real (Prod.snd ⁻¹' G) :=
          mul_le_mul_of_nonneg_left good (by positivity)
       _ ≤ _ := price

#print axioms good_suffix_component
end KiwiLean.R033
