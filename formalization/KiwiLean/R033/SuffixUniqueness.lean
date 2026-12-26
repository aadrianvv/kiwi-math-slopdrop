import KiwiLean.R033.GoodSuffixMinorant
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Uniqueness from ordinary prefix prices on high-probability suffix sets.
The exceptional suffix probability is tested only against the two candidate
laws. Neither an ergodicity assumption nor a comparison on all stationary
submeasures is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal MeasureTheory
variable {X : Type} [MeasurableSpace X]

def suffixAt (n : ℕ) (x : ℕ → X) : ℕ → X := fun j => x (n+j)

theorem suffix_minorant {P σ : Measure (ℕ → X)} [IsFiniteMeasure P] [IsFiniteMeasure σ]
    (dom : σ ≤ P) (n : ℕ) (γ : Measure (Fin n → X)) [IsProbabilityMeasure γ]
    {A : Set ((Fin n → X) × (ℕ → X))} (ma : MeasurableSet A)
    (inv : sequenceRefresh (initialSplit n) γ A ∘ₘ σ = σ)
    (R : Measure (Fin n → X)) {G : Set (ℕ → X)} (mg : MeasurableSet G)
    {δ a c : ℝ} (mass : 2*δ ≤ σ.real univ)
    (loss : P.real (suffixAt n ⁻¹' Gᶜ) ≤ δ) (ap : 0 < a) (cp : 0 < c)
    (lower : ∀ B : Set (Fin n → X), MeasurableSet B → ∀ y ∈ G,
      c * a * R.real B ≤ γ.real {u | (u,y) ∈ A ∧ u ∈ B})
    (upper : ∀ y ∈ G, γ.real {u | (u,y) ∈ A} ≤ a)
    (B : Set (Fin n → X)) (mb : MeasurableSet B) :
    c * δ * R.real B ≤ σ.real (prefixProj n ⁻¹' B) := by
  let e := initialSplit (X:=X) n
  have sm : 2*δ ≤ (σ.map e).real univ := by
    rw [measureReal_def,Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ]
    exact mass
  have sl : (P.map e).real (Prod.snd ⁻¹' Gᶜ) ≤ δ := by
    rw [measureReal_def,Measure.map_apply e.measurable (measurable_snd mg.compl)]
    exact loss
  have price := good_suffix_component (Measure.map_mono dom e.measurable) γ ma
    ((sequenceRefresh_invariant e γ A σ).mp inv) R mg sm sl ap cp lower upper B mb
  rw [measureReal_def (σ.map e),Measure.map_apply e.measurable (measurable_fst mb)] at price
  exact price

#print axioms suffix_minorant
end KiwiLean.R033
