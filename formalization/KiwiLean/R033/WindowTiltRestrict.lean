import KiwiLean.R033.WindowTilt

/-! Suffix events survive a prefix update unchanged. The restriction
of a stationary law to such an event is therefore stationary too. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

theorem prefix_invariant_restrict {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : Measure X} [IsProbabilityMeasure γ] {μ : Measure (X × Y)} [IsFiniteMeasure μ]
    {A : Set (X × Y)} (ma : MeasurableSet A)
    (inv : prefixUpdateKernel γ A ∘ₘ μ = μ) {B : Set Y} (mb : MeasurableSet B) :
    prefixUpdateKernel γ A ∘ₘ μ.restrict (Prod.snd ⁻¹' B) =
      μ.restrict (Prod.snd ⁻¹' B) := by
  classical
  let S : Set (X × Y) := Prod.snd ⁻¹' B
  have ms : MeasurableSet S := measurable_snd mb
  have eq : prefixUpdate A ⁻¹' S = S ×ˢ (univ : Set X) := by
    ext z
    by_cases h : prefixCandidate z ∈ A <;>
      simp [S,prefixUpdate,h]
    rfl
  rw [prefixKernel_realization _ _ ma] at inv ⊢
  change ((μ.restrict S).prod γ).map (prefixUpdate A) = μ.restrict S
  rw [Measure.restrict_prod_eq_prod_univ,← eq,← Measure.restrict_map (prefixUpdate_meas ma) ms,inv]

theorem WindowHistories.restrict_stationary {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {s : ℝ} {l : ℕ → ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowHistories F P s l K g)
    (n : ℕ) {m : ℕ} (cut : l n ≤ reverseClock s m)
    {B : Set ReverseHistory} (mb : MeasurableSet B) :
    let Q := (P n : Measure ReverseHistory).restrict (suffixAt m ⁻¹' B)
    prefixUpdateKernel (reverseProposals F s m) (reverseAccept m (Icc (l n) s) (g n)) ∘ₘ
      Q.map (reverseSplit m) = Q.map (reverseSplit m) := by
  intro Q
  have inv := prefix_invariant_restrict (reverseAccept_closed ..).measurableSet
    (p.stationary n cut) mb
  rw [Measure.restrict_map (reverseSplit_continuous m).measurable (measurable_snd mb)] at inv
  exact inv

#print axioms WindowHistories.restrict_stationary
end KiwiLean.R033
