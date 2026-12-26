import KiwiLean.R033.SelectedLowerNormalize

/-! Retaining a test on the second sign leaves a dominated submeasure
on the first lower path. No smoothness assumption is made on the mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def orientedTests (sg : Bool) (U T : Set C(ℝ,ℝ)) : Set TwoPaths :=
  if sg then T ×ˢ U else U ×ˢ T

theorem orientedTests_meas (sg : Bool) {U T : Set C(ℝ,ℝ)}
    (mu : MeasurableSet U) (mt : MeasurableSet T) : MeasurableSet (orientedTests sg U T) := by
  cases sg
  · exact mu.prod mt
  · exact mt.prod mu

theorem pairTotal_swap (σ : Measure TwoPaths) [IsFiniteMeasure σ] (ν : Measure C(ℝ,ℝ))
    [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.swap (pairTotal σ ν) (pairTotal (σ.map Prod.swap) ν) := by
  have p : MeasurePreserving Prod.swap σ (σ.map Prod.swap) := ⟨measurable_swap,rfl⟩
  have q : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  refine ⟨measurable_swap,?_⟩
  unfold pairTotal
  rw [← (p.prod q).map_eq,Measure.map_map measurable_swap pairOutput_meas,
    Measure.map_map pairOutput_meas (p.prod q).measurable]
  rfl

theorem oriented_normalize (sg : Bool) {σ : Measure TwoPaths} [IsFiniteMeasure σ]
    {ρ ν : Measure C(ℝ,ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (dom : σ ≤ ρ.prod ρ) {T : Set C(ℝ,ℝ)} (mt : MeasurableSet T)
    {A : Set C(ℝ,ℝ)} (sub : T ⊆ A) (pos : pathSumLaw ρ ν A ≠ 0) :
    ∃ τ : Measure C(ℝ,ℝ), IsFiniteMeasure τ ∧ τ ≤ ρ ∧
      ∀ U : Set C(ℝ,ℝ), MeasurableSet U →
        (pairTotal σ ν).real (orientedTests sg U T) =
          (pathSumLaw ρ ν).real A * (pathSumLaw τ ν).real U := by
  cases sg
  · exact selectedLower_normalize dom mt sub pos
  · have le : σ.map Prod.swap ≤ ρ.prod ρ :=
      (Measure.map_mono dom measurable_swap).trans_eq Measure.measurePreserving_swap.map_eq
    obtain ⟨τ,ft,bd,p⟩ := selectedLower_normalize le mt sub pos
    refine ⟨τ,ft,bd,fun U mu => ?_⟩
    have eq : orientedTests true U T = Prod.swap ⁻¹' (U ×ˢ T) := by
      ext z
      exact and_comm
    rw [eq,measureReal_def,(pairTotal_swap σ ν).measure_preimage (mu.prod mt).nullMeasurableSet]
    exact p U mu

#print axioms oriented_normalize
end KiwiLean.R033
