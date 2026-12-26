import KiwiLean.R033.IIDPrefactor

/-! Obtain the leading constant once on the canonical sequence space.
Every iid realization of the same law, in any universe, has the same
root-avoidance probabilities in all degrees. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem kac_iid_law_equivalent_of_sech (G : PathLaw stationary) (pref : SechPrefactor G (3/16))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (unit : Var[id;ν] = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν) :
    let α : ℝ := if (∫ x, x ∂ν) = 0 then 3/4 else 3/8
    ∃ b : ℝ, 0 < b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, HasLaw (X i) ν μ) → Tendsto (fun k : ℕ => ((2*k : ℕ) : ℝ)^α *
        μ.real {ω | Avoid (kac (2*k+1) (fun i => X i ω))}) atTop (𝓝 b) := by
  intro α
  let V := Measure.infinitePi (fun _ : ℕ => ν)
  let Y := fun (i : ℕ) (u : ℕ → ℝ) => u i
  have iy : iIndepFun Y V := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have ly (i) : HasLaw (Y i) ν V := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).hasLaw
  obtain ⟨b,bp,lim⟩ := kac_iid_prefactor_of_sech G pref Y iy
    (fun i => measurable_pi_apply i) ν ly unit hg mom
  refine ⟨b,bp,?_⟩
  intro Ω _ μ _ X ind mx iid
  have m : Measurable (fun ω i => X i ω) := Measurable.of_eval mx
  have p : MeasurePreserving (fun ω i => X i ω) μ V :=
    ⟨m,(ind.hasLaw_infinitePi iid m.aemeasurable).map_eq⟩
  refine lim.congr fun k => ?_
  exact congrArg (fun r : ℝ≥0∞ => ((2*k : ℕ) : ℝ)^α * r.toReal)
    (p.measure_preimage (avoid_borel (2*k+1)).nullMeasurableSet).symm

#print axioms kac_iid_law_equivalent_of_sech
end KiwiLean.R033
