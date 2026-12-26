import KiwiLean.R033.CenteredNegativeEquivalent
import KiwiLean.R033.LeadingAvoidSplit
import KiwiLean.R033.AtomPrefactor

/-! Pass the common reference equivalent to an arbitrary iid realization, and add the two disjoint signs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem iid_negative_equivalent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (F : FBM.{0} (1/2)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      μ.real ((fun ω i => X i ω) ⁻¹' negativeDegree (2*k)) / centeredBenchmark F (2*k)) atTop (𝓝 c) := by
  obtain ⟨c,cp,lim⟩ := centered_negative_equivalent F ν m0 m2 hg mom
  refine ⟨c,cp,lim.congr ?_⟩
  intro k
  let P := fun ω j => X j ω
  have law : MeasurePreserving (seqPrefix (2*k+1) ∘ P) μ (Measure.pi (fun _ : Fin (2*k+1) => ν)) := by
    refine ⟨Measurable.of_eval (fun j : Fin (2*k+1) => mx j.val),?_⟩
    exact ((ind.precomp (g:=fun j : Fin (2*k+1) => j.val) Fin.val_injective).hasLaw_pi
      (fun j : Fin (2*k+1) => iid j.val)).map_eq
  exact congrArg (· / centeredBenchmark F (2*k)) (negativeDegree_mass μ ν _ P law).symm

theorem iid_leading_equivalent {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (ind : iIndepFun X μ) (mx : ∀ i, Measurable (X i))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (iid : ∀ i, HasLaw (X i) ν μ)
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (F : FBM.{0} (1/2)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      μ.real (leadingAvoid X k) / centeredBenchmark F (2*k)) atTop (𝓝 c) := by
  let Y := fun i ω => -X i ω
  let ρ := ν.map (fun x => -x)
  have neg : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have ref : HasLaw (fun x : ℝ => -x) ρ ν := ⟨neg.aemeasurable,rfl⟩
  let : IsProbabilityMeasure ρ := ⟨by unfold ρ; rw [Measure.map_apply neg MeasurableSet.univ]; simp⟩
  have law (i) : HasLaw (Y i) ρ μ := ref.comp (iid i)
  have iy : iIndepFun Y μ := ind.comp (fun _ x => -x) (fun _ => neg)
  obtain ⟨y0,y2,ym⟩ := reflected_centered ν m0 m2 mom
  obtain ⟨a,ap,la⟩ := iid_negative_equivalent X ind mx ν iid m0 m2 hg mom F
  obtain ⟨b,bp,lb⟩ := iid_negative_equivalent Y iy (fun i => (mx i).neg) ρ law y0 y2 hg ym F
  refine ⟨a+b,add_pos ap bp,(la.add lb).congr ?_⟩
  intro k
  let A := (fun ω i => X i ω) ⁻¹' negativeDegree (2*k)
  let B := (fun ω i => Y i ω) ⁻¹' negativeDegree (2*k)
  have mb : MeasurableSet B := (Measurable.of_eval (fun i => (mx i).neg)) (negativeDegree_meas _)
  have dis : Disjoint A B := Set.disjoint_left.mpr fun ω h₁ h₂ =>
    (neg_lt_zero.mp h₂.1).not_ge h₁.1.le
  rw [leadingAvoid_split,measureReal_union dis mb,add_div]

#print axioms iid_leading_equivalent
end KiwiLean.R033
