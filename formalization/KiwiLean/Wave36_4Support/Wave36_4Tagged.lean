module

public import KiwiLean.Wave36_4Support.Wave36_4NoEntry
public import KiwiLean.Wave36_4Support.Wave36_4Survival
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

open scoped Topology
open Filter MeasureTheory Set Real
namespace KiwiLean.Wave36_4

/-- Mathematical data for the local finite trace used to compute the
survival of the tagged particle. The state starts at the top of the
observation interval and is evolved downwards. -/
structure TaggedWindow (Ω : Type*) where
  start : ℝ → Ω → ℝ
  before : ℝ → Ω → Finset ℝ
  after : ℝ → Ω → Finset ℝ
  marks : ℝ → Ω → List ℝ

def startSurvives {Ω : Type*} (W : TaggedWindow Ω) (y : ℝ) (ω : Ω) : Prop :=
  StationaryBarrierTrace (W.start y ω) (W.before y ω) (W.marks y ω) (W.after y ω)

def emptyStrip {Ω : Type*} (W : TaggedWindow Ω) (y : ℝ) (ω : Ω) : Prop :=
  ¬ (∃ m ∈ W.marks y ω, 0 < m ∧ m < W.start y ω)

/-- The input about the start particle and left strip is the
fixed-height conditional calculation. The conclusion concerns the
different, time-reversed final tag and does not assume its law. -/
theorem tagged_event_joint_survival
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → ℝ) (survives : ℝ → Ω → Prop) (W : TaggedWindow Ω)
    (hFirst : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ,
      FirstPositive (W.start y ω) (W.before y ω) ∧ FirstPositive (R ω) (W.after y ω))
    (hTrace : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ, survives y ω ↔
      R ω ∈ W.before y ω ∧
        StationaryBarrierTrace (R ω) (W.before y ω) (W.marks y ω) (W.after y ω))
    (hConditional : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | W.start y ω ∈ A ∧ startSurvives W y ω ∧ emptyStrip W y ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-y) * exp (-(r*y))) :
    ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | R ω ∈ A ∧ survives y ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-((1+r)*y)) := by
  intro y hy A hA
  have H : {ω | R ω ∈ A ∧ survives y ω} =ᵐ[μ]
      {ω | W.start y ω ∈ A ∧ startSurvives W y ω ∧ emptyStrip W y ω} := by
    filter_upwards [hFirst y hy,hTrace y hy] with ω hF hT
    apply propext
    rw [hT,first_tag_stays_equiv hF.1 hF.2]
    constructor
    · rintro ⟨hA,hS,hE,hEq⟩
      exact ⟨hEq ▸ hA,hS,hE⟩
    · rintro ⟨hA,hS,hE⟩
      have HW := (first_positive_under_stationary_trace hS hF.1.2.1).mpr ⟨hF.1,hE⟩
      have HE := firstPositive_unique hF.2 HW
      exact ⟨HE.symm ▸ hA,hS,hE,HE⟩
  rw [measureReal_congr H,hConditional y hy A hA]
  apply setIntegral_congr_fun (hA.inter measurableSet_Ioi)
  intro r _
  change exp (-r) * exp (-y) * exp (-(r*y)) = exp (-r) * exp (-((1+r)*y))
  rw [mul_assoc,← exp_add]
  congr 2
  ring

theorem tagged_joint_survival
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R τ : Ω → ℝ) (W : TaggedWindow Ω)
    (hFirst : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ,
      FirstPositive (W.start y ω) (W.before y ω) ∧ FirstPositive (R ω) (W.after y ω))
    (hTrace : ∀ y, 0 ≤ y → ∀ᵐ ω ∂μ, (y < τ ω) ↔
      R ω ∈ W.before y ω ∧
        StationaryBarrierTrace (R ω) (W.before y ω) (W.marks y ω) (W.after y ω))
    (hConditional : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | W.start y ω ∈ A ∧ startSurvives W y ω ∧ emptyStrip W y ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-y) * exp (-(r*y))) :
    ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | R ω ∈ A ∧ y < τ ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-((1+r)*y)) :=
  tagged_event_joint_survival μ R (fun y ω => y < τ ω) W hFirst hTrace hConditional

theorem tagged_marginal_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R τ : Ω → ℝ}
    (h : ∀ (y : ℝ), 0 ≤ y → ∀ A : Set ℝ, MeasurableSet A →
      μ.real {ω | R ω ∈ A ∧ y < τ ω} =
        ∫ r in A ∩ Ioi 0, exp (-r) * exp (-((1+r)*y)))
    (y : ℝ) (hy : 0 ≤ y) :
    μ.real {ω | y<τ ω} = exp (-y)/(1+y) := by
  rw [← marginal_survival y hy]
  simpa only [mem_univ,true_and,univ_inter] using h y hy univ MeasurableSet.univ

#print axioms tagged_joint_survival
end KiwiLean.Wave36_4
