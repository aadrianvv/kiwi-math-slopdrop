import KiwiLean.R403JointNormalSpectrum
import KiwiLean.R403NormalSupportSum

/-! The maximal Koopman normal phases and the actual joint spectral
projection describe the same normal subspaces of the stationary model. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E G X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] {μ : Measure X}

local notation "H" => Lp ℂ 2 μ

theorem normalSpace_eq_range (a : Action E μ) (t : G →L[ℝ] E)
    {P : Set E → H →L[ℂ] H} (spectral : Spectral P)
    (self : ∀ A, MeasurableSet A → IsSelfAdjoint (P A)) (moments : HasMoments P a.koopman)
    (iso : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (g : G) : normalSpace a (t : G → E) (t g) = (P {θ | t.adjoint θ = g}).range := by
  ext f
  have hm : MeasurableSet {θ | t.adjoint θ = g} := measurableSet_eq_fun (by fun_prop) measurable_const
  have fix : f ∈ (P {θ | t.adjoint θ = g}).range ↔ P {θ | t.adjoint θ = g} f = f := by
    constructor
    · rintro ⟨x, rfl⟩
      exact congrArg (fun A : H →L[ℂ] H => A x) (spectral.idempotent hm)
    · intro h
      exact ⟨f,h⟩
  rw [fix,NormalPhase.joint_level_iff_eigen spectral self moments a.koopman_zero_eq a.norm_koopman,
    normalSpace_iff]
  have eq (h : G) : normalWeight (t : G → E) (t g) h = NormalPhase.jointCharacter g h := by
    simp only [normalWeight,NormalPhase.jointCharacter,iso,real_inner_comm]
  constructor
  · intro he h
    apply Lp.ext
    filter_upwards [a.coe_koopman (t h) f, he h,
      Lp.coeFn_smul (NormalPhase.jointCharacter g h) f] with ω ho hf hs
    rw [ho,hf,eq]
    exact hs.symm
  · intro he h
    filter_upwards [a.coe_koopman (t h) f, Lp.coeFn_smul (NormalPhase.jointCharacter g h) f] with ω h₁ h₂
    rw [← h₁,he h,h₂,eq]
    rfl

omit [BorelSpace E] [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
/-- The probability support mass is exactly the squared L² norm of the
maximal unit phase; this is the scalar factor in the Part II trace formula. -/
theorem FullNormalPhase.energy_eq_mass {a : Action E μ} {t : G → E} {g : E}
    [IsProbabilityMeasure μ] (U : FullNormalPhase a t g) :
    (∫ ω, ‖U.phase ω‖ ^ 2 ∂μ) = U.mass.toReal := by
  let A : Set X := {ω | U.phase ω ≠ 0}
  have mA : MeasurableSet A := (U.measurable (measurableSet_singleton (0 : ℂ))).compl
  have eq : (fun ω => ‖U.phase ω‖ ^ 2) = A.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : U.phase ω = 0
    · have hA : ω ∉ A := by simpa [A] using h
      rw [h,norm_zero,zero_pow (by decide),Set.indicator_of_notMem hA]
    · have hA : ω ∈ A := h
      rw [U.unit_on_support ω h,one_pow,Set.indicator_of_mem hA]
  rw [eq,integral_indicator mA]
  simp [measureReal_def,A,FullNormalPhase.mass]

omit [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E] [BorelSpace E] in
theorem FullNormalPhase.support_invariant {a : Action E μ} {t : G → E} {g : E}
    (U : FullNormalPhase a t g) (i : G) :
    ∀ᵐ ω ∂μ, U.phase (a.τ (t i) ω) ≠ 0 ↔ U.phase ω ≠ 0 := by
  filter_upwards [U.eigen i] with ω ho
  have h : normalWeight t g i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [normalWeight_norm]; exact one_ne_zero)
  rw [ho,mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun hz => ⟨h,hz⟩⟩

#print axioms normalSpace_eq_range
#print axioms FullNormalPhase.energy_eq_mass
#print axioms FullNormalPhase.support_invariant

end KiwiLean.R403.Transfer.Action
