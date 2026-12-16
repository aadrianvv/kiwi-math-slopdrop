import KiwiLean.R403HullSymbol
import KiwiLean.R403InvariantProbability

/-!
# R403: invariant probability action associated to a physical symbol

The hull elements are the kernels themselves. Evaluation at the origin
gives the multiplier in relative coordinates. The angular pushforward
of volume identifies the physical idempotence law with its stationary
convolution, including the normalization of Haar measure.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace Real ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403.Transfer

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma angular_haar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    ∃ (ρ : Measure E), ρ.IsAddHaarMeasure ∧ MeasurePreserving (angular E) volume ρ := by
  let L : E →+ E :=
    ⟨⟨scale, smul_zero _⟩, fun x y ↦ smul_add _ x y⟩
  let A : E ≃ₜ E := Homeomorph.smul (Units.mk0 (2 * π) (by positivity))
  refine ⟨volume.map (angular E), ?_, (angular E).measurable, rfl⟩
  exact Measure.isAddHaarMeasure_map volume L A.continuous A.surjective
    A.isClosedEmbedding.tendsto_cocompact

structure Action.Physical {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (a : Action E μ) (k : Kernel E X) (s : Set E)
    (ρ : Measure E) (γ : ℝ) : Prop where
  continuous_action : Continuous (fun z : E × X ↦ a.τ z.1 z.2)
  continuous_kernel : Continuous (Function.uncurry k.k)
  preserving : MeasurePreserving (angular E) volume ρ
  support : ∃ R : ℝ, ∀ ω y, R ≤ ‖y‖ → k.k ω y = 0
  symmetry : ∀ ω y, k.k ω y = conj (k.k (a.τ y ω) (-y))
  convolution : ∀ ω z, (∫ y, k.k ω y * k.k (a.τ y ω) (z-y) ∂ρ) = k.k ω z
  gap : ∀ ω, BandGap s (fun z ↦ k.k (a.τ (scale z.1) ω) (scale (z.2 - z.1))) γ

open Hull

variable {s : Set E} {q : C(E × E, ℂ)} {γ C R : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma unscale_neg (y : E) : unscale (-y) = -unscale y := smul_neg _ _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma unscale_sub (z y : E) :
    unscale (z-y) = unscale z - unscale y := smul_sub _ _ _

theorem Symbol.action (h : Symbol s q γ C R) (hC : 0 ≤ C) (hu : UniformContinuous q) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (ρ : Measure E) (_ : ρ.IsAddHaarMeasure) (a : Action E μ) (k : Kernel E X),
      a.Physical k s ρ γ := by
  let X := ↥(space q)
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : CompactSpace X := isCompact_iff_compactSpace.mp (Hull.compact q hu h.bound)
  have : Nonempty X := (Hull.nonempty q).to_subtype
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hμ, hτ⟩ := exists_invariant_probability (flow q) (commute q)
  let τ (y : E) : X ≃ᵐ X := {
    toFun := flow q y
    invFun := flow q (-y)
    left_inv := fun p ↦ by rw [flow_add, neg_add_cancel, flow_zero]
    right_inv := fun p ↦ by rw [flow_add, add_neg_cancel, flow_zero]
    measurable_toFun := (flow q y).continuous.measurable
    measurable_invFun := (flow q (-y)).continuous.measurable }
  let a : Action E μ := {
    τ := τ
    preserving := hτ
    measurable := (continuous_flow q).measurable
    add := fun y z p ↦ (flow_add q y z p).symm }
  let b (ω : X) (y : E) := ω.val (0,unscale y)
  have hb : Continuous (Function.uncurry b) := by
    change Continuous (fun z : X × E ↦ z.1.val (0,unscale z.2))
    exact (continuous_subtype_val.comp continuous_fst).eval
      (continuous_const.prodMk (continuous_const.smul continuous_snd))
  let k : Kernel E X := {
    k := b, measurable := hb.measurable, C := C, nonneg := hC
    bound := fun ω _ ↦ (h.hull hC ω).bound _ }
  obtain ⟨ρ, hρ, hρ'⟩ := angular_haar E
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, μ, hμ, ρ, hρ, a,
    k, continuous_flow q, hb, hρ', ⟨2 * π * R, ?_⟩, ?_, ?_, ?_⟩
  · intro ω y hy
    apply (h.hull hC ω).propagation
    rw [dist_zero_left, unscale, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact hy
  · intro ω y
    change ω.val (0,unscale y) = conj (ω.val (0 + unscale y,unscale (-y) + unscale y))
    rw [zero_add, unscale_neg, neg_add_cancel]
    exact (h.hull hC ω).symmetry _ _
  · intro ω z
    rw [← hρ'.integral_comp']
    change (∫ v, ω.val (0,unscale (scale v)) *
      ω.val (0 + unscale (scale v), unscale (z - scale v) + unscale (scale v))) =
        ω.val (0,unscale z)
    simp only [unscale_sub, sub_add_cancel, zero_add, unscale_scale]
    exact (h.hull hC ω).convolution _ _
  · intro ω
    have he : (fun z : E × E ↦ k.k (a.τ (scale z.1) ω) (scale (z.2 - z.1))) = ω.val := by
      funext z
      change ω.val (0 + unscale (scale z.1), unscale (scale (z.2 - z.1)) +
        unscale (scale z.1)) = ω.val z
      rw [zero_add, unscale_scale, unscale_scale, sub_add_cancel]
    rw [he]
    exact (h.hull hC ω).gap

#print axioms angular_haar
#print axioms Symbol.action

end KiwiLean.R403.Transfer
