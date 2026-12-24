import KiwiLean.R192.SphereGaugeApproximation
import KiwiLean.R192.SphericalPowerMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# R192 §5: the weighted directional measure on the actual sphere

The ambient normalization already gives a finite measure concentrated
on Euclidean unit vectors. Pull it back along the measurable embedding
of the coordinate direction sphere. The two integral gauges then agree
exactly, and a positive gauge proves spanning support.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace KiwiLean.R192.WeightedDirectionCoordinates

open GaussianLaplaceMixture StablePrimalVolume SphereGaugeApproximation
open SphericalPowerMeasure

noncomputable section

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem directionVector_embedding : MeasurableEmbedding (directionVector (n := n)) := by
  have closed : IsClosed {x : Fin n → ℝ | ∑ i, x i ^ 2 = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
      continuous_const
  exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe closed.measurableSet)

theorem range_directionVector : Set.range (directionVector (n := n)) =
    {x : Euclidean n | ‖x‖ = 1} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact norm_directionVector u
  · intro hx
    have hx' : ‖x‖ = 1 := hx
    let u : Directions n := ⟨WithLp.ofLp x, by
      rw [← EuclideanSpace.real_norm_sq_eq, hx', one_pow]⟩
    exact ⟨u, rfl⟩

/-- The weighted direction measure used by the actual stable cloud. -/
def weightedDirections (p : ℝ) (f : Ω → Euclidean n) (μ : Measure Ω) :
    Measure (Directions n) :=
  (sphericalMeasure p f μ).comap directionVector

theorem weightedDirections_map_ambient (μ : Measure Ω) {f : Ω → Euclidean n}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    (weightedDirections p f μ).map directionVector = sphericalMeasure p f μ := by
  rw [weightedDirections, directionVector_embedding.map_comap, range_directionVector]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact supported_on_unit_sphere hf μ hp

theorem weightedDirections_finite (μ : Measure Ω) {f : Ω → Euclidean n} (hf : Measurable f)
    {p : ℝ} (finite : (∫⁻ a, radialWeight p (f a) ∂μ) ≠ ∞) :
    IsFiniteMeasure (weightedDirections p f μ) := by
  have _ : IsFiniteMeasure (sphericalMeasure p f μ) := sphericalMeasure_finite hf p μ finite
  constructor
  rw [weightedDirections, directionVector_embedding.comap_apply]
  exact measure_lt_top _ _

private theorem coordinate_inner (u : Directions n) (x : Euclidean n) :
    ⟪directionVector u, x⟫_ℝ = WithLp.ofLp x ⬝ᵥ u.val := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

/-- The same degree-p integral as in the ambient vector field, now
written as the actual closed-body gauge of the canonical sphere law. -/
theorem weightedDirections_gauge (μ : Measure Ω) {f : Ω → Euclidean n} (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) (finite : (∫⁻ a, radialWeight p (f a) ∂μ) ≠ ∞)
    (x : Euclidean n) :
    ENNReal.ofReal (directionGauge (weightedDirections p f μ) p x) =
      ∫⁻ a, ENNReal.ofReal (|⟪f a, x⟫_ℝ| ^ p) ∂μ := by
  let ν := weightedDirections p f μ
  have _ : IsFiniteMeasure ν := weightedDirections_finite μ hf finite
  let _ : CompactSpace (Directions n) := compact_directions
  let k (y : Euclidean n) := |⟪y, x⟫_ℝ| ^ p
  have kc : Continuous k :=
    (continuous_id.inner continuous_const).abs.rpow_const (fun _ => Or.inr hp.le)
  have vd : Continuous (directionVector (n := n)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val
  have ki : Integrable (k ∘ directionVector) ν :=
    (kc.comp vd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ENNReal.ofReal (∫ u, (k ∘ directionVector) u ∂ν) := by
      simp only [directionGauge, k, Function.comp_apply, coordinate_inner, ν]
    _ = ∫⁻ u, ENNReal.ofReal ((k ∘ directionVector) u) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal ki (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    _ = ∫⁻ y, ENNReal.ofReal (k y) ∂ν.map directionVector :=
      (lintegral_map kc.measurable.ennreal_ofReal directionVector_embedding.measurable).symm
    _ = _ := by
      rw [weightedDirections_map_ambient μ hf hp]
      exact power_integral_eq hf μ hp x

/-- A positive gauge on all nonzero test vectors forces the actual
coordinate support of its direction measure to span. -/
theorem spans_of_directionGauge_positive (ν : Measure (Directions n))
    {p : ℝ} (hp : 0 < p) (positive : ∀ x ≠ 0, 0 < directionGauge ν p x) :
    Submodule.span ℝ (Subtype.val '' ν.support) = ⊤ := by
  let V := Submodule.span ℝ (directionVector '' ν.support)
  have top : V = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hn
    have orth (u : Directions n) (hu : u ∈ ν.support) :
        ⟪directionVector u, x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    have hz : directionGauge ν p x = 0 := by
      unfold directionGauge
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ := ν)] with u hu
      simp only [← coordinate_inner u x, orth u hu, abs_zero, Real.zero_rpow hp.ne']
    exact (positive x hn).ne' hz
  let e : (Fin n → ℝ) ≃ₗ[ℝ] Euclidean n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  apply (Submodule.map_injective_of_injective e.injective)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_span, Set.image_image]
  exact top

/-- Exact spanning condition for the weighted pushforward of a
nondegenerate vector-field power integral. -/
theorem weightedDirections_spanning (μ : Measure Ω) {f : Ω → Euclidean n} (hf : Measurable f)
    {p : ℝ} (hp : 0 < p) (finite : (∫⁻ a, radialWeight p (f a) ∂μ) ≠ ∞)
    (positive : ∀ x : Euclidean n, x ≠ 0 →
      0 < ∫⁻ a, ENNReal.ofReal (|⟪f a, x⟫_ℝ| ^ p) ∂μ) :
    Submodule.span ℝ (Subtype.val '' (weightedDirections p f μ).support) = ⊤ :=
  spans_of_directionGauge_positive (weightedDirections p f μ) hp fun x hx =>
    ENNReal.ofReal_pos.mp (weightedDirections_gauge μ hf hp finite x ▸ positive x hx)

end
end KiwiLean.R192.WeightedDirectionCoordinates
