import KiwiLean.R403OrbitKernel

/-!
# R403: overlap weight and compression of the stationary kernel

The change of variables w = v + z converts the reduced physical pairing
to the overlap of a window with its translate. The angular rescaling of
Haar measure is kept explicit.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace Classical Real ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X} {ρ : Measure E}

def overlap (c : E → ℝ) (y : E) := ∫ v, c v * c (v + (2 * π)⁻¹ • y)

def angular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] : E ≃ᵐ E where
  toFun := fun v ↦ (2 * π) • v
  invFun := fun y ↦ (2 * π)⁻¹ • y
  left_inv := fun v ↦ inv_smul_smul₀ (by positivity) v
  right_inv := fun y ↦ smul_inv_smul₀ (by positivity) y
  measurable_toFun := by change Measurable (fun v : E ↦ (2 * π) • v); fun_prop
  measurable_invFun := by change Measurable (fun v : E ↦ (2 * π)⁻¹ • v); fun_prop

lemma overlap_scale (c : E → ℝ) (v : E) :
    overlap c (scale v) = ∫ u, c u * c (u + v) := by
  simp only [overlap, scale, inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]

namespace Action

variable (a : Action E μ) (k : Kernel E X) {c : E → ℝ} (t : E) (x : Lp ℂ 2 μ)

/-- Shearing the two physical variables gives exactly the normalized
overlap at the relative translation. -/
lemma reduce_overlap (hρ : MeasurePreserving (angular E) volume ρ)
    (b : E → ℂ) (hi : Integrable (reduced c t b)) :
    (∫ z, reduced c t b z) = ∫ y, (overlap c y : ℂ) * (wave t y * b y) ∂ρ := by
  let f (z : E × E) := (z.1, z.1 + z.2)
  have hm : MeasurePreserving f volume volume := measurePreserving_prod_add _ _
  have he : MeasurableEmbedding f := (MeasurableEquiv.shearAddRight E).measurableEmbedding
  have hh := hm.integrable_comp_of_integrable hi
  rw [← hm.integral_comp he, ← hρ.integral_comp']
  change (∫ z, (reduced c t b ∘ f) z) = _
  rw [Measure.volume_eq_prod E E, integral_prod_symm _ hh]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  change (∫ u, reduced c t b (u, u + v)) = ↑(overlap c (scale v)) * _
  rw [overlap_scale, ← integral_complex_ofReal, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [reduced, add_sub_cancel_left, Complex.ofReal_mul]
  change _ = _ * (wave t (scale v) * b (scale v))
  ring

variable {B T : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma multiplier_coefficient
    (ht : ∀ y f, ∀ᵐ ω ∂μ, T y f ω = f (a.τ y ω))
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω) (y : E) :
    a.coefficient k x y = ⟪x, B y (T y x)⟫ := by
  rw [coefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht y x, hb y (T y x)] with ω h₁ h₂
  rw [RCLike.inner_apply, h₂, h₁]
  ring

variable [IsFiniteMeasure μ] [ρ.IsAddHaarMeasure]

/-- The diagonal physical bump compression (5.12) for every integrable
real L² window with contractive overlap. -/
theorem kernel_compression {Q : X → Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2}
    (hq : a.Realizes k Q) (hc : Measurable c) (hi : Integrable c)
    (hs : Integrable (fun v ↦ c v ^ 2))
    (hw : Measurable (overlap c)) (hw' : ∀ y, ‖overlap c y‖ ≤ 1)
    (hρ : MeasurePreserving (angular E) volume ρ)
    (ht : ∀ y f, ∀ᵐ ω ∂μ, T y f ω = f (a.τ y ω))
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω)
    (hu : ∀ y f, ‖T y f‖ = ‖f‖) (hT : ∀ f, Continuous (fun y ↦ T y f))
    (hB : Continuous B) (hbs : HasCompactSupport B) :
    (∫ ω, ‖Q ω (a.vector c t x ω)‖ ^ 2 ∂μ) =
      RCLike.re ⟪x, ∫ y, overlap c y • (wave t y • B y (T y x)) ∂ρ⟫ := by
  obtain ⟨_, hred, he⟩ := a.compression k t x hq hc hi hs
  obtain ⟨M, h⟩ := exists_stationary_formula ρ hu hT hB hbs
  have hz := h.integrable_action t x
  have hf : Integrable (fun y ↦ overlap c y • (wave t y • B y (T y x))) ρ := by
    refine hz.norm.mono' (hw.aestronglyMeasurable.smul hz.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw' y)
  rw [he, reduce_overlap t hρ _ hred, ← integral_inner hf]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [a.multiplier_coefficient k x ht hb, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    inner_smul_right]
  rfl

#print axioms reduce_overlap
#print axioms kernel_compression

end Action
end KiwiLean.R403.Transfer
