import KiwiLean.R403PhysicalComparison

/-!
# R403: normalized restriction of stationary vectors

Physical coordinates use the Plancherel convention exp(−2πi⟪v,ξ⟫).
The stationary translations are in angular coordinates, so the change
of variables y = 2πv appears explicitly. The sign of the modulation
corresponds to taking the band embedding by *inverse* Plancherel.

The action is jointly measurable and preserves the measure. No
pointwise choice of a simultaneously equivariant L² representative
is assumed. The restrictions lie in L¹ and L² for almost every orbit,
and normalization (5.9) follows by Fubini.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace Classical Real
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X} [MeasurableSpace Y] {ν : Measure Y}

def scale (v : E) := (2 * π) • v

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma scale_sub (v w : E) : scale (w - v) = scale w - scale v := smul_sub _ _ _

structure Action (E : Type*) [AddCommGroup E] [MeasurableSpace E] (μ : Measure X) where
  τ : E → X ≃ᵐ X
  preserving : ∀ y, MeasurePreserving (τ y) μ μ
  measurable : Measurable (fun z : E × X ↦ τ z.1 z.2)
  add : ∀ y z ω, τ (y + z) ω = τ y (τ z ω)

lemma vector_integral (x : Lp ℂ 2 μ) : (∫ ω, ‖x ω‖ ^ 2 ∂μ) = ‖x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re
    (L2.integrable_inner (𝕜 := ℂ) x x)]
  simp only [inner_self_eq_norm_sq]

namespace Action
variable (a : Action E μ)

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma lifted [SFinite μ] {g : Y → ℝ} (hg : Integrable g ν)
    {u : X → ℝ} (hu : Integrable u μ) (hm : Measurable u)
    {y : Y → E} (hy : Measurable y) :
    Integrable (fun z : Y × X ↦ g z.1 * u (a.τ (y z.1) z.2)) (ν.prod μ) := by
  have he : Measurable (fun z : Y × X ↦ u (a.τ (y z.1) z.2)) :=
    hm.comp (a.measurable.comp ((hy.comp measurable_fst).prodMk measurable_snd))
  apply (integrable_prod_iff (hg.aestronglyMeasurable.comp_fst.mul he.aestronglyMeasurable)).mpr
  constructor
  · exact Eventually.of_forall fun v ↦
      ((a.preserving (y v)).integrable_comp_of_integrable hu).const_mul (g v)
  · refine (hg.norm.mul_const (∫ ω, ‖u ω‖ ∂μ)).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only [Pi.mul_apply]
    simp_rw [norm_mul, integral_const_mul]
    rw [(a.preserving (y v)).integral_comp' (fun ω ↦ ‖u ω‖)]

variable [IsFiniteMeasure μ]

def signal (c : E → ℝ) (t : E) (x : Lp ℂ 2 μ) (ω : X) (v : E) : ℂ :=
  ↑(c v) * wave t (scale v) * x (a.τ (scale v) ω)

variable {c : E → ℝ} (t : E) (x : Lp ℂ 2 μ)

omit [IsFiniteMeasure μ] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma signal_norm (ω : X) (v : E) :
    ‖a.signal c t x ω v‖ = ‖c v‖ * ‖x (a.τ (scale v) ω)‖ := by
  simp [signal, StationaryFormula.norm_wave]

omit [IsFiniteMeasure μ] [FiniteDimensional ℝ E] in
lemma measurable_signal (hc : Measurable c) :
    Measurable (fun z : E × X ↦ a.signal c t x z.2 z.1) := by
  have h : Measurable (scale (E := E)) := by unfold scale; fun_prop
  have h' : Continuous (fun v ↦ wave t (scale v)) := by unfold scale wave; fun_prop
  exact (((Complex.continuous_ofReal.measurable.comp hc).mul h'.measurable).comp
    measurable_fst).mul ((Lp.stronglyMeasurable x).measurable.comp
      (a.measurable.comp ((h.comp measurable_fst).prodMk measurable_snd)))

lemma signal_integrable (hc : Measurable c) (hi : Integrable c) :
    Integrable (fun z : E × X ↦ a.signal c t x z.2 z.1) (volume.prod μ) := by
  have h := a.lifted hi.norm ((Lp.memLp x).integrable (by norm_num)).norm
    (Lp.stronglyMeasurable x).measurable.norm
    (show Measurable (scale (E := E)) by unfold scale; fun_prop)
  exact h.mono' (a.measurable_signal t x hc).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ (a.signal_norm t x _ _).le)

lemma square_integrable (hi : Integrable (fun v ↦ c v ^ 2)) :
    Integrable (fun z : E × X ↦ ‖a.signal c t x z.2 z.1‖ ^ 2) (volume.prod μ) := by
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  have h := a.lifted hi hu ((Lp.stronglyMeasurable x).measurable.norm.pow_const _)
    (show Measurable (scale (E := E)) by unfold scale; fun_prop)
  simpa only [signal_norm, mul_pow, Real.norm_eq_abs, sq_abs] using h

/-- An orbit restriction, defined to be zero on the null set of invalid fibres. -/
def vector (c : E → ℝ) (t : E) (x : Lp ℂ 2 μ) (ω : X) : Lp (α := E) ℂ 2 :=
  if h : MemLp (a.signal c t x ω) 2 volume then h.toLp _ else 0

lemma vector_ae (hc : Measurable c) (hi : Integrable c) (hs : Integrable (fun v ↦ c v ^ 2)) :
    ∀ᵐ ω ∂μ, Integrable (a.signal c t x ω) ∧
      ⇑(a.vector c t x ω) =ᵐ[volume] a.signal c t x ω := by
  filter_upwards [(a.signal_integrable t x hc hi).prod_left_ae,
    (a.square_integrable t x hs).prod_left_ae] with ω h₁ h₂
  have h : MemLp (a.signal c t x ω) 2 volume :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr h₂
  refine ⟨h₁, ?_⟩
  rw [vector, dite_eq_left h]
  exact h.coeFn_toLp

/-- Normalized restriction identity (5.9), including integrability. -/
theorem normalized (hc : Measurable c) (hi : Integrable c) (hs : Integrable (fun v ↦ c v ^ 2))
    (hu : (∫ v, c v ^ 2) = 1) :
    Integrable (fun ω ↦ ‖a.vector c t x ω‖ ^ 2) μ ∧
    (∫ ω, ‖a.vector c t x ω‖ ^ 2 ∂μ) = ‖x‖ ^ 2 := by
  have he : (fun ω ↦ ‖a.vector c t x ω‖ ^ 2) =ᵐ[μ]
      (fun ω ↦ ∫ v, ‖a.signal c t x ω v‖ ^ 2) := by
    filter_upwards [a.vector_ae t x hc hi hs] with ω hω
    rw [← vector_integral]
    exact integral_congr_ae (hω.2.mono fun v hv ↦ by simp only [hv])
  have hg := a.square_integrable t x hs
  refine ⟨hg.integral_prod_right.congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← integral_prod_symm _ hg, integral_prod _ hg]
  simp only [signal_norm, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  have h (v : E) : (∫ ω, ‖x (a.τ (scale v) ω)‖ ^ 2 ∂μ) = ‖x‖ ^ 2 :=
    ((a.preserving _).integral_comp' (fun ω ↦ ‖x ω‖ ^ 2)).trans (vector_integral x)
  simp_rw [h, integral_mul_const, hu, one_mul]

#print axioms vector_ae
#print axioms normalized

end Action
end KiwiLean.R403.Transfer
