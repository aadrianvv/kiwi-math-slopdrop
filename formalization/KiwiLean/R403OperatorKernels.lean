import KiwiLean.R403Koopman
import KiwiLean.R403OrbitKernel

/-!
# R403: multiplier-kernel identities on the invariant probability space

Lift the physical convolution and symmetry identities from the pointwise
kernel to the strong operator formula on L². The product test uses the
kernel's uniform compact support in the relative displacement variable,
not any compact support of the hull action.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Topology
open scoped ENNReal Classical Topology ComplexConjugate ComplexInnerProductSpace Real

noncomputable section
namespace KiwiLean.R403.Transfer.Action

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (k : Kernel E X)
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {B : E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem apply_multiplier
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω) (y : E) (x : Lp ℂ 2 μ) :
    ∀ᵐ ω ∂μ, B y (a.koopman y x) ω = k.k ω y * x (a.τ y ω) := by
  filter_upwards [hb y (a.koopman y x), a.coe_koopman y x] with ω h₁ h₂
  rw [h₁, h₂]

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem symmetry
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω)
    (hsym : ∀ ω y, k.k ω y = conj (k.k (a.τ y ω) (-y)))
    (y : E) (x v : Lp ℂ 2 μ) :
    ⟪x, B (-y) (a.koopman (-y) v)⟫ = ⟪B y (a.koopman y x), v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  conv_lhs => rw [← (a.preserving y).integral_comp']
  apply integral_congr_ae
  filter_upwards [(a.preserving y).quasiMeasurePreserving.ae
    (a.apply_multiplier k hb (-y) v), a.apply_multiplier k hb y x] with ω h₁ h₂
  simp only [RCLike.inner_apply', h₁, h₂, ← a.add, neg_add_cancel, a.τ_zero]
  rw [hsym ω y, map_mul, starRingEnd_self_apply]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem strong_integrable
    (hT : ∀ x, Continuous (fun y => a.koopman y x))
    (hB : Continuous B) (hbs : HasCompactSupport B) (z : E) (x : Lp ℂ 2 μ) :
    Integrable (fun y => B y (a.koopman y (B (z-y) (a.koopman (z-y) x)))) ρ := by
  have hc : Continuous (fun p : E × Lp ℂ 2 μ => a.koopman p.1 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun y => (Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ
        (a.τ y) (a.preserving y)).isometry.lipschitzWith) hT
  have hu := (hB.clm_apply (hT x)).comp ((continuous_const (y := z)).sub (continuous_id (X := E)))
  apply (hB.clm_apply (hc.comp (continuous_id.prodMk hu))).integrable_of_hasCompactSupport
  apply hbs.mono
  intro y hy h
  apply hy
  change B y _ = 0
  rw [h]
  rfl

private def test (z : E) (x v : Lp ℂ 2 μ) (y : E) (ω : X) :=
  (k.k ω y * k.k (a.τ y ω) (z-y)) * (conj (v ω) * x (a.τ z ω))

private theorem test_integrable [SFinite μ]
    (hz : ∃ R : ℝ, ∀ ω y, R ≤ ‖y‖ → k.k ω y = 0) (z : E) (x v : Lp ℂ 2 μ) :
    Integrable (Function.uncurry (a.test k z x v)) (ρ.prod μ) := by
  obtain ⟨R, hR⟩ := hz
  let s := Metric.closedBall (0 : E) R
  let f := s.indicator (fun _ => k.C * k.C)
  have hf : Integrable f ρ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hg := (Lp.memLp v).norm.integrable_mul
    ((Lp.memLp x).comp_measurePreserving (a.preserving z)).norm
  have hm : Measurable (Function.uncurry (a.test k z x v)) := by
    have hu : Measurable (fun p : E × X => k.k p.2 p.1) :=
      k.measurable.comp (measurable_snd.prodMk measurable_fst)
    have hw : Measurable (fun p : E × X => k.k (a.τ p.1 p.2) (z-p.1)) :=
      k.measurable.comp (a.measurable.prodMk (measurable_const.sub measurable_fst))
    have hv : Measurable (fun p : E × X => conj (v p.2)) := Complex.continuous_conj.measurable.comp
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
    have hx : Measurable (fun p : E × X => x (a.τ z p.2)) := (Lp.stronglyMeasurable x).measurable.comp
      ((a.τ z).measurable.comp measurable_snd)
    exact (hu.mul hw).mul (hv.mul hx)
  apply (hf.mul_prod hg).mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun ⟨y,ω⟩ => ?_
  change ‖a.test k z x v y ω‖ ≤ f y * (‖v ω‖ * ‖x (a.τ z ω)‖)
  simp only [test, norm_mul, Complex.norm_conj]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases hy : y ∈ s
  · rw [show f y = k.C * k.C from indicator_of_mem hy _]
    exact mul_le_mul (k.bound _ _) (k.bound _ _) (norm_nonneg _) k.nonneg
  · have hh : R ≤ ‖y‖ := (not_le.mp (by simpa [s] using hy : ¬ ‖y‖ ≤ R)).le
    rw [show f y = 0 from indicator_of_notMem hy _, hR ω y hh, norm_zero, zero_mul]

/-- Pointwise convolution gives the strong operator convolution on L².
Symmetry similarly transfers by the measure-preserving change of base
point ω ↦ τ y ω. -/
theorem kernelLaws [SFinite μ]
    (hb : ∀ y f, ∀ᵐ ω ∂μ, B y f ω = k.k ω y * f ω)
    (hT : ∀ f, Continuous (fun y => a.koopman y f))
    (hB : Continuous B) (hbs : HasCompactSupport B)
    (hz : ∃ R : ℝ, ∀ ω y, R ≤ ‖y‖ → k.k ω y = 0)
    (hsym : ∀ ω y, k.k ω y = conj (k.k (a.τ y ω) (-y)))
    (hconv : ∀ ω z, (∫ y, k.k ω y * k.k (a.τ y ω) (z-y) ∂ρ) = k.k ω z) :
    StationaryFormula.KernelLaws ρ B a.koopman := by
  refine ⟨a.symmetry k hb hsym, fun z x => ?_⟩
  apply ext_inner_left ℂ
  intro v
  erw [← integral_inner (𝕜 := ℂ) (a.strong_integrable (ρ := ρ) hT hB hbs z x) v]
  calc
    _ = ∫ y, ∫ ω, a.test k z x v y ω ∂μ ∂ρ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [a.apply_multiplier k hb y (B (z-y) (a.koopman (z-y) x)),
        (a.preserving y).quasiMeasurePreserving.ae (a.apply_multiplier k hb (z-y) x)]
        with ω h₁ h₂
      rw [RCLike.inner_apply', h₁, h₂, ← a.add, sub_add_cancel]
      unfold test
      ring
    _ = ∫ ω, ∫ y, a.test k z x v y ω ∂ρ ∂μ :=
      integral_integral_swap (a.test_integrable k hz z x v)
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [a.apply_multiplier k hb z x] with ω h
      unfold test
      rw [integral_mul_const, hconv, RCLike.inner_apply', h]
      ring

end KiwiLean.R403.Transfer.Action
