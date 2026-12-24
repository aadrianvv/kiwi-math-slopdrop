import KiwiLean.R403ProjectionTransfer

/-!
# R403: finite-window transference

We start with two physical-space orthogonal projections at angle bounded
uniformly away from π/2 and **finite** normalized restriction identities
on the diagonal. We derive the a.e. stationary norm comparison. In
particular, no estimate on the norm of the stationary difference is an
input. Constructing the restrictions and computing the finite compressions
are separate steps.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E H D X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [MeasurableSpace X] {K : Set E} {A : D →L[ℂ] D} {Q : X → D →L[ℂ] D}
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {μ : Measure X}
    {P : Set E → H →L[ℂ] H} {M B T : E → H →L[ℂ] H} {γ : ℝ}

/-- The two scalar symbols resulting from a normalized restriction. -/
structure Window (K : Set E) where
  m : ℕ → E → ℝ
  w : ℕ → E → ℝ
  measurable_m : ∀ n, Measurable (m n)
  measurable_w : ∀ n, Measurable (w n)
  bound_m : ∀ n t, ‖m n t‖ ≤ 1
  bound_w : ∀ n y, ‖w n y‖ ≤ 1
  limit_m : ∀ t, t ∉ frontier (interior K) →
    Tendsto (fun n ↦ m n t) atTop (𝓝 ((interior K).indicator 1 t))
  limit_w : ∀ y, Tendsto (fun n ↦ w n y) atTop (𝓝 1)

/-- Finite compressions (5.9), (5.11), (5.12) in the stationary comparison
argument. The first projection is fixed; the second depends on the hull
point. No limiting or norm comparison assertion on operators is a field. -/
structure Compression (ρ : Measure E) (μ : Measure X) (W : Window K)
    (A : D →L[ℂ] D) (Q : X → D →L[ℂ] D) (B T : E → H →L[ℂ] H) where
  f : ℕ → E → H → X → D
  square : ∀ n t x, Integrable (fun ω ↦ ‖f n t x ω‖ ^ 2) μ
  left : ∀ n t x, Integrable (fun ω ↦ ‖A (f n t x ω)‖ ^ 2) μ
  right : ∀ n t x, Integrable (fun ω ↦ ‖Q ω (f n t x ω)‖ ^ 2) μ
  normalized : ∀ n t x, (∫ ω, ‖f n t x ω‖ ^ 2 ∂μ) = ‖x‖ ^ 2
  fourier : ∀ n t x (σ : Measure E), IsFiniteMeasure σ →
    (∀ y, charFun σ y = ⟪x, T y x⟫) →
    (∫ ω, ‖A (f n t x ω)‖ ^ 2 ∂μ) = ∫ θ, W.m n (t + θ) ∂σ
  kernel : ∀ n t x, (∫ ω, ‖Q ω (f n t x ω)‖ ^ 2 ∂μ) =
    RCLike.re ⟪x, ∫ y, W.w n y • (wave t y • B y (T y x)) ∂ρ⟫

namespace Window

variable (W : Window K)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma spectral_limit {t : E} (σ : Measure E) [IsFiniteMeasure σ]
    (h : ∀ᵐ θ ∂σ, t + θ ∉ frontier (interior K)) :
    Tendsto (fun n ↦ ∫ θ, W.m n (t + θ) ∂σ) atTop (𝓝 ((σ (cutoff K t)).toReal)) := by
  rw [← measureReal_def, ← integral_indicator_one (measurable_cutoff K t)]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
  · exact fun n ↦ ((W.measurable_m n).comp (continuous_const.add continuous_id).measurable).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n ↦ Eventually.of_forall fun θ ↦ W.bound_m n (t + θ)
  · filter_upwards [h] with θ hθ
    exact W.limit_m (t + θ) hθ

omit [FiniteDimensional ℝ E] [CompleteSpace H] in
lemma kernel_limit (h : StationaryFormula ρ M B T) (t : E) (x : H) :
    Tendsto (fun n ↦ ∫ y, W.w n y • (wave t y • B y (T y x)) ∂ρ) atTop (𝓝 (M t x)) := by
  rw [h.formula]
  have hi := h.integrable_action t x
  apply tendsto_integral_of_dominated_convergence _ _ hi.norm
  · intro n
    exact Eventually.of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (W.bound_w n y)
  · exact Eventually.of_forall fun y ↦ by
      simpa only [one_smul] using (W.limit_w y).smul
        (tendsto_const_nhds (x := wave t y • B y (T y x)))
  · exact fun n ↦ (W.measurable_w n).aestronglyMeasurable.smul hi.aestronglyMeasurable

end Window

namespace Compression

variable {W : Window K} (C : Compression ρ μ W A Q B T)

include C in
theorem diagonal_gap (ν : Measure E) [ν.IsAddHaarMeasure] (hK : Convex ℝ K)
    (ha : IsStarProjection A) (hq : ∀ᵐ ω ∂μ, IsStarProjection (Q ω))
    (hgap : ∀ᵐ ω ∂μ, ‖A - Q ω‖ ≤ γ)
    (ht : HasMoments P T) (h : StationaryFormula ρ M B T)
    (hm : ∀ t, IsStarProjection (M t)) (x : H) :
    ∀ᵐ t ∂ν, |‖P (cutoff K t) x‖ ^ 2 - ‖M t x‖ ^ 2| ≤ γ * ‖x‖ ^ 2 := by
  obtain ⟨σ, hf, he, ht'⟩ := ht x
  filter_upwards [ae_boundary hK ν σ] with t hb
  have hp := W.spectral_limit σ hb
  rw [he _ (measurable_cutoff K t)] at hp
  have hn := RCLike.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (W.kernel_limit h t x))
  rw [projection_diagonal (hm t)] at hn
  apply le_of_tendsto (hp.sub hn).abs
  refine Eventually.of_forall fun n ↦ ?_
  have hi := averaged_gap ha hq hgap (C.square n t x) (C.left n t x) (C.right n t x)
  rw [C.normalized, C.fourier _ _ _ σ hf ht', C.kernel] at hi
  exact hi

include C in
/-- The diagonal finite-window identities imply the a.e. operator-norm
estimate (2), with exactly the original physical gap constant. -/
theorem comparison [SeparableSpace H]
    (ν : Measure E) [ν.IsAddHaarMeasure] (hK : Convex ℝ K)
    (ha : IsStarProjection A) (hq : ∀ᵐ ω ∂μ, IsStarProjection (Q ω))
    (hγ : 0 ≤ γ) (hgap : ∀ᵐ ω ∂μ, ‖A - Q ω‖ ≤ γ)
    (hP : Spectral P) (hself : ∀ U, MeasurableSet U → IsSelfAdjoint (P U))
    (ht : HasMoments P T) (h : StationaryFormula ρ M B T)
    (hm : ∀ t, IsStarProjection (M t)) :
    ∀ᵐ t ∂ν, ‖P (cutoff K t) - M t‖ ≤ γ := by
  have hh : ∀ᵐ t ∂ν, ∀ i : ℕ,
      |‖P (cutoff K t) (denseSeq H i)‖ ^ 2 - ‖M t (denseSeq H i)‖ ^ 2| ≤
        γ * ‖denseSeq H i‖ ^ 2 :=
    ae_all_iff.mpr fun i ↦ C.diagonal_gap ν hK ha hq hgap ht h hm (denseSeq H i)
  filter_upwards [hh] with t he
  have hp : IsStarProjection (P (cutoff K t)) :=
    ⟨hP.idempotent (measurable_cutoff K t), hself _ (measurable_cutoff K t)⟩
  apply norm_le_of_diagonal (hp.isSelfAdjoint.sub (hm t).isSelfAdjoint) hγ
  intro x
  rw [difference_diagonal hp (hm t)]
  exact (denseRange_denseSeq H).induction_on
    (p := fun z ↦ |‖P (cutoff K t) z‖ ^ 2 - ‖M t z‖ ^ 2| ≤ γ * ‖z‖ ^ 2) x
    (isClosed_le (by fun_prop) (by fun_prop)) he

#print axioms diagonal_gap
#print axioms comparison

end Compression
end KiwiLean.R403.Transfer
