import KiwiLean.P4a.LevelExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! A centered continuous Gaussian path charges the unit ball, even if its law
is degenerate.  Use separability and rotate two samples in one small ball. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b
open scoped unitInterval
noncomputable section

theorem centered_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] (hc : ∫ x, id x ∂μ = 0) :
    0 < μ.real (Metric.ball 0 1) := by
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨n,hn⟩ := pos_of_cover (μ := μ) (s := fun n ↦ Metric.ball (f n) (1/2))
    (ae_of_all _ (fun x ↦ hf.exists_dist_lt x (by norm_num)))
  let A := Metric.ball (f n) (1/2)
  let B : Set (E × E) := univ ×ˢ Metric.ball 0 1
  let R : E × E →L[ℝ] E × E := ContinuousLinearMap.rotation (π/4)
  have he : (μ.prod μ).map R = μ.prod μ := IsGaussian.map_rotation_eq_self hc (π/4)
  have hsub : A ×ˢ A ⊆ R ⁻¹' B := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨mem_univ _,?_⟩
    have hu : dist y x < 1 := by
      have := dist_triangle_right y x (f n)
      change dist x (f n) < 1/2 at hx
      change dist y (f n) < 1/2 at hy
      linarith
    change (ContinuousLinearMap.rotation (π/4) (x,y)).2 ∈ Metric.ball 0 1
    rw [Metric.mem_ball,dist_zero_right,ContinuousLinearMap.rotation_apply]
    change ‖-sin (π/4) • x + cos (π/4) • y‖ < 1
    rw [sin_pi_div_four,cos_pi_div_four,neg_smul,add_comm,← sub_eq_add_neg,
      ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ √2/2),← dist_eq_norm]
    have hb : √2/2 ≤ 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_of_le_one_left dist_nonneg hb).trans_lt hu
  have hm : (μ.prod μ) (R ⁻¹' B) = μ (Metric.ball 0 1) := by
    rw [← Measure.map_apply R.continuous.measurable
      (MeasurableSet.univ.prod measurableSet_ball),he]
    simp [Measure.prod_prod]
  have hpos : 0 < (μ.prod μ).real (A ×ˢ A) := by
    rw [measureReal_prod_prod]
    exact mul_pos hn hn
  exact hpos.trans_le ((measureReal_mono hsub).trans_eq (congrArg ENNReal.toReal hm))

theorem unit_survival_pos {h : ℝ} (F : FBM h) : 0 < survivalProb F 1 := by
  let ν := F.μ.map (F.block 1)
  have : IsGaussian ν := (F.block_law 1).isGaussian_map
  have hc : ∫ x, id x ∂ν = 0 := by
    ext z
    rw [ContinuousMap.integral_apply IsGaussian.integrable_id]
    change (∫ x, x z ∂F.μ.map (F.block 1)) = 0
    rw [integral_map (F.block_measurable 1).aemeasurable
      (show Continuous (fun x : C(I, ℝ) ↦ x z) from continuous_eval_const z).aestronglyMeasurable]
    exact F.centered _
  have hp := centered_ball hc
  change 0 < (F.μ.map (F.block 1) (Metric.ball 0 1)).toReal at hp
  rw [Measure.map_apply (F.block_measurable 1) measurableSet_ball] at hp
  refine hp.trans_le (measureReal_mono ?_)
  intro ω hω t ht
  change F.block 1 ω ∈ Metric.ball 0 1 at hω
  rw [Metric.mem_ball,dist_zero_right] at hω
  change F.B t ω ≤ 1
  rw [← F.block_rescale (by norm_num : (0:ℝ) < 1) ht.1 ht.2]
  exact (le_abs_self _).trans (((F.block 1 ω).norm_coe_le_norm _).trans hω.le)

#print axioms centered_ball
#print axioms unit_survival_pos
end
end KiwiLean.P4a
