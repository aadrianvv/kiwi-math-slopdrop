import KiwiLean.P5e.ConeWindow
import Mathlib.MeasureTheory.Measure.Regular

/-! Small-ball and endpoint dispersal bounds. No quantitative
Gaussian density estimate is needed for either one. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory KiwiLean.P5d Pieces Restart Real Metric
open scoped NNReal ENNReal
noncomputable section

theorem small_ball {ε : ℝ} (he : 0 < ε) :
    ∃ ρ > 0, (planar 1).real {z | ‖z‖ ≤ ρ} ≤ ε := by
  have hn : NullSingletonClass (normal 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1:ℝ).toNNReal ≠ 0)
  have hz : (planar 1) {(0:Plane)} = 0 := by
    refine measure_mono_null (show {(0:Plane)} ⊆ {(0:ℝ)} ×ˢ (Set.univ : Set ℝ)
      from Set.singleton_subset_iff.mpr ⟨rfl,Set.mem_univ _⟩) ?_
    rw [planar,Measure.prod_prod,measure_singleton,zero_mul]
  obtain ⟨U,hu,ho,hm⟩ := Set.exists_isOpen_lt_of_lt (μ := planar 1) {(0:Plane)}
    (ENNReal.ofReal ε) (by rwa [hz,ENNReal.ofReal_pos])
  obtain ⟨ρ,hρ,hh⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (Set.singleton_subset_iff.mp hu))
  refine ⟨ρ,hρ,(measureReal_mono (show {z : Plane | ‖z‖ ≤ ρ} ⊆ U from ?_)).trans ?_⟩
  · intro z hz
    exact hh (by simpa [mem_closedBall] using (show ‖z‖ ≤ ρ from hz))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le).trans_eq (ENNReal.toReal_ofReal he.le)

theorem ae_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S U : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ S → ω ∈ U) :
    μ.real S ≤ μ.real U :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}

theorem endpoint_spread (H : BrownianMesh X μ B)
    (h : (B : Measure Piece).map (endpoint axes) = planar 1)
    {ε : ℝ} (he : 0 < ε) {M : ℝ} (hm : 0 < M) :
    ∃ T : ℝ≥0, 0 < T ∧ (Law B).real {x | ‖axes (x T)‖ ≤ M} ≤ ε := by
  obtain ⟨ρ,hρ,hsmall⟩ := small_ball he
  let T : ℝ≥0 := ⟨(M/ρ)^2,by positivity⟩
  have ht : 0 < T := by change (0:ℝ) < (M/ρ)^2; positivity
  have hs : √(T:ℝ) = M/ρ := sqrt_sq (by positivity)
  have hh : (Law B).map (endpoint axes ∘ normWindow T) = planar 1 := by
    rw [← Measure.map_map (endpoint_meas _) (normWindow_meas _),(normWindow_law H ht).map_eq,h]
  let S := {z : Plane | ‖z‖ ≤ ρ}
  have hS : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have heq : (Law B).real ((endpoint axes ∘ normWindow T) ⁻¹' S) = (planar 1).real S := by
    rw [measureReal_def,measureReal_def,← hh,Measure.map_apply
      ((endpoint_meas _).comp (normWindow_meas _)) hS]
  refine ⟨T,ht,(measureReal_mono ?_).trans (heq.trans_le hsmall)⟩
  intro x hx
  change ‖axes (normWindow T x 1)‖ ≤ ρ
  rw [normWindow_apply,time_one,mul_one,map_smul,norm_smul,hs,
    Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_le_iff₀ (by positivity),
    mul_div_cancel₀ _ hρ.ne']
  exact hx

#print axioms small_ball
#print axioms endpoint_spread
end
end KiwiLean.P5e.Wedge