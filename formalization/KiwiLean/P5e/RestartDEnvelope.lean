import KiwiLean.P5e.RestartDSup
import KiwiLean.P5e.RestartDCone

namespace KiwiLean.P5e.RestartD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} {p : ℝ}

/-- Normalize by 1+‖z‖, not by ‖z‖, so the origin needs no special case. -/
theorem linear_growth (hf : Continuous f) (hp : p ≤ 1)
    (hhom : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = r^p*f z) :
    ∃ A > (0:ℝ), ∀ z, ‖f z‖ ≤ A*(1+‖z‖) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun z => ?_⟩
  let a := 1 + ‖z‖
  have ha : 1 ≤ a := le_add_of_nonneg_right (norm_nonneg _)
  have hpos := zero_lt_one.trans_le ha
  have hb : a⁻¹ • z ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul,div_le_one hpos]
    exact le_add_of_nonneg_left zero_le_one
  have he := hhom a hpos (a⁻¹ • z)
  rw [smul_inv_smul₀ hpos.ne'] at he
  rw [he,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),mul_comm]
  exact mul_le_mul ((hC _ hb).trans (le_max_right _ _)) (Real.rpow_le_self_of_one_le ha hp)
    (by positivity) (le_trans zero_le_one (le_max_left _ _))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (Piece d)}

theorem path_envelope (hX : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (T : VectorD d →L[ℝ] E) (hf : Continuous f) (hp : p ≤ 1)
    (hhom : ∀ r : ℝ, 0 < r → ∀ z, f (r • z) = r^p*f z) (u : E) :
    ∃ M : Path d → ℝ, Integrable M (Law B) ∧
      ∀ x t, t ∈ Icc (0:ℝ) 1 → ‖f (project T t x - u)‖ ≤ M x := by
  obtain ⟨A,hA,hg⟩ := linear_growth hf hp hhom
  refine ⟨fun x => A*(1+(‖T‖*‖normWindow 1 x‖+‖u‖)),?_,fun x t ht => ?_⟩
  · exact ((integrable_const _).add (((window_integrable hX hB).const_mul ‖T‖).add
      (integrable_const ‖u‖))).const_mul A
  · have hs : ‖x t.toNNReal‖ ≤ ‖normWindow 1 x‖ := by
      let s : ↥unitInterval := ⟨t,ht⟩
      have he : time s = t.toNNReal := NNReal.eq (Real.coe_toNNReal t ht.1).symm
      have hh := (normWindow 1 x).norm_coe_le_norm s
      rwa [normWindow_apply,NNReal.coe_one,Real.sqrt_one,inv_one,one_smul,one_mul,he] at hh
    have hh : ‖project T t x‖ ≤ ‖T‖ * ‖normWindow 1 x‖ :=
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg T))
    exact (hg _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((norm_sub_le _ _).trans (add_le_add hh le_rfl))) hA.le)

#print axioms linear_growth
#print axioms path_envelope

end
end KiwiLean.P5e.RestartD
