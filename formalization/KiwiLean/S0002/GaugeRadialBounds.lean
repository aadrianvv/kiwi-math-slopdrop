import KiwiLean.S0002.GaugeRadialNorm
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Metric Filter NormedSpace
open scoped NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A common Euclidean comparison constant in both directions. -/
theorem radialGauge_bounds (F:E→ℝ) (cF:Continuous F) (ε:ℝ) :
    ∃K:ℝ≥0, 0<(K:ℝ) ∧ (∀x:E,gauge F ε x≤K*‖x‖) ∧ (∀x:E,‖x‖≤K*gauge F ε x) := by
  obtain ⟨M,fb⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn cF.continuousOn
  let C := |ε| * |M|
  let K : ℝ≥0 := ⟨Real.exp C,(Real.exp_pos _).le⟩
  have kc : 0<(K:ℝ) := Real.exp_pos _
  have bound (x : E) : abs (-ε*F (NormedSpace.normalize x))≤C := by
    have B : NormedSpace.normalize x∈closedBall (0:E) 1 := by
      rw [mem_closedBall,dist_zero_right];rcases eq_or_ne x 0 with rfl|hx <;> simp [*,norm_normalize]
    rw [abs_mul,abs_neg];exact mul_le_mul_of_nonneg_left ((fb _ B).trans (le_abs_self _)) (abs_nonneg ε)
  have up (x : E) : gauge F ε x≤K*‖x‖ := by
    change ‖x‖*Real.exp _≤Real.exp C*‖x‖
    rw [mul_comm ‖x‖];exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (bound x)).2) (norm_nonneg _)
  have low (x : E) : ‖x‖≤K*gauge F ε x := by
    have h := Real.exp_le_exp.mpr (abs_le.mp (bound x)).1
    have h' := mul_le_mul_of_nonneg_left h kc.le
    change Real.exp C*Real.exp (-C)≤Real.exp C*Real.exp _ at h'
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h'
    change ‖x‖≤Real.exp C*(‖x‖*Real.exp _)
    calc _ = 1*‖x‖ := (one_mul _).symm
         _ ≤ _ := (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans_eq (by ring)
  exact ⟨K,kc,up,low⟩

#print axioms radialGauge_bounds
end
end KiwiLean.S0002.Pullback
