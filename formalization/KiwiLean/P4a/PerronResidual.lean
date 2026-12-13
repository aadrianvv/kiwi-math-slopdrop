import KiwiLean.P4a.PerronOrder

/-! Compactness turns approximate positive eigenvectors with an
inverse eigenvalue in a bounded interval into a genuine eigenvector. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S} {T : Op μ} {b : ℝ}

def Eig (T : Op μ) : Prop :=
  ∃ (q : ℝ) (x : V μ), 0 < q ∧ 0 ≤ x ∧ x ≠ 0 ∧ T x = q • x

private theorem defect_positive (he : ¬ Eig T) {t : ℝ} (ht : 0 ≤ t)
    {y : V μ} (hy : 0 ≤ y) :
    0 < |‖t • y‖ - 1| + ‖y - T (t • y)‖ := by
  by_contra! h
  have hn : ‖t • y‖ = 1 :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (y - T (t • y))])
      (abs_nonneg _)))
  have ht' : 0 < t := ht.lt_of_ne (by intro h'; rw [← h',zero_smul,norm_zero] at hn; norm_num at hn)
  have heq : y = T (t • y) := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (‖t • y‖ - 1)]) (norm_nonneg _)))
  apply he
  exact ⟨t⁻¹,t • y,inv_pos.mpr ht',scale_nonneg ht hy,norm_ne_zero_iff.mp
    (hn.trans_ne one_ne_zero),heq.symm.trans (inv_smul_smul₀ ht'.ne' y).symm⟩

private theorem unit_residual (hc : IsCompactOperator T) (he : ¬ Eig T) (hp : Positive T)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 b, ∀ x : V μ, 0 ≤ x → ‖x‖ = 1 →
      ε ≤ ‖x - t • T x‖ := by
  let K := closure (T '' Metric.closedBall 0 1) ∩ Ici 0
  have hk : IsCompact K := (hc.isCompact_closure_image_closedBall 1).inter_right isClosed_Ici
  have hz : (0 : V μ) ∈ K :=
    ⟨subset_closure ⟨0,by simp,map_zero T⟩,Set.mem_Ici.mpr le_rfl⟩
  let d : ℝ × V μ → ℝ := fun z ↦ |‖z.1 • z.2‖ - 1| + ‖z.2 - T (z.1 • z.2)‖
  have hd : Continuous d := by unfold d; fun_prop
  have hne : (Icc 0 b ×ˢ K).Nonempty := ⟨(0,0),⟨le_rfl,hb⟩,hz⟩
  obtain ⟨z,hz',hmin⟩ := (isCompact_Icc.prod hk).exists_isMinOn hne hd.continuousOn
  have hpos : 0 < d z := defect_positive he hz'.1.1 hz'.2.2
  refine ⟨d z / (1 + ‖T‖),by positivity,?_⟩
  intro t ht x hx hn
  have hx' : T x ∈ K := ⟨subset_closure ⟨x,by simp [Metric.mem_closedBall,hn],rfl⟩,hp x hx⟩
  rw [div_le_iff₀ (by positivity),mul_comm]
  refine (hmin (show (t,T x) ∈ Icc 0 b ×ˢ K from ⟨ht,hx'⟩)).trans ?_
  have h₁ : |‖t • T x‖ - 1| ≤ ‖x - t • T x‖ := by
    rw [abs_sub_comm,← hn]
    exact abs_norm_sub_norm_le _ _
  dsimp only [d]
  rw [add_mul,one_mul,← map_sub]
  exact add_le_add h₁ (T.le_opNorm _)

theorem residual (hc : IsCompactOperator T) (he : ¬ Eig T) (ht : Positive T) (hb : 0 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 b, ∀ x : V μ, 0 ≤ x →
      ε * ‖x‖ ≤ ‖x - t • T x‖ := by
  obtain ⟨ε,hε,hr⟩ := unit_residual hc he ht hb
  refine ⟨ε,hε,?_⟩
  intro t ht x hx
  by_cases h : x = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have hv := hr t ht _ (scale_nonneg (by positivity) hx) hu
  rw [map_smul,smul_comm t,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul] at hv
  exact (le_div_iff₀ hp).mp hv

#print axioms residual
end
end KiwiLean.P4a.Perron
