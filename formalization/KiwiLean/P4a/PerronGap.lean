import KiwiLean.P4a.PerronGauge

/-! Compactness upgrades strict decay to a uniform contraction after
two steps on the complementary invariant hyperplane. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {A : Op μ} {d : ℝ} {x g : V μ}

private theorem gauge_ball (hd : 0 < d) (x g : V μ) (hx : gauge g d x ≤ 1) :
    x ∈ Metric.closedBall 0 d⁻¹ := by
  rw [Metric.mem_closedBall,dist_zero_right,← one_div,le_div_iff₀ hd,mul_comm]
  exact (le_max_left _ _).trans hx

theorem gauge_gap (hc : IsCompactOperator A) (hA : Improving A)
    (hg : ∀ᵐ w ∂μ, 0 < g w) (hi : ∀ x, ⟪g,A x⟫ = ⟪g,x⟫) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ r < 1 ∧ ∀ x, ⟪g,x⟫ = 0 →
      gauge g d (A (A x)) ≤ r * gauge g d x := by
  obtain ⟨d,hd,hs⟩ := gauge_strict hc hA hg hi
  let K := closure (A '' Metric.closedBall 0 d⁻¹) ∩
    ({x : V μ | ⟪g,x⟫ = 0} ∩ {x | gauge g d x ≤ 1})
  have hk : IsCompact K :=
    (hc.isCompact_closure_image_closedBall _).inter_right
      ((isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
        (isClosed_le (gauge_cont g d) continuous_const))
  have hz : (0 : V μ) ∈ K := by
    refine ⟨subset_closure ⟨0,?_,map_zero A⟩,inner_zero_right g,?_⟩
    · simp [hd.le]
    · exact (gauge_zero g d).trans_le zero_le_one
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn ⟨0,hz⟩
    ((gauge_cont g d).comp A.continuous).continuousOn
  have hr : gauge g d (A y) < 1 := by
    by_cases h : y = 0
    · rw [h,map_zero,gauge_zero]; exact zero_lt_one
    exact (hs y hy.2.1 h).trans_le hy.2.2
  let r := max (gauge g d (A y)) (1/2)
  have hp : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)
  refine ⟨d,r,hd,hp,max_lt hr (by norm_num),?_⟩
  intro x hx
  by_cases hn : x = 0
  · simp [hn,gauge_zero]
  let c := (gauge g d x)⁻¹
  have hv := gauge_pos hd hn g
  have hcp : 0 < c := inv_pos.mpr hv
  have hu : gauge g d (c • x) = 1 := (gauge_scale hcp.le g x d).trans (inv_mul_cancel₀ hv.ne')
  have hw : A (c • x) ∈ K := by
    refine ⟨subset_closure ⟨_,gauge_ball hd _ g hu.le,rfl⟩,?_,?_⟩
    · change ⟪g,A (c • x)⟫ = 0
      rw [hi,real_inner_smul_right,hx,mul_zero]
    · rw [map_smul]
      change gauge g d (c • A x) ≤ 1
      rw [gauge_scale hcp.le]
      exact (mul_le_mul_of_nonneg_left (hs x hx hn).le hcp.le).trans_eq
        (inv_mul_cancel₀ hv.ne')
  have he : gauge g d (A (A (c • x))) ≤ r := (hmax hw).trans (le_max_left _ _)
  rw [map_smul,map_smul,gauge_scale hcp.le] at he
  unfold c at he
  rwa [← div_eq_inv_mul,div_le_iff₀ hv] at he

#print axioms gauge_gap
end
end KiwiLean.P4a.Perron
