import KiwiLean.P9a.TransferenceShort

/-! Projecting along any nonzero lattice vector preserves discreteness and
integrality of dual normals. No assumption of primitivity is required. -/
namespace KiwiLean.P9a.Geometry
open Module Submodule
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def projected (L : Submodule ℤ E) (U : Submodule ℝ E) : Submodule ℤ U :=
  L.map (U.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

omit [FiniteDimensional ℝ E] in
/-- Reduction by an integer multiple along the discarded direction. -/
theorem round_along (v x : E) :
    ∃ k : ℤ, ‖x - k • v‖ ≤ ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto x‖ + ‖v‖ := by
  let U := (ℝ ∙ v)ᗮ
  have hh : x - U.starProjection x ∈ ℝ ∙ v := by
    have h := sub_starProjection_mem_orthogonal (K := U) x
    rw [show Uᗮ = (ℝ ∙ v) by unfold U; rw [orthogonal_orthogonal]] at h
    exact h
  obtain ⟨t, ht⟩ := mem_span_singleton.mp hh
  refine ⟨⌊t⌋, ?_⟩
  have he : x - ⌊t⌋ • v = U.starProjection x + (t - (⌊t⌋ : ℝ)) • v := by
    rw [sub_smul, Int.cast_smul_eq_zsmul, ht]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hi : |t - (⌊t⌋ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hi)

private theorem discrete_of_finite_ball {F : Type} [NormedAddCommGroup F] (M : Submodule ℤ F)
    (h : (Metric.closedBall (0 : F) 1 ∩ (M : Set F)).Finite) :
    DiscreteTopology M := by
  let A := (Metric.closedBall (0 : F) 1 ∩ (M : Set F)) \ {0}
  have ha : IsClosed A := (h.subset Set.sdiff_subset).isClosed
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨Metric.ball (0 : F) 1 \ A, Metric.isOpen_ball.sdiff ha, ?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    exact hx.2 ⟨⟨Metric.ball_subset_closedBall hx.1, x.property⟩,
      fun he ↦ hn (Subtype.ext he)⟩
  intro hx
  have h0 : x = 0 := hx
  subst x
  exact ⟨Metric.mem_ball_self zero_lt_one, fun h ↦ h.2 rfl⟩

theorem projected_discrete (L : Submodule ℤ E) [DiscreteTopology L] {v : E} (hv : v ∈ L) :
    DiscreteTopology (projected L (ℝ ∙ v)ᗮ) := by
  let U := (ℝ ∙ v)ᗮ
  have hc : IsClosed (L : Set E) := by
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  have hfin : (Metric.closedBall (0 : E) (1 + ‖v‖) ∩ (L : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hc
  apply discrete_of_finite_ball
  apply (hfin.image U.orthogonalProjectionOnto).subset
  rintro y ⟨hy, x, hx, rfl⟩
  obtain ⟨k, hk⟩ := round_along v x
  refine ⟨x - k • v, ⟨?_, L.sub_mem hx (L.smul_mem k hv)⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    exact hk.trans (add_le_add hy le_rfl)
  have he : U.orthogonalProjectionOnto v = 0 :=
    orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
  rw [map_sub, map_zsmul, he, smul_zero, sub_zero]
  rfl

theorem projected_lattice (L : Submodule ℤ E) [DiscreteTopology L] [hl : IsZLattice ℝ L]
    (U : Submodule ℝ E) [DiscreteTopology (projected L U)] :
    IsZLattice ℝ (projected L U) := by
  constructor
  have hs : (projected L U : Set U) =
      U.orthogonalProjectionOnto.toLinearMap '' (L : Set E) := rfl
  rw [hs, ← Submodule.map_span U.orthogonalProjectionOnto.toLinearMap,
    hl.span_top, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  exact fun y ↦ ⟨y.val, by simp⟩

theorem shortDual_of_projection (L : Submodule ℤ E) (U : Submodule ℝ E) {ρ : ℝ}
    (h : ShortDual (projected L U) ρ) : ShortDual L ρ := by
  obtain ⟨y, hy, hn, hp⟩ := h
  refine ⟨y.val, fun he ↦ hy (Subtype.ext he), hn, ?_⟩
  intro x hx
  obtain ⟨k, hk⟩ := hp (U.orthogonalProjectionOnto x) ⟨x, hx, rfl⟩
  exact ⟨k, by simpa using hk⟩

#print axioms projected_discrete
#print axioms projected_lattice
#print axioms shortDual_of_projection
end
end KiwiLean.P9a.Geometry
