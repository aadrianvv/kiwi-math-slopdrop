import KiwiLean.R403InvariantIntersection

/-! Pairing vectors invariant in the two different normal directions reduces
to a pairing on the common invariant space. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E) (s : J → E)

local notation "H" => Lp ℂ 2 μ

theorem pairing_invariants (u v : H) (hu : u ∈ normalSpace a t 0)
    (hv : v ∈ normalSpace a s 0) :
    ⟪u, v⟫ =
      ⟪(normalSpace a (Sum.elim t s) 0).starProjection u,
        (normalSpace a (Sum.elim t s) 0).starProjection v⟫ := by
  let A := (normalSpace a t 0).starProjection
  let B := (normalSpace a s 0).starProjection
  have ha : A u = u := Submodule.starProjection_eq_self_iff.mpr hu
  have hb : B v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have ha' : A.adjoint = A := (isSelfAdjoint_starProjection _).star_eq
  have hb' : B.adjoint = B := (isSelfAdjoint_starProjection _).star_eq
  have hc : A (B u) = B (A u) := congrArg (fun T : H →L[ℂ] H ↦ T u)
    (invariants_commute a t s).eq
  simp only [invariants_sum_projection, ContinuousLinearMap.comp_apply]
  change ⟪u, v⟫ = ⟪A (B u), A (B v)⟫
  rw [hc, ha, hb, ← hb', ContinuousLinearMap.adjoint_inner_left]
  have h : B (A v) = A v := by
    have e : A (B v) = B (A v) := congrArg (fun T : H →L[ℂ] H ↦ T v)
      (invariants_commute a t s).eq
    rw [hb] at e
    exact e.symm
  rw [h, ← ha', ContinuousLinearMap.adjoint_inner_right, ha]

#print axioms pairing_invariants

end KiwiLean.R403.Transfer.Action
