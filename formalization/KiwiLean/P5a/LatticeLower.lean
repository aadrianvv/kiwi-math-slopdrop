import KiwiLean.P5a.LatticeControl
import KiwiLean.P5a.DeleteZero
import KiwiLean.P5a.LatticeTransfer

/-! A fixed lattice step gives the sharp weak-LIS lower bound from
the deterministic forest contract. No assumption on the span, period,
size of the zero atom or number of nonzero atoms is required. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open AddSubgroup MeasureTheory ProbabilityTheory Local Replay Filter Real
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {d : ℝ}

set_option maxHeartbeats 1000000 in
theorem lattice_lower_no_zero (rows : HasRows) (hx : CenteredWalk X μ) (hd : 0 < d)
    (hl : ∀ᵐ ω ∂μ, X 0 ω ∈ zmultiples d) (hz : ∀ᵐ ω ∂μ, X 0 ω ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * target n ≤ meanLis X μ n := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have ha : AEMeasurable (X 0) μ := (hx.meas 0).aemeasurable
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff ha).mpr inferInstance
  have hm : Moments (μ.map (X 0)) := by
    refine ⟨?_,?_,(integral_map ha measurable_id.aestronglyMeasurable).trans hx.centered⟩
    · exact (integrable_map_measure measurable_id.aestronglyMeasurable ha).mpr
        (hx.square.integrable (by norm_num))
    · exact (integrable_map_measure (by fun_prop) ha).mpr hx.square.integrable_sq
  have hz' : ∀ᵐ x ∂μ.map (X 0), x ≠ 0 :=
    (ae_map_iff ha (measurableSet_singleton (0:ℝ)).compl).mpr hz
  have hl' : ∀ᵐ x ∂μ.map (X 0), x ∈ zmultiples d := (ae_map_iff ha (axis_meas d)).mpr hl
  exact dyadic_purchase rows hx.toIID (fun _ hK ↦ purchase_radius hm hz' hd hl' hK.le)

theorem lattice_lower (rows : HasRows) (hx : CenteredWalk X μ) (hd : 0 < d)
    (hl : ∀ᵐ ω ∂μ, X 0 ω ∈ zmultiples d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * target n ≤ meanLis X μ n := by
  refine Renewal.lower_delete_zero hx (axis_meas d) hl ?_
  intro P inst Y hY hm
  exact lattice_lower_no_zero rows hY hd (hm.mono fun _ h ↦ h.1) (hm.mono fun _ h ↦ h.2)

#print axioms lattice_lower
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
