import Mathlib.Geometry.Euclidean.Volume.Measure
/-! Exact two-sided Borel distortion for the intrinsic dimension-normalized
Hausdorff measure in a bi-Lipschitz chart. On a Euclidean chart this is
literal Lebesgue volume. No Jacobian or absolute continuity is assumed.
The conclusion does not identify a separately specified measure on M. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal NNReal
variable {E X:Type*} [EMetricSpace E] [EMetricSpace X]
    [MeasurableSpace E] [MeasurableSpace X] [BorelSpace E] [BorelSpace X]

theorem normalized_image_price (d:ℕ) {φ:E→X} {C:Set E} {K:ℝ≥0}
    (lip:LipschitzOnWith K φ C) :
    μHE[d] (φ '' C) ≤ (K:ℝ≥0∞)^d*μHE[d] C := by
  have H:=lip.hausdorffMeasure_image_le (d:=(d:ℝ)) (Nat.cast_nonneg d)
  rw [ENNReal.rpow_natCast] at H
  change _*μH[d] (φ '' C) ≤ (K:ℝ≥0∞)^d*(_*μH[d] C)
  exact (mul_le_mul_right H _).trans_eq (mul_left_comm _ _ _)

/-- Both directions hold as inequalities of measures, hence at all
Borel subsets simultaneously with the *same* constants. -/
theorem metric_chart_volume (d:ℕ) (C:Set E) (T:Set X) (φ:E→X) (ψ:X→E)
    (φm:Measurable φ) (maps:MapsTo φ C T) (onto:SurjOn φ C T)
    (left:LeftInvOn ψ φ C) {K L:ℝ≥0}
    (fl:LipschitzOnWith K φ C) (bl:LipschitzOnWith L ψ T) :
    (μHE[d].restrict C).map φ ≤ (L:ℝ≥0∞)^d • μHE[d].restrict T ∧
    μHE[d].restrict T ≤ (K:ℝ≥0∞)^d • (μHE[d].restrict C).map φ := by
  constructor
  · apply Measure.le_iff.2
    intro A mA
    rw [Measure.map_apply φm mA,Measure.restrict_apply (φm mA),
      Measure.smul_apply,Measure.restrict_apply mA]
    have incl:φ ⁻¹' A ∩ C ⊆ ψ '' (A ∩ T):=by
      intro x hx
      exact ⟨φ x,⟨hx.1,maps hx.2⟩,left hx.2⟩
    exact (measure_mono incl).trans (normalized_image_price d (bl.mono inter_subset_right))
  · apply Measure.le_iff.2
    intro A mA
    rw [Measure.smul_apply,Measure.map_apply φm mA,Measure.restrict_apply (φm mA),
      Measure.restrict_apply mA]
    have incl:A ∩ T ⊆ φ '' (φ ⁻¹' A ∩ C):=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=onto hy.2
      exact ⟨x,⟨hy.1,hx⟩,rfl⟩
    exact (measure_mono incl).trans (normalized_image_price d (fl.mono inter_subset_right))

theorem euclidean_chart_volume {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (C:Set V) (T:Set X) (φ:V→X) (ψ:X→V) (φm:Measurable φ) (maps:MapsTo φ C T)
    (onto:SurjOn φ C T) (left:LeftInvOn ψ φ C) {K L:ℝ≥0}
    (fl:LipschitzOnWith K φ C) (bl:LipschitzOnWith L ψ T) :
    let d:=Module.finrank ℝ V
    (volume.restrict C).map φ ≤ (L:ℝ≥0∞)^d • μHE[d].restrict T ∧
    μHE[d].restrict T ≤ (K:ℝ≥0∞)^d • (volume.restrict C).map φ :=by
  simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
    metric_chart_volume (Module.finrank ℝ V) C T φ ψ φm maps onto left fl bl

#print axioms normalized_image_price
#print axioms metric_chart_volume
#print axioms euclidean_chart_volume
end KiwiLean.S0003
