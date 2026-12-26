import KiwiLean.P4a.PerronOrder
/-! Scalar indicator in L² and positive pairing on positive-mass endpoint sets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace Topology
def endpointIndicator {S : Type} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    {A : Set S} (ha : MeasurableSet A) : Lp ℝ 2 ν :=
  indicatorConstLp 2 ha (measure_ne_top ν _) 1

theorem endpointIndicator_pos {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {A : Set S} (ha : MeasurableSet A) (ha' : 0 < ν A) {f : Lp ℝ 2 ν}
    (hf : ∀ᵐ w ∂ν, 0 < f w) : 0 < ⟪f, endpointIndicator ν ha⟫ := by
  apply Perron.pair_pos hf
  · apply (Lp.coeFn_nonneg _).mp
    have H : ⇑(endpointIndicator ν ha) =ᵐ[ν] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    exact H.mono fun w h => h ▸ indicator_nonneg (fun _ _ => zero_le_one) w
  · have hh : ⟪endpointIndicator ν ha,endpointIndicator ν ha⟫ = ν.real A :=
      (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha ha).trans (by rw [inter_self])
    intro h
    rw [h,inner_zero_left] at hh
    exact (ENNReal.toReal_pos ha'.ne' (measure_ne_top ν _)).ne hh

#print axioms endpointIndicator_pos
end KiwiLean.R007.Gaussian
