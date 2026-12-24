import KiwiLean.R007.EndpointIndicator
import KiwiLean.P4a.KernelPair
/-! Indicator pairing against an actual endpoint law, without imposing a density version on individual paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace Topology
theorem endpointRectangle_pair {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {ν : Measure S} [IsFiniteMeasure ν]
    {K : S × S → ℝ} {T : Perron.Op ν} {X Y : Ω → S} (hk : KernelAction ν K T)
    (hx : Measurable X) (hy : Measurable Y)
    (law : Q.map (fun ω => (X ω,Y ω)) = (ν.prod ν).withDensity (fun p => ENNReal.ofReal (K p)))
    {A B : Set S} (ma : MeasurableSet A) (mb : MeasurableSet B) :
    ⟪endpointIndicator ν ma,T (endpointIndicator ν mb)⟫ = Q.real ((X ⁻¹' A) ∩ (Y ⁻¹' B)) := by
  let V := (X ⁻¹' A) ∩ (Y ⁻¹' B)
  have mv : MeasurableSet V := (hx ma).inter (hy mb)
  have H : Q.map (fun w => (X w,Y w)) ≪ ν.prod ν := law.symm ▸ withDensity_absolutelyContinuous _ _
  have ea : ⇑(endpointIndicator ν ma) =ᵐ[ν] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have eb : ⇑(endpointIndicator ν mb) =ᵐ[ν] B.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have e : (fun w => endpointIndicator ν ma (X w) * endpointIndicator ν mb (Y w)) =ᵐ[Q] V.indicator (fun _ => (1:ℝ)) := by
    have l := ae_of_ae_map (hx.prodMk hy).aemeasurable (p := fun p => endpointIndicator ν ma p.1 = A.indicator (fun _ => (1:ℝ)) p.1)
      (H.ae_le (Measure.quasiMeasurePreserving_fst.ae ea))
    have r := ae_of_ae_map (hx.prodMk hy).aemeasurable (p := fun p => endpointIndicator ν mb p.2 = B.indicator (fun _ => (1:ℝ)) p.2)
      (H.ae_le (Measure.quasiMeasurePreserving_snd.ae eb))
    filter_upwards [l,r] with w hw hw'
    change endpointIndicator ν ma (X w) * endpointIndicator ν mb (Y w) = _
    rw [hw,hw']
    by_cases h : X w ∈ A <;> by_cases h' : Y w ∈ B <;> simp [V,Set.indicator,h,h']
  rw [hk.pair hx hy law (((integrable_const (1:ℝ)).indicator mv).congr e.symm),
    integral_congr_ae e,integral_indicator_const 1 mv]
  simp [V]

#print axioms endpointRectangle_pair
end KiwiLean.R007.Gaussian
