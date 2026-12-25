import KiwiLean.R007.RareMovingThreshold
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A bounded nonnegative continuous mark may be evaluated with a
moving threshold in any continuous real readout of weakly convergent
finite laws, even if they have zero masses or atoms away from the
single limiting threshold. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

def weightedRareLaw {α:Type*}[TopologicalSpace α][MeasurableSpace α]
    (μ:FiniteMeasure α)(h:α→ᵇℝ≥0):FiniteMeasure α :=
  ⟨(μ:Measure α).withDensity (fun x=>(h x:ℝ≥0∞)),
    isFiniteMeasure_withDensity (h.lintegral_lt_top_of_nnreal (μ:Measure α)).ne⟩

theorem weightedRareLaw_weak {α ι:Type*}[TopologicalSpace α][MeasurableSpace α]
    [OpensMeasurableSpace α]{l:Filter ι}
    (μs:ι→FiniteMeasure α)(μ:FiniteMeasure α)(h:α→ᵇℝ≥0)
    (weak:Tendsto μs l (𝓝 μ)):
    Tendsto (fun n=>weightedRareLaw (μs n) h) l (𝓝 (weightedRareLaw μ h)):=by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at weak ⊢
  intro f
  have hm:Measurable (fun x=>(h x:ℝ≥0∞)):=(ENNReal.continuous_coe.comp h.continuous).measurable
  have fm:Measurable (fun x=>(f x:ℝ≥0∞)):=(ENNReal.continuous_coe.comp f.continuous).measurable
  have eq (ρ:FiniteMeasure α):(∫⁻x,(f x:ℝ≥0∞) ∂(weightedRareLaw ρ h:Measure α))=
      ∫⁻x,((h*f) x:ℝ≥0∞) ∂(ρ:Measure α):=by
    change (∫⁻x,(f x:ℝ≥0∞) ∂((ρ:Measure α).withDensity (fun x=>(h x:ℝ≥0∞))))=_
    rw [lintegral_withDensity_eq_lintegral_mul _ hm fm]
    apply lintegral_congr;intro x
    simp
  simp_rw [eq]
  exact weak (h*f)

theorem weighted_moving_threshold_lintegral {α ι:Type*}[TopologicalSpace α][MeasurableSpace α]
    [OpensMeasurableSpace α]{l:Filter ι}
    (μs:ι→FiniteMeasure α)(μ:FiniteMeasure α)(h:α→ᵇℝ≥0)
    (weak:Tendsto μs l (𝓝 μ))(g:α→ℝ)(cg:Continuous g)(q:ι→ℝ){t:ℝ}
    (pos:Tendsto q l (𝓝 t))(null:(μ:Measure α) {x|g x=t}=0):
    Tendsto (fun n=>∫⁻x in {x|q n≤g x},(h x:ℝ≥0∞) ∂(μs n:Measure α)) l
      (𝓝 (∫⁻x in {x|t≤g x},(h x:ℝ≥0∞) ∂(μ:Measure α))) :=by
  have w:=weightedRareLaw_weak μs μ h weak
  have v:=FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ w cg
  have nn:((weightedRareLaw μ h).map g:Measure ℝ) {t}=0:=by
    rw [FiniteMeasure.toMeasure_map,Measure.map_apply cg.measurable (measurableSet_singleton _)]
    change ((μ:Measure α).withDensity (fun x=>(h x:ℝ≥0∞))) (g ⁻¹' {t})=0
    exact (withDensity_absolutelyContinuous (μ:Measure α) _) null
  have Z:=weak_moving_Ici_finite (fun n=>(weightedRareLaw (μs n) h).map g)
    ((weightedRareLaw μ h).map g) v q pos nn
  have eq (ρ:FiniteMeasure α)(a:ℝ):((weightedRareLaw ρ h).map g:Measure ℝ) (Ici a)=
      ∫⁻x in {x|a≤g x},(h x:ℝ≥0∞) ∂(ρ:Measure α):=by
    rw [FiniteMeasure.toMeasure_map,Measure.map_apply cg.measurable measurableSet_Ici]
    exact withDensity_apply _ (measurableSet_le measurable_const cg.measurable)
  simp_rw [eq] at Z
  exact Z

theorem weighted_moving_threshold_integral {α ι:Type*}[TopologicalSpace α][MeasurableSpace α]
    [OpensMeasurableSpace α]{l:Filter ι}
    (μs:ι→FiniteMeasure α)(μ:FiniteMeasure α)(h:α→ᵇℝ≥0)
    (weak:Tendsto μs l (𝓝 μ))(g:α→ℝ)(cg:Continuous g)(q:ι→ℝ){t:ℝ}
    (pos:Tendsto q l (𝓝 t))(null:(μ:Measure α) {x|g x=t}=0):
    Tendsto (fun n=>∫x in {x|q n≤g x},(h x:ℝ) ∂(μs n:Measure α)) l
      (𝓝 (∫x in {x|t≤g x},(h x:ℝ) ∂(μ:Measure α))) :=by
  have Z:=weighted_moving_threshold_lintegral μs μ h weak g cg q pos null
  have fin:(∫⁻x in {x|t≤g x},(h x:ℝ≥0∞) ∂(μ:Measure α))≠∞:=by
    exact ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
      (h.lintegral_lt_top_of_nnreal (μ:Measure α))).ne
  have Y:=(ENNReal.continuousAt_toReal fin).tendsto.comp Z
  have eq (ρ:FiniteMeasure α)(a:ℝ):
      (∫⁻x in {x|a≤g x},(h x:ℝ≥0∞) ∂(ρ:Measure α)).toReal=
       ∫x in {x|a≤g x},(h x:ℝ) ∂(ρ:Measure α):=by
    have hm:Measurable (fun x=>(h x:ℝ≥0∞)):=(ENNReal.continuous_coe.comp h.continuous).measurable
    rw [←integral_toReal hm.aemeasurable (ae_of_all _ (fun _=>ENNReal.coe_lt_top))]
    simp
  simp_rw [Function.comp_def,eq] at Y
  exact Y

#print axioms weighted_moving_threshold_lintegral
#print axioms weighted_moving_threshold_integral
end KiwiLean.R007.PartitionSmooth
