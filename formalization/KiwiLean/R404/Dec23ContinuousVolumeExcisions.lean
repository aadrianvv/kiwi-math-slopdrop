import KiwiLean.R404.Dec23VolumeTemplate
import KiwiLean.R404.Dec23UniformBandExcisions
import KiwiLean.R404.Dec23SpatialKernelMean
/-! Actual, bias-uniform truncation of the continuous area kernel, including
the infinite cluster. The cost is the single true dyadic-shell loss, not a
number of atoms times a per-atom error. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology BigOperators Classical

theorem capped_integral_loss (p:Icc (0:ℝ) 1){A S:Set Config}(Ame:MeasurableSet A)(Sme:MeasurableSet S)(inside:S⊆A)
    {f:Config→ℝ}(fI:Integrable f (siteLaw p))(nn:∀ω,0≤f ω)(unit:∀ω,f ω≤1)(off:∀ω,ω∉A→f ω=0):
    |(∫ω,f ω ∂siteLaw p)-(∫ω,S.indicator f ω ∂siteLaw p)|≤(siteLaw p).real A-(siteLaw p).real S:=by
  let μ:=siteLaw p
  have C:MeasurableSet (A\S):=Ame.diff Sme
  rw [←integral_sub fI (fI.indicator Sme),←measureReal_sdiff inside Sme (measure_ne_top μ _),←integral_indicator_one C]
  exact abs_integral_le_integral_abs.trans (integral_mono (fI.sub (fI.indicator Sme)).abs ((integrable_const 1).indicator C) (fun ω=>by
    by_cases h:ω∈S
    · simp [Set.indicator_of_mem h,h]
    · by_cases a:ω∈A
      · simp only [Set.indicator_of_notMem h,sub_zero,abs_of_nonneg (nn ω),Set.indicator_of_mem (show ω∈A\S from ⟨a,h⟩)]
        exact unit ω
      · simp [h,a,off ω a]))

theorem uniform_continuous_volume_excisions {Λ:ℝ}(arms:UniformCardinalityArms Λ)(escape:UniformFiniteEscape):
    ∃err:ℕ→ℝ,Tendsto err atTop (𝓝 0) ∧ ∀h:ℕ,0<h→∀β A:ℝ,0<β→β≤1/(8*(h:ℝ))→(h:ℝ)≤A→
      ∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,|leadingArgument n p|≤Λ→∀v:ℝ,0<v→v≤1/2→
      let S:=trimmedMacroMass n ⌈A*volumeRadius n⌉₊ ⌊β*volumeRadius n⌋₊ n (n+n)
      (n:ℝ)^(5/91:ℝ)*|(∫ω,areaTemplate n v ω ∂siteLaw p)-(∫ω,S.indicator (areaTemplate n v) ω ∂siteLaw p)|≤err h:=by
  obtain ⟨err,dec,T⟩:=uniform_band_cutoff_price arms escape
  refine ⟨err,dec,?_⟩
  intro h hp β A bp bs al
  filter_upwards [T h hp β A bp bs al,area_aperture_window hp bp bs al,eventually_gt_atTop (0:ℕ)] with n loss rad np p near v vp vs
  let m:=⌈A*volumeRadius n⌉₊
  let t:=⌊β*volumeRadius n⌋₊
  let D:=volumeCardinalInterval n n
  let S:=trimmedMacroMass n m t n (n+n)
  have incl:S⊆D:=fun _ hw=>hw.1
  have Dm:MeasurableSet D:=measurable_clusterVolume (Set.to_countable {x:ℕ∞|(n:ℕ∞)≤x ∧ x<((n+n:ℕ):ℕ∞)}).measurableSet
  have Sm:MeasurableSet S:=measurable_trimmedMacroMass n _ _ rad.1 rad.2.2.1
  have I:Integrable (areaTemplate n v) (siteLaw p):=integrable_volume_tent_of_cardinal p (fun y:ℕ∞=>((y.toNat:ℝ)/(n:ℝ)-1)/v)
  have bound:=capped_integral_loss p Dm Sm incl I (fun _=>volumeTent_nonneg _) (fun _=>volumeTent_le_one _)
    (fun ω hw=>areaTemplate_supported np vp vs ω (by simpa only [D,dyadicFiniteVolumeBand,volumeCardinalInterval,two_mul] using hw))
  have C:=loss p near n n le_rfl (by omega)
  change _*|_-_|≤_ at C
  have ord:0≤(siteLaw p).real D-(siteLaw p).real S:=sub_nonneg.mpr (measureReal_mono incl)
  change (n:ℝ)^(5/91:ℝ)*|(siteLaw p).real D-(siteLaw p).real S|≤err h at C
  rw [abs_of_nonneg ord] at C
  exact (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans C

#print axioms capped_integral_loss
#print axioms uniform_continuous_volume_excisions
end KiwiLean.R404.Triangular.RecordCross
end
