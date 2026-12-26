import KiwiLean.R404.Dec26OrdinaryCommonWidths
import KiwiLean.R404.Dec26OrdinaryLiteralWeakRooms
/-! Genuine ordinary single-colour source; importantly ONE selected
aperture vector now works for EVERY event of the entire finite joint
port configuration, not just for a decision fixed ahead of the widths.
No conditional or multi-colour weak limit is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace CCKInterface
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] tileCoordinateMeas tileCoordinateBorel
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] 
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem literal_red_common_widths {I:Type*}[Fintype I](ν:Measure E)[IsProbabilityMeasure ν]
    (compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(J:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b → OrdinaryRedRoom ν loops a b)
    (Q:I→Query){h:ℝ}(hp:0<h):
    ∃ d:I→ℝ,(∀i,0<d i ∧ d i<h) ∧ ∀accept:(I→Bool)→Prop,∃t:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|accept (fun i=>decide (ω∈(Q i).openAt (d i) (d i) n))})
        atTop (𝓝 t):=by
  let test:=source (-1,-1) (1,1) (0,0) (by norm_num [aboutKernel])
  have weak:TendstoInDistribution loops atTop id (fun _=>siteLaw critical) ν:=
    (test.red.red 0).continuous_comp (continuous_fst:Continuous (Prod.fst:E×TileCoordinate→E))
  let p n:ProbabilityMeasure E:=⟨(siteLaw critical).map (loops n),inferInstance⟩
  have base:Tendsto p atTop (𝓝 (⟨ν,inferInstance⟩:ProbabilityMeasure E)):=by
    simpa only [Measure.map_id] using weak.tendsto
  obtain ⟨U,law,lim⟩:=KiwiLean.R404.OrdinaryCouple.same_sample_from_weak base
  let μ:=ν.prod (volume:Measure (Set.Icc (0:ℝ) 1))
  obtain ⟨F,mp,coupled⟩:=KiwiLean.R404.OrdinaryGraph.coupled_original_fields μ (siteLaw critical)
    loops native.measurable U law Prod.fst measurable_fst lim
  apply common_widths_from_ordinary_rectangles _ F mp Q _ hp
  intro i
  apply provider_of_enclosures (Q i)
  intro a b o good
  let T:=source a b o good
  exact ⟨T.sites,T.finite,T.encloses,T.boundary,
    OrdinaryRedGraphList.from_original_loops _ F mp ν loops native.measurable (Prod.fst ∘ Prod.fst)
      (measurable_fst.comp measurable_fst) J native.isometry (fun n=>Filter.Eventually.of_forall (native.flip n))
      coupled T.sites T.finite T.red (Q i).colour⟩

#print axioms literal_red_common_widths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
