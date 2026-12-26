import KiwiLean.R404.Dec26PhysicalTilePortLaw
import KiwiLean.R404.Dec26JointAdaptiveOpenPorts
import KiwiLean.R404.Dec26OrdinaryRedGraphList

/-! From ordinary, one-colour full-hex cluster coordinates in the actual
raw rectangle, the sharp terminal indicator is Cauchy ON the specified
coupling, not only in distribution. This in particular allows observing
an unrelated convergent annular feature on that same sample. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory Filter RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
variable {Ω E:Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem coupled_sharp_from_hex (μ:Measure Ω)[IsFiniteMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))(Q:Query)
    (raw:HexCutoffList μ F Q.domain Q.colour):eventCauchy μ (fun n=> F n ⁻¹' Q.hit n):=by
  apply eventCauchy_approx μ
  intro ε pos
  obtain ⟨m,quiet,tall⟩:=((small_envelope Q pos).and (eventually_gt_atTop (0:ℕ))).exists
  have mp':0<(m:ℝ):=by exact_mod_cast tall
  obtain ⟨w,wp,wm,good⟩:=one_critical_hex_read μ F (fun n=>(mp n).measurable) Q raw
     (show 0<1/(m:ℝ) by positivity)
  refine ⟨fun n=>F n ⁻¹' Q.openAt w w n,good,?_⟩
  filter_upwards [quiet] with n small
  have mA:MeasurableSet (Q.hit n):=measurable_colourCross ..
  have mB:MeasurableSet (Q.openAt w w n):=measurable_colourCross ..
  have me:MeasurableSet (errors (Q.hit n) (Q.openAt w w n)):=(mA.diff mB).union (mB.diff mA)
  change μ.real (F n ⁻¹' errors (Q.hit n) (Q.openAt w w n))≤ε
  rw [(mp n).measureReal_preimage me.nullMeasurableSet]
  apply (measureReal_mono (s₂:=Q.envelope m n) ?_).trans small.le
  intro x diff
  by_contra safe
  have agree:=every_adaptive_open_read Q m n x safe Q.colour wp wm.le wp wm.le
  rcases diff with ⟨yes,no⟩|⟨yes,no⟩
  · exact no (agree.mpr yes)
  exact no (agree.mp yes)

theorem coupled_sharp_from_single_red (μ:Measure Ω)[IsProbabilityMeasure μ](F:ℕ→Ω→Config)
    (mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (ν:Measure E)[IsProbabilityMeasure ν](loops:ℕ→Config→E)(ml:∀n,Measurable (loops n))
    (X:Ω→E)(mx:Measurable X)(J:E→E)(iso:Isometry J)
    (rev:∀n,∀ᵐ u ∂siteLaw critical,loops n (flipColors u)=J (loops n u))
    (base:TendstoInMeasure μ (fun n z=>loops n (F n z)) atTop X)(Q:Query)
    (red:OrdinaryRedGraphList ν loops (fun n=>(room Q.domain n).sites) (fun n=>(room Q.domain n).finite_sites)):
    eventCauchy μ (fun n=>F n ⁻¹' Q.hit n):=
  coupled_sharp_from_hex μ F mp Q
    (OrdinaryRedGraphList.from_original_loops μ F mp ν loops ml X mx J iso rev base _ _ red Q.colour)

#print axioms coupled_sharp_from_single_red
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
