import KiwiLean.R404.Dec26SimultaneousRedDecoder
import KiwiLean.R404.Dec26JointAdaptiveOpenPorts
import KiwiLean.R404.Dec25CorridorConditionalError
/-! Genuine ordinary single-colour source to actual conditional finite
simulator. Fix a decision whose unconditioned price is wanted; choose
one thin red aperture for every simulator input from the genuine
weak cluster law. At these SAME widths all other decisions, even
configuration-dependent, may be tested under any original positive-mass
conditioning event. No weak law for the CONDITIONED field is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open IntegerBags TopologicalSpace GPSPlane.CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem finite_geometric_thinPortLoss {I:Type}[Fintype I](Q:I→IntegerBags.Query)
    {η:ℝ}(p:0<η):thinPortLoss (siteLaw critical) Q η:=by
  obtain ⟨m,mp,cost⟩:=((eventually_gt_atTop (0:ℕ)).and (finite_every_width Q p)).exists
  refine ⟨1/(m:ℝ),by positivity,?_⟩
  intro d small
  filter_upwards [cost] with n cal
  apply (measureReal_mono (s₂:=⋃j,(Q j).envelope m n) _).trans cal.1
  rintro ω ⟨j,no⟩
  by_contra outside
  have normalized:=cal.2 ω outside j (Q j).colour (d j) (d j) (small j).1 (small j).2.le (small j).1 (small j).2.le
  exact no normalized.symm

theorem simulator_from_ordinary_red_under_condition {I:Type}{F:I→ ℕ→ Set Config}{δ η h c:ℝ}
    (S:WhitePanelSimulator (siteLaw critical) F δ)
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→ X)(loops:ℕ→ Config→ E)(J:E→ E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→ OrdinaryRedRoom ν loops a b)
    (test:(I→ Prop)→ Prop)(dp:0≤δ)(np:0<η)(hp:0<h)(cp:0<c):
    ∃d:S.Slot→ ℝ,(∀j,0<d j ∧ d j<h) ∧ (∃p:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|test (fun i=>S.softRead d i n ω)}) atTop (𝓝 p)) ∧
      ∀ᶠ n:ℕ in atTop,∀A:Set Config,c≤(siteLaw critical).real A→ ∀f:Config→ (I→ Prop)→ Prop,
        |(siteLaw critical).real (A∩{ω|f ω (fun i=>ω∈F i (S.k*(n+1)))})/(siteLaw critical).real A-
         (siteLaw critical).real (A∩{ω|f ω (fun i=>S.softRead d i n ω)})/(siteLaw critical).real A|
          ≤(δ+η)/c:=by
  let _ : Fintype S.Slot:=S.finite
  exact simulator_from_red_with_port_loss S ν compactify loops J native source
    (finite_geometric_thinPortLoss _ np) test dp np hp cp

theorem full_simulator_from_single_red {I:Type}{F:I→ ℕ→ Set Config}{δ η h c:ℝ}
    (S:WhitePanelSimulator (siteLaw critical) F δ)
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→ X)(loops:ℕ→ Config→ E)(J:E→ E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→ OrdinaryRedRoom ν loops a b)
    (dp:0≤δ)(np:0<η)(hp:0<h)(cp:0<c):
    ∃d:S.Slot→ ℝ,(∀j,0<d j ∧ d j<h) ∧ (∀test:(I→Prop)→Prop,∃p:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|test (fun i=>S.softRead d i n ω)}) atTop (𝓝 p)) ∧
      ∀ᶠ n:ℕ in atTop,∀A:Set Config,c≤(siteLaw critical).real A→ ∀f:Config→ (I→ Prop)→ Prop,
        |(siteLaw critical).real (A∩{ω|f ω (fun i=>ω∈F i (S.k*(n+1)))})/(siteLaw critical).real A-
         (siteLaw critical).real (A∩{ω|f ω (fun i=>S.softRead d i n ω)})/(siteLaw critical).real A|
          ≤(δ+η)/c:=by
  let _ : Fintype S.Slot:=S.finite
  exact simultaneous_red_decoder S ν compactify loops J native source (finite_geometric_thinPortLoss _ np) dp np hp cp

#print axioms full_simulator_from_single_red

#print axioms finite_geometric_thinPortLoss
#print axioms simulator_from_ordinary_red_under_condition
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
