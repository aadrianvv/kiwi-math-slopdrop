import KiwiLean.R404.Dec26BindOrdinaryWhite
import KiwiLean.R404.Dec26JointWhiteSimulator
import KiwiLean.R404.Dec26OrdinaryLiteralWeakRooms
/-! Observe the actual finite all-open simulator on the ordinary red
cluster field. The positive widths are chosen at continuity radii
from the actual critical source, not guessed/hypothesized joint prices. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open IntegerBags TopologicalSpace GPSPlane.CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def WhitePanelSimulator.softRead {I:Type}{μ:Measure Config}{F:I→ ℕ→ Set Config}{ε:ℝ}
    (S:WhitePanelSimulator μ F ε)(d:S.Slot→ ℝ)(i:I)(n:ℕ)(ω:Config):Prop:=
  S.accept i (fun j=>ω∈(S.pattern j).asOrdinary.openAt (d j) (d j) n)

theorem simulator_from_literal_red_weak {I:Type}{F:I→ ℕ→ Set Config}{ε h:ℝ}
    (S:WhitePanelSimulator (siteLaw critical) F ε)
    (ν:Measure E)[IsProbabilityMeasure ν](compactify:(ℝ×ℝ)→ X)(loops:ℕ→ Config→ E)(J:E→ E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→ OrdinaryRedRoom ν loops a b)
    (test:(I→ Prop)→ Prop)(positive:0<h):
    ∃d:S.Slot→ ℝ,(∀j,0<d j ∧ d j<h) ∧ ∃p:ℝ,
      Tendsto (fun n=>(siteLaw critical).real {ω|test (fun i=>S.softRead d i n ω)}) atTop (𝓝 p):=by
  let _ : Fintype S.Slot:=S.finite
  let decision:=fun bits:S.Slot→ Bool=>test (fun i=>S.accept i (fun j=>bits j=true))
  obtain ⟨d,width,p,limit⟩:=finite_open_from_literal_red_law ν compactify loops J native source
    (fun j=>(S.pattern j).asOrdinary) decision positive
  refine ⟨d,width,p,limit.congr (fun n=>?_)⟩
  congr 1
  ext ω
  simp only [mem_ofPred_eq,decision,WhitePanelSimulator.softRead,decide_eq_true_eq]

#print axioms simulator_from_literal_red_weak
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
