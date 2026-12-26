import KiwiLean.R404.Dec26OrdinaryLiteralSharpTerminals
import KiwiLean.R404.Dec26BindOrdinaryWhite
/-! Bind the unconditioned red source to the precise positive-price
interface: on the same integer lattice, every fixed all-open
intersection in arbitrary overlapping boards has an actual (not
Cesàro) limiting probability. No thin-aperture premise remains. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open IntegerBags TopologicalSpace GPSPlane.CCKInterface
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section
variable {X Z E:Type*} [MetricSpace Z] [SecondCountableTopology Z] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem actual_white_prices_from_single_red (ν:Measure E)[IsProbabilityMeasure ν]
    (compactify:(ℝ×ℝ)→X)(loops:ℕ→Config→E)(J:E→E)
    (native:ClippedPresentation (Z:=Z) mesh compactify loops J)
    (source:∀a b o:ℝ×ℝ,aboutKernel o a b→OrdinaryRedRoom ν loops a b):WhitePatternPrices (siteLaw critical):=by
  apply white_prices_of_ordinary
  intro I _ Q _
  obtain ⟨p,h⟩:=finite_sharp_from_literal_red_law ν compactify loops J native source Q (fun t=>∀i,t i=true)
  exact ⟨p,by simpa only [decide_eq_true_eq] using h⟩

#print axioms actual_white_prices_from_single_red
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
