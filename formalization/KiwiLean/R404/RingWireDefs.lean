import KiwiLean.R404.RingClosedBankTiles
import KiwiLean.R404.RingWiredExterior
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.RimRead
def whiteWire {V:Set Site} (D:Pointed V) (z:Triple) (O:Set Site) : Prop :=
  across (O∩V) (D.openArcBank 0 (z 0)) (D.openArcBank (z 1) (z 2))
def blackWire {V:Set Site} (D:Pointed V) (z:Triple) (O:Set Site) : Prop :=
  across (O∩V) (D.openArcBank (z 0) (z 1)) (D.openArcBank (z 2) (2*π))
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

