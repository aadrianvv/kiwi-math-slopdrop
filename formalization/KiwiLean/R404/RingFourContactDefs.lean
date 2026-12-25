import KiwiLean.R404.RingWireDefs
import KiwiLean.R404.RingWiredExterior
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.Triangular.RimRead
def fourBankContacts {V:Set Site} (D:Pointed V) (z:Triple) (C:Set Site) (w:Config) : Prop :=
  let O:=openSites w
  (across (O∩V) (D.openArcBank 0 (z 0)) (shore C) ∧ across (O∩V) (D.openArcBank (z 1) (z 2)) (shore C)) ∧
   (across (Oᶜ∩V) (D.openArcBank (z 0) (z 1)) (shore C) ∧ across (Oᶜ∩V) (D.openArcBank (z 2) (2*π)) (shore C))
#print axioms fourBankContacts
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
