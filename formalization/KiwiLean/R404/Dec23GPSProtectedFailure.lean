import KiwiLean.R404.Dec23GPSProtectedTerminals

noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSNetwork.Overlap

def protectedFailure (W:Finset Site) (D:Set Site) (t:ℕ) (x y:Config):Prop:=
  ∃n:ℕ,∃_i:Fin n,∃A:Fin n→Set Site,
    (∀k,∃a∈A k,∃b∈A k,2*(t+1)<latticeDist a b) ∧
    (∀k,∀a∈A k,∀b∈A k,Walk ((openSites x∩openSites y)∩D) a b) ∧
    common (openSites y∩(W:Set Site)) A ∧ ¬common (openSites x∩D) A

end KiwiLean.R404.Triangular.GPSPlane
