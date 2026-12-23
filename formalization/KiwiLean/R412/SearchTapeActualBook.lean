import KiwiLean.R412.SearchMetadataOrdinalPage
import KiwiLean.R412.SearchTapeCarrierNames

set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork
variable {A:Type}
def FinBook.sameKey [DecidableEq A] (d:FinBook A) (w:ℕ) (u v:A):Bool×ℕ:=
  let a:=d.locate w u;let b:=d.locate w v;let e:=ordinalTest a.1 b.1
  (e.1,a.2+b.2+e.2+4)
theorem FinBook.sameKey_spec [DecidableEq A] (d:FinBook A) (w:ℕ) (u v:A):
    ((d.sameKey w u v).1=true↔u=v) ∧ (d.sameKey w u v).2≤
      2*(1+d.data.length*(w+4)+3)+(2*d.data.length+2)+4:=by
  obtain ⟨U,UC⟩:=d.locate_spec w u
  obtain ⟨V,VC⟩:=d.locate_spec w v
  constructor
  · change (ordinalTest _ _).1=true↔_
    rw [ordinalTest_true,U,V];exact d.equiv.symm.injective.eq_iff
  have E:=ordinalTest_work (d.locate w u).1 (d.locate w v).1
  change _+_+_+4≤_
  change (ordinalTest _ _).2≤2*d.data.length+2 at E
  omega
#print axioms FinBook.sameKey_spec
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
