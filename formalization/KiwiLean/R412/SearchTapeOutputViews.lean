import KiwiLean.R412.SearchTapeVerifiedFrame

/-! Read an actual stored offer. This value-level transport never invokes or presumes a solver. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing PrivateGrid
def mapPublic {A B:Type*} (f:A→B) (v:Guarded A):Guarded B:=v.map (Option.map f)
def offerView (v:ℕ) (g:Guarded (DiskFrame×Fraction)):Guarded (Proposal (Fin v)×ℚ):=
  g.map (Option.map (fun p=>(p.1.interpret v,p.2.read)))
end KiwiLean.R412.BitWork
