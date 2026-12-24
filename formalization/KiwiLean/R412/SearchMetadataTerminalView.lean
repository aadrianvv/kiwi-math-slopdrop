import KiwiLean.R412.SearchTerminalPublishedOriginal
import KiwiLean.R412.SearchTapeOutputViews
import KiwiLean.R412.SearchTapeNamedValid
/-! Change the two display names for the same option mapping before
specializing the original program and its large LP alphabet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Scheme.Catalogue.Junctions Stretch.Cone.Run Perturbation.Exact PrivateGrid
open scoped Classical
noncomputable section
theorem actualTerminalView {n:ℕ} {Y E X' F':Type} {H:Diagram Y E}
    [Fintype Y] [Fintype E] (C:Code (Fin n) H) (i:(C.X⊕C.Z)≃X') (j:C.split.Gap≃F')
    {disk:Guarded (DiskFrame×Fraction)} {truth:Guarded (Frame (C.X⊕C.Z) C.split.Gap×ℚ)}
    (native:terminalMap (fun p=>(p.1.interpret n,p.2.read)) disk=
      terminalMap (fun p=>((⟨X',F',i∘C.includeV,(p.1.rename i).reedge j⟩:Proposal (Fin n)),p.2)) truth):
    offerView n disk=mapPublic (C.namedBox i j) truth:=native
#print axioms actualTerminalView
end
end KiwiLean.R412.BitWork
