import KiwiLean.R412.GuessCode
import KiwiLean.R412.SearchTerminalCarrierHost

/-! A realized answer is physically serialized in a different finite
vertex/edge carrier from the temporary candidate. It is not equal as a
heterogeneous proposal. Its score is identical and the compact
proposal itself is a bona fide realization of the original fixed host. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Routing.Code
open Scheme.Catalogue.Junctions Stretch.Cone.Run Perturbation.Exact PrivateGrid
variable {V Y E X' F':Type} {H:Diagram Y E} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (C:Code V H)
def namedBox (i:(C.X⊕C.Z)≃X') (j:C.split.Gap≃F') (s:Frame (C.X⊕C.Z) C.split.Gap×ℚ) : Proposal V×ℚ:=
  (⟨X',F',i∘C.includeV,(s.1.rename i).reedge j⟩,s.2)

variable [Fintype X'] [DecidableEq X'] (i:(C.X⊕C.Z)≃X') (j:C.split.Gap≃F')
    (g:Adj V) {G:SimpleGraph V} (rep:Represents g G) (con:G.Connected)
include rep con in
theorem named_output_valid (u:C.Tape) {s:Frame (C.X⊕C.Z) C.split.Gap×ℚ}
    (hit:C.print.submit C.chart C.scales C.problem C.order C.bits C.base C.aux C.diagram C.vertex g C.includeV C.positive u=
      some (some s)):
    (C.namedBox i j s).1.Valid H G (C.namedBox i j s).2:=by
  obtain ⟨Z,q⟩:=s
  have check:=C.print.submit_score C.chart C.scales C.problem C.order C.bits C.base C.aux C.diagram
    C.vertex g C.includeV C.positive u hit
  rw [C.agrees] at check
  have eq:=(Z.rename_verify i (C.split.diagram.turn C.flip) C.vertex g C.includeV (Fintype.card C.X)).trans check
  obtain ⟨ok,_,truth⟩:=Frame.verify_sound (i∘C.vertex) (i∘C.includeV) (Fintype.card C.X) rep con eq
  refine ⟨ok,?_⟩
  change Certified H G (i∘C.includeV) q ((Z.rename i).reedge j)
  simpa only [Certified,Frame.reedge_net] using truth

#print axioms named_output_valid
end KiwiLean.R412.Routing.Code
