import KiwiLean.R404.RingRoughExteriorWall
import KiwiLean.R404.RingRoughLocalCycle
/-! # Near and far contacts of an actual missed-bank separator
A real same-color path connects the local start to the witness inside the buffered arm.
Each of the two short uncoloured connector certificates ends at an exposed vertex. -/
noncomputable section
namespace KiwiLean.R398.Arm
open Set KiwiLean.R404.Triangular
theorem missed_wall_hits_near_and_far {V H B N F:Set Site} (dom:Domain V) {ω:Config} {x t:Site}
  (track:Walk ((openSites ω∩V)∩H) x t) (bank:∀a∈V∩H,∀v∉V,adjacent a v→a∈B)
  (miss:∀a∈B,¬Walk (openSites ω∩V) x a)
  (near:∃p y,Walk N x p ∧ adjacent p y ∧ y∉V)
  (far:∃p y,Walk F t p ∧ adjacent p y ∧ y∉V):
  ∃C:LatticeCycle,C.Surrounds x ∧ C.vertices⊆V ∧ (∀v∈C.vertices,v∈H→ω v=false) ∧
    (C.vertices∩N).Nonempty ∧ (C.vertices∩F).Nonempty:=by
  obtain ⟨C,circ,fill,inside,closed⟩:=original_missed_wall_cycle dom.1 track.1 bank miss
  obtain ⟨p,y,pw,py,out⟩:=near
  obtain ⟨q,z,qw,qz,out'⟩:=far
  exact ⟨C,circ,inside,closed,
    true_wall_path_hits_cycle dom inside circ (fill (Walk.refl track.1)) pw py out,
    true_wall_path_hits_cycle dom inside circ (fill track) qw qz out'⟩
#print axioms missed_wall_hits_near_and_far
end KiwiLean.R398.Arm

