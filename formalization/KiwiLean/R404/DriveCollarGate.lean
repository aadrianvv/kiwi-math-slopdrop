import KiwiLean.R404.DriveCollar
import KiwiLean.R404.DriveArcLayer
import KiwiLean.R398.Dec23CriticalColorReversal

/-! After peeling with one color, every exterior neighbor of the
retained component has the opposite color. Two sites in that component
wired to its boundary by the opposite color therefore have a genuine
monochromatic connection in the original domain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

namespace Collar

variable {x y : Site}

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

theorem colored (hx : x ∈ wall (core V ω)) :
    x ∈ openSites (flipColors ω) ∩ V := by
  obtain ⟨miss,y,hy,ad⟩ := hx
  have path : Walk (KiwiLean.R398.Arm.residual V ω) 0 y := hy
  have out := path.target_mem.2 x ad
  have mem : x ∈ V := by_contra fun h => out (wired_outside h ω)
  refine ⟨?_,mem⟩
  change (!ω x) = true
  by_contra no
  have white : ω x = true := by simpa using no
  apply miss
  exact path.tail ad ⟨out,fun z e wz => out (wired_step wz (adjacent_symm e) white)⟩

theorem to_wall (hx : x ∈ V) (w : x ∈ wired V ω) :
    ∃ z ∈ wall V, Walk ((openSites ω ∩ V) ∪ wall V) x z := by
  obtain ⟨s,hs,path⟩ := w
  obtain ⟨u,hu,walk,v,hv,ad⟩ := walk_to_exit hx (walk_reverse path) hs
  have mem : v ∈ wall V := ⟨hv,u,hu,ad⟩
  refine ⟨v,mem,(walk.mono ?_).tail ad (Or.inr mem)⟩
  exact fun _ m => Or.inl ⟨m.1.resolve_right (fun k => k m.2),m.2⟩

theorem connect (d : Domain V) (hx : x ∈ V) (hy : y ∈ V)
    (wx : x ∈ wired V ω) (wy : y ∈ wired V ω) :
    Walk ((openSites ω ∩ V) ∪ wall V) x y := by
  obtain ⟨z,hz,wz⟩ := to_wall hx wx
  obtain ⟨t,ht,wt⟩ := to_wall hy wy
  exact (wz.trans ((connected d hz ht).mono subset_union_right)).trans (walk_reverse wt)

theorem joined (dom : Domain V) (hx : x ∈ core V ω) (hy : y ∈ core V ω)
    (wx : x ∈ wired (core V ω) (flipColors ω)) (wy : y ∈ wired (core V ω) (flipColors ω)) :
    Walk (openSites (flipColors ω) ∩ V) x y := by
  have zero : 0 ∈ region V Vᶜ ω := by
    rw [full dom]
    exact Walk.refl (show Walk (KiwiLean.R398.Arm.residual V ω) 0 x from hx).1
  have d := region_domain dom disjoint_compl_right zero
  rw [full dom] at d
  exact (connect d hx hy wx wy).mono (union_subset
    (inter_subset_inter Subset.rfl (core_subset _ _)) (fun _ m => colored m))

#print axioms joined

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
