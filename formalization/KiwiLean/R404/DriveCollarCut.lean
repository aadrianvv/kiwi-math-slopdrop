import KiwiLean.R404.DriveCollarGate

/-! Exact path decomposition at the exterior boundary of a retained
component. Paths of the first color cannot escape. Paths of the other
color can use a single common wired exterior. -/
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

theorem sealed (hx : x ∈ core V ω) :
    Walk (openSites ω ∩ V) x y ↔ Walk (openSites ω ∩ core V ω) x y := by
  refine ⟨fun w => ?_,fun w => w.mono (inter_subset_inter Subset.rfl (core_subset _ _))⟩
  rcases w.stay_or_first_exit hx with h|⟨u,v,path,adj,mem,out⟩
  · exact h.mono (V:=openSites ω ∩ core V ω) (fun _ m => ⟨m.1.1,m.2⟩)
  have no := (colored (V:=V) (ω:=ω) (x:=v) ⟨out,u,path.target_mem.2,adj⟩).1
  change (!ω v) = true at no
  exact False.elim (by simp [show ω v = true from mem.1] at no)

theorem stays_or_wired (hx : x ∈ B) (w : Walk (openSites ν ∩ V) x y) :
    Walk (openSites ν ∩ B) x y ∨ x ∈ wired B ν := by
  rcases w.stay_or_first_exit hx with h|⟨u,v,path,adj,_,out⟩
  · exact Or.inl (h.mono (V:=openSites ν ∩ B) (fun _ m => ⟨m.1.1,m.2⟩))
  exact Or.inr ⟨v,out,walk_reverse ((path.mono (V:=openSites ν ∪ Bᶜ)
    (fun _ m => Or.inl m.1.1)).tail adj (Or.inr out))⟩

theorem two_inside (dom : Domain V) (hx : x ∈ core V ω) (hy : y ∈ core V ω) :
    Walk (openSites (flipColors ω) ∩ V) x y ↔
      Walk (openSites (flipColors ω) ∩ core V ω) x y ∨
      x ∈ wired (core V ω) (flipColors ω) ∧ y ∈ wired (core V ω) (flipColors ω) := by
  constructor
  · intro w
    rcases stays_or_wired hx w with path|u
    · exact Or.inl path
    rcases stays_or_wired hy (walk_reverse w) with path|v
    · exact Or.inl (walk_reverse path)
    exact Or.inr ⟨u,v⟩
  rintro (w|⟨u,v⟩)
  · exact w.mono (inter_subset_inter Subset.rfl (core_subset _ _))
  exact joined dom hx hy u v

theorem double_layer (hx : x ∈ core (core V ω) (flipColors ω)) :
    Walk (openSites (flipColors ω) ∩ V) x y ↔
      Walk (openSites (flipColors ω) ∩ core (core V ω) (flipColors ω)) x y := by
  rw [← sealed hx]
  exact ⟨fun w => (stays_or_wired (core_subset _ _ hx) w).resolve_right (Walk.target_mem hx).1,
    fun w => w.mono (inter_subset_inter Subset.rfl (core_subset _ _))⟩

#print axioms sealed
#print axioms two_inside
#print axioms double_layer

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
