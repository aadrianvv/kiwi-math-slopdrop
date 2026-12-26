import KiwiLean.R404.DriveCollarCut

/-! An interior-to-exterior connection of the second color factors
through the monochrome wall. Its interior arm and exterior arm read
disjoint sites once the component is specified. -/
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

def entrance (V B : Set Site) (ν : Config) (y : Site) :=
  ∃ z ∈ wall B, Walk (openSites ν ∩ (V \ B)) y z

theorem reach_wall (dom : Domain V) (hx : x ∈ core V ω)
    (w : x ∈ wired (core V ω) (flipColors ω)) (hy : y ∈ wall (core V ω)) :
    Walk (openSites (flipColors ω) ∩ V) x y := by
  obtain ⟨z,hz,path⟩ := to_wall hx w
  have zero : 0 ∈ region V Vᶜ ω := by
    rw [full dom]
    exact Walk.refl (show Walk (KiwiLean.R398.Arm.residual V ω) 0 x from hx).1
  have d := region_domain dom disjoint_compl_right zero
  rw [full dom] at d
  exact (path.mono (union_subset (inter_subset_inter Subset.rfl (core_subset _ _))
    (fun _ m => colored m))).trans ((connected d hz hy).mono fun _ m => colored m)

theorem one_inside (dom : Domain V) (hx : x ∈ core V ω) (hy : y ∉ core V ω) :
    Walk (openSites (flipColors ω) ∩ V) x y ↔
      x ∈ wired (core V ω) (flipColors ω) ∧ entrance V (core V ω) (flipColors ω) y := by
  constructor
  · intro w
    have wire := (stays_or_wired hx w).resolve_left fun h => hy h.target_mem.2
    obtain ⟨z,_,path,s,inside,ad⟩ := walk_to_exit (show y ∈ (core V ω)ᶜ from hy)
      (walk_reverse w) (fun h => h hx)
    exact ⟨wire,z,⟨path.target_mem.2,s,not_not.mp inside,adjacent_symm ad⟩,
      path.mono (V:=openSites (flipColors ω) ∩ (V \ core V ω)) fun _ m => ⟨m.1.1,m.1.2,m.2⟩⟩
  rintro ⟨wire,z,hz,path⟩
  exact (reach_wall dom hx wire hz).trans (walk_reverse
    (path.mono (V:=openSites (flipColors ω) ∩ V) fun _ m => ⟨m.1,m.2.1⟩))

theorem entrance_local (same : ∀ x ∈ V, x ∉ B → ω x = ν x) :
    entrance V B (flipColors ω) y ↔ entrance V B (flipColors ν) y := by
  have eq : openSites (flipColors ω) ∩ (V \ B) = openSites (flipColors ν) ∩ (V \ B) := by
    ext x
    by_cases h : x ∈ V \ B
    · simp [openSites,flipColors,h,same x h.1 h.2]
    simp only [mem_inter_iff,h,and_false]
  unfold entrance
  rw [eq]

#print axioms one_inside
#print axioms entrance_local

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
