import KiwiLean.R404.DriveArcCore

/-! A fresh continuation from the restricted frontier can be
priced by the original half-ring estimate in the current chart. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

variable {V W : Set Site} {ω : Config}

theorem finished_region (sep : Disjoint V W) (done : finished V W)
    (conn : ∀ x ∈ V, Walk V 0 x) : region V W ω = V := by
  apply Subset.antisymm (inside _ _ _)
  have eq : V ⊆ free V W ω := by
    intro x hx
    refine ⟨hx,?_⟩
    rintro y ⟨s,hs,path⟩ ad
    by_cases inY : y ∈ V
    · have off : s ∉ V := fun h => Set.disjoint_left.mp sep h hs
      obtain ⟨a,b,w,step,col,out⟩ := ((walk_reverse path).stay_or_first_exit inY).resolve_left
        (fun h => off h.target_mem.2)
      exact done a ⟨w.target_mem.2,b,col.resolve_left (fun h => out h.2),adjacent_symm step⟩
    exact done x ⟨hx,y,path.target_mem.resolve_left (fun h => inY h.2),ad⟩
  exact fun x hx => (conn x hx).mono eq

theorem separate_step (sep : Disjoint V W) (p : Site) (c : Bool) :
    Disjoint (keep V p) (advance W p c) := by
  apply Set.disjoint_left.mpr
  intro x hx mem
  rcases mem with h|h
  · exact Set.disjoint_left.mp sep (keep_mem hx).1 h
  exact (keep_mem hx).2 h.1

theorem computes (S : Strategy V W) (sep : Disjoint V W)
    (conn : ∀ x ∈ V, Walk V 0 x) : S.result ω = region V W ω := by
  induction S with
  | done e => exact (finished_region sep e conn).symm
  | ask p ok rest ih =>
    exact (ih (ω p) (separate_step sep p _) (fun _ hx => keep_paths hx)).trans (region_step sep ok)

theorem protect (dom : Domain V) (sep : Disjoint V W) {G : Set ℂ}
    (c : IsPreconnected G) (z : 0 ∈ G) (sub : G ⊆ tileRegion V)
    (safe : ω ∉ breach G V W) : G ⊆ tileRegion (region V W ω) := by
  obtain ⟨S⟩ := Strategy.exists_strategy (W:=W) dom.1
  rw [← computes S sep dom.2.2.1]
  exact S.protected_set c z dom.1 dom.2.1 sub safe

theorem contains_core (sep : Disjoint V W) (ω : Config) : core V ω ⊆ region V W ω := by
  have sub : future V W ω ⊆ wired V ω := by
    rintro x ⟨s,hs,path⟩
    have away : W ⊆ Vᶜ := fun _ h h' => Set.disjoint_left.mp sep h' h
    exact ⟨s,away hs,path.mono (union_subset_union inter_subset_left away)⟩
  intro x hx
  have path : Walk (KiwiLean.R398.Arm.residual V ω) 0 x := hx
  exact path.mono (V:=free V W ω) (fun y hy =>
    ⟨by_contradiction fun h => hy.1 (wired_outside h ω),fun _ h e => hy.2 _ (adjacent_symm e) (sub h)⟩)

#print axioms protect
#print axioms contains_core

end Shadow

end
end KiwiLean.R404.Triangular.Drive
