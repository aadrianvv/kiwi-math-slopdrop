import KiwiLean.R404.DriveWiredProbe

/-! Restricted exterior wiring. Only a selected subset W of
the outside sites is white. Deleting any one legal site preserves
the origin component determined by that wiring. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

def free (V W : Set Site) (ω : Config) :=
  {p | p ∈ V ∧ ∀ x ∈ future V W ω, ¬ adjacent x p}

def region (V W : Set Site) (ω : Config) :=
  {p | Walk (free V W ω) 0 p}

variable {V W : Set Site} {p q x : Site} {ω : Config}

theorem inside (V W : Set Site) (ω : Config) : region V W ω ⊆ V :=
  fun _ h => (Walk.target_mem h).1

theorem untouched (ok : available V W p) : p ∉ free V W ω := by
  obtain ⟨_,x,hx,e⟩ := ok
  exact fun h => h.2 _ (Peel.frontier_subset _ _ _ hx) e

theorem survives_step (ok : available V W p) :
    region V W ω ⊆ region (keep V p) (advance W p (ω p)) ω := by
  intro x hx
  have path : Walk (free V W ω) 0 x := hx
  have lift := path.restrict_of_component (V := keep V p) (fun _ hz =>
    (hz.restrict_of_component (V := V \ {p}) (fun _ ht =>
      ⟨ht.target_mem.1,fun eq => untouched ok (eq ▸ ht.target_mem)⟩)).mono inter_subset_right)
  exact lift.mono (V := free (keep V p) (advance W p (ω p)) ω)
    (fun _ m => ⟨m.2,fun _ h => m.1.2 _ (future_step ok ω h)⟩)

theorem new_edge (mem : q ∈ keep V p) (out : x ∉ keep V p)
    (e : adjacent q x) (col : x ∈ (openSites ω ∩ V) ∪ W) : x ∈ advance W p (ω p) := by
  rcases col with ⟨white,hx⟩|h
  · have eq : x = p := by_contradiction fun ne => out (keep_adjacent mem e hx ne)
    exact Or.inr ⟨eq,eq ▸ white⟩
  exact Or.inl h

theorem adjacent_survives (sep : Disjoint V W) (mem : q ∈ keep V p)
    (e : adjacent x q) (white : x ∈ future V W ω) :
    x ∈ future (keep V p) (advance W p (ω p)) ω := by
  obtain ⟨s,hs,path⟩ := white
  by_cases gone : x ∉ keep V p
  · exact Peel.frontier_subset _ _ _
      (new_edge mem gone (adjacent_symm e) path.target_mem)
  have miss : s ∉ keep V p := fun h => Set.disjoint_left.mp sep (keep_mem h).1 hs
  obtain ⟨y,t,walk,step,col,ht⟩ :=
    ((walk_reverse path).stay_or_first_exit (not_not.mp gone)).resolve_left
      (fun w => miss w.target_mem.2)
  have old := new_edge walk.target_mem.2 ht step col
  have shrink : ((openSites ω ∩ V) ∪ W) ∩ keep V p ⊆
      (openSites ω ∩ keep V p) ∪ advance W p (ω p) := by
    intro z hz
    exact Or.inl ⟨(hz.1.resolve_right (fun h => Set.disjoint_left.mp sep (keep_mem hz.2).1 h)).1,hz.2⟩
  exact ⟨t,old,walk_reverse ((walk.mono shrink).tail step (Or.inr old))⟩

theorem region_step (sep : Disjoint V W) (ok : available V W p) :
    region (keep V p) (advance W p (ω p)) ω = region V W ω := by
  apply Subset.antisymm _ (survives_step ok)
  intro x hx
  have path : Walk (free (keep V p) (advance W p (ω p)) ω) 0 x := hx
  exact path.mono (V := free V W ω) (fun _ m =>
    ⟨(keep_mem m.1).1,fun _ h e => m.2 _ (adjacent_survives sep m.1 e h) e⟩)

#print axioms region_step

end Shadow

end
end KiwiLean.R404.Triangular.Drive
