import KiwiLean.R404.DriveArcProtect

/-! The retained component can be refreshed without changing any
previously exposed contacts from smaller portions of the wiring. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

theorem region_domain (dom : Domain V) (sep : Disjoint V W) (zero : 0 ∈ region V W ω) :
    Domain (region V W ω) := by
  obtain ⟨S⟩ := Strategy.exists_strategy (W:=W) dom.1
  induction S with
  | done e => rw [finished_region sep e dom.2.2.1];exact dom
  | ask p ok rest ih =>
    rw [← region_step sep ok] at zero ⊢
    obtain ⟨mem,y,hy,ad⟩ := ok
    have ne := (keep_mem (inside _ _ _ zero)).2
    exact ih (ω p) (kept_domain dom mem ne
      ⟨y,fun h => Set.disjoint_left.mp sep h hy,adjacent_symm ad⟩)
        (separate_step sep p _) zero

theorem future_stable (sub : B ⊆ W)
    (same : ∀ x ∈ V, x ∉ free V W ω → ω x = ν x) :
    future V B ω = future V B ν := by
  have large : future V B ω ⊆ future V W ω := by
    rintro x ⟨s,hs,path⟩
    exact ⟨s,sub hs,path.mono (union_subset_union Subset.rfl sub)⟩
  have move (α β : Config) (agree : ∀ x ∈ V, x ∉ free V W ω → α x = β x)
      (one : ω = α ∨ ω = β) : future V B α ⊆ future V B β := by
    rintro x ⟨s,hs,_,path⟩
    induction path with
    | refl => exact frontier_subset V B β hs
    | @tail x y before e ih =>
      have old : x ∈ future V B ω := by
        rcases one with rfl|rfl
        · exact ⟨s,hs,Or.inr hs,before⟩
        exact ih
      obtain ⟨z,hz,w⟩ := ih
      refine ⟨z,hz,w.tail e.1 ?_⟩
      rcases e.2 with ⟨col,mem⟩|mem
      · have diff : y ∉ free V W ω := fun h => h.2 _ (large old) e.1
        exact Or.inl ⟨(agree _ mem diff).symm.trans col,mem⟩
      exact Or.inr mem
  exact Subset.antisymm (move ω ν same (Or.inl rfl))
    (move ν ω (fun _ m h => (same _ m h).symm) (Or.inr rfl))

theorem region_stable (sub : B ⊆ W) (same : ∀ x ∈ V, x ∉ region V W ω → ω x = ν x) :
    region V B ω = region V B ν := by
  have eq := future_stable sub (ν:=ν) (ω:=ω) (V:=V)
    (fun x mem h => same x mem fun w => h (Walk.target_mem w))
  unfold region free
  rw [eq]

theorem region_fresh (V W B : Set Site) : Fresh {ω | region V W ω = B} B := by
  have transfer {ω ν : Config} (same : ∀ x ∉ B, ω x = ν x) (eq : region V W ω = B) :
      region V W ν = B :=
    (region_stable (W:=W) Subset.rfl (ω:=ω) (ν:=ν) (V:=V)
      fun x _ h => same x (eq ▸ h)).symm.trans eq
  intro ω ν he
  exact ⟨transfer he,transfer fun _ h => (he _ h).symm⟩

#print axioms region_domain
#print axioms region_stable
#print axioms region_fresh

end Shadow

end
end KiwiLean.R404.Triangular.Drive
