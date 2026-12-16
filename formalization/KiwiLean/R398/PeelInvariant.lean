import KiwiLean.R398.CardyScanPower

/-!
# White-frontier exploration computes the actual wired core

A legal step chooses any tile incident to the revealed white frontier.
Delete it, retain the origin component, and record a white tile only
if the newly sampled bit is open. The invariant includes all boundary
neighbors, even when whole components were discarded without queries.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Cardy
open scoped Topology
noncomputable section

def available (V W : Set Site) (p : Site) := p ∈ V ∧ ∃ x ∈ W, adjacent x p

def advance (W : Set Site) (p : Site) (c : Bool) :=
  W ∪ {x | x = p ∧ c = true}

def finished (V W : Set Site) : Prop := ∀ p : Site, ¬ available V W p

structure Valid (U : Set Site) (ω : Config) (V W : Set Site) : Prop where
  inside : V ⊆ U
  paths : ∀ x ∈ V, Walk V 0 x
  white : W ⊆ wired U ω
  separate : Disjoint V W
  remains : core U ω ⊆ V
  edge : ∀ x ∈ V, ∀ y ∉ V, adjacent x y → y ∈ W ∨ y ∈ U ∧ ω y = false

theorem valid_initial {U : Set Site} (dom : Domain U) (ω : Config) : Valid U ω U Uᶜ := by
  refine ⟨Subset.rfl,dom.2.2.1,fun _ out => wired_outside out ω,disjoint_compl_right,
    core_subset U ω,?_⟩
  exact fun _ _ _ out _ => Or.inl out

theorem keep_paths {V : Set Site} {p x : Site} (h : x ∈ keep V p) :
    Walk (keep V p) 0 x := by
  have w : Walk (V \ {p}) 0 x := h
  exact (w.restrict_of_component (V := keep V p) (fun _ hx => hx)).mono inter_subset_right

namespace Valid

variable {U V W : Set Site} {ω : Config} {p : Site} (h : Valid U ω V W)
include h

theorem update (ok : available V W p) : Valid U ω (keep V p) (advance W p (ω p)) := by
  obtain ⟨mem,y,hy,adj⟩ := ok
  have wiredY := h.white hy
  have blocked : p ∉ Arm.residual U ω := fun r => r.2 y (adjacent_symm adj) wiredY
  refine ⟨fun _ a => h.inside (keep_mem a).1,fun _ hx => keep_paths hx,?_,?_,?_,?_⟩
  · intro x hx
    rcases hx with old|⟨rfl,white⟩
    · exact h.white old
    · exact wired_step wiredY adj white
  · apply Set.disjoint_left.mpr
    intro x hx col
    rcases col with old|⟨eq,_⟩
    · exact Set.disjoint_left.mp h.separate (keep_mem hx).1 old
    · exact (keep_mem hx).2 eq
  · intro x hx
    have path : Walk (Arm.residual U ω) 0 x := hx
    exact (path.restrict_of_component (V := V \ {p}) (by
      intro z a
      exact ⟨h.remains a,fun eq => blocked (eq ▸ a.target_mem)⟩)).mono inter_subset_right
  · intro x hx z out e
    by_cases eq : z = p
    · subst z
      cases ω p
      · exact Or.inr ⟨h.inside mem,rfl⟩
      · exact Or.inl (Or.inr ⟨rfl,rfl⟩)
    · have off : z ∉ V := fun hz => out (keep_adjacent hx e hz eq)
      exact (h.edge x (keep_mem hx).1 z off e).imp_left Or.inl

theorem avoids (endstep : finished V W) {x : Site} (mem : x ∈ V)
    {y : Site} (out : y ∉ V) (adj : adjacent x y) :
    y ∉ openSites ω ∪ Uᶜ := by
  have no : y ∉ W := fun hy => endstep x ⟨mem,y,hy,adjacent_symm adj⟩
  obtain ⟨inU,black⟩ := (h.edge x mem y out adj).resolve_left no
  rintro (col|off)
  · exact Bool.false_ne_true (black.symm.trans col)
  · exact off inU

theorem not_wired (endstep : finished V W) {x : Site} (mem : x ∈ V) :
    x ∉ wired U ω := by
  rintro ⟨y,out,path⟩
  have off : y ∉ V := fun hy => out (h.inside hy)
  have go : Walk (openSites ω ∪ Uᶜ) x y := walk_reverse path
  have within : ∀ t, Walk (openSites ω ∪ Uᶜ) x t → t ∈ V := by
    intro t w
    obtain ⟨_,q⟩ := w
    induction q with
    | refl => exact mem
    | @tail a b _ step ih =>
      exact by_contra fun outside => h.avoids endstep ih outside step.1 step.2
  exact off (within y go)

theorem exact_core (endstep : finished V W) : V = core U ω := by
  apply Subset.antisymm _ h.remains
  have sub : V ⊆ Arm.residual U ω := by
    intro x hx
    refine ⟨h.not_wired endstep hx,?_⟩
    intro y e
    by_cases hy : y ∈ V
    · exact h.not_wired endstep hy
    · rintro ⟨z,_,path⟩
      exact h.avoids endstep hx hy e path.target_mem
  exact fun x hx => (h.paths x hx).mono sub

end Valid

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
