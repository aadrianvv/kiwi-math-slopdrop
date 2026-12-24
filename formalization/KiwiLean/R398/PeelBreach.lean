import KiwiLean.R398.PeelRetention

/-!
# A literal fresh white path is needed for additional chart loss

A revealed tile either abuts the existing white frontier or abuts a
white path of newly read tiles from it. Avoiding that fresh event
protects the entire connected chart image, even across arbitrary
discarded side components.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Cardy Metric
open scoped Topology
noncomputable section

def future (V W : Set Site) (ω : Config) : Set Site :=
  {x | ∃ y ∈ W, Walk ((openSites ω ∩ V) ∪ W) y x}

def breach (G : Set ℂ) (V W : Set Site) : Set Config :=
  {ω | ∃ p ∈ V, ¬Disjoint G (tile p) ∧ ∃ x ∈ future V W ω, adjacent x p}

theorem fresh_breach {G : Set ℂ} {V W : Set Site} {ω ν : Config}
    (same : ∀ x ∈ V, ω x = ν x) : ω ∈ breach G V W ↔ ν ∈ breach G V W := by
  have eq : openSites ω ∩ V = openSites ν ∩ V := by
    ext x
    exact ⟨fun h => ⟨(same x h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(same x h.2).trans h.1,h.2⟩⟩
  simp only [breach,future,mem_ofPred,eq]

theorem measurable_breach (G : Set ℂ) {V : Set Site} (fin : V.Finite) (W : Set Site) :
    MeasurableSet (breach G V W) := by
  classical
  let f := fun ω => decide (ω ∈ breach G V W)
  have m : Measurable f := by
    apply finite_local_measurable fin
    intro ω ν he
    simp only [f,fresh_breach he]
  have pull : breach G V W = f ⁻¹' {true} := by ext ω;simp [f]
  rw [pull]
  exact (measurableSet_singleton true).preimage m

theorem frontier_subset (V W : Set Site) (ω : Config) : W ⊆ future V W ω :=
  fun x hx => ⟨x,hx,Walk.refl (Or.inr hx)⟩

theorem future_step {V W : Set Site} {p : Site} (ok : available V W p) (ω : Config) :
    future (keep V p) (advance W p (ω p)) ω ⊆ future V W ω := by
  have s : advance W p (ω p) ⊆ future V W ω := by
    intro x h
    rcases h with old|⟨rfl,col⟩
    · exact frontier_subset V W ω old
    · obtain ⟨mem,y,hy,e⟩ := ok
      exact ⟨y,hy,(Walk.refl (Or.inr hy)).tail e (Or.inl ⟨col,mem⟩)⟩
  have sub : (openSites ω ∩ keep V p) ∪ advance W p (ω p) ⊆ (openSites ω ∩ V) ∪ W := by
    intro x h
    rcases h with h|h
    · exact Or.inl ⟨h.1,(keep_mem h.2).1⟩
    · obtain ⟨y,_,path⟩ := s h
      exact path.target_mem
  rintro x ⟨y,hy,w⟩
  obtain ⟨z,hz,path⟩ := s hy
  exact ⟨z,hz,path.trans (w.mono sub)⟩

theorem Strategy.protected_set {G : Set ℂ} (connected : IsPreconnected G) (origin : 0 ∈ G)
    {V W : Set Site} (S : Strategy V W) (fin : V.Finite) (zero : (0:Site) ∈ V)
    (inside : G ⊆ tileRegion V) {ω : Config} (safe : ω ∉ breach G V W) :
    G ⊆ tileRegion (S.result ω) := by
  induction S with
  | done => exact inside
  | @ask V W p ok rest ih =>
    have off : Disjoint G (tile p) := by
      obtain ⟨mem,x,hx,e⟩ := ok
      exact by_contra fun no => safe ⟨p,mem,no,x,frontier_subset V W ω hx,e⟩
    have ne : (0:Site) ≠ p := fun eq => Set.disjoint_left.mp off origin (eq ▸ origin_tile)
    apply ih (ω p) (fin.subset (reduces ok).1) (Walk.refl ⟨zero,ne⟩)
      (protected_delete fin zero connected origin inside off)
    rintro ⟨q,hq,bad,x,hx,e⟩
    exact safe ⟨q,(keep_mem hq).1,bad,x,future_step ok ω hx,e⟩

theorem Valid.protected_set {U V W : Set Site} {ω : Config} (h : Valid U ω V W)
    (fin : U.Finite) (zero : (0:Site) ∈ V)
    {G : Set ℂ} (connected : IsPreconnected G) (origin : 0 ∈ G) (inside : G ⊆ tileRegion V)
    (safe : ω ∉ breach G V W) : G ⊆ tileRegion (core U ω) := by
  have vf := fin.subset h.inside
  obtain ⟨S⟩ := Strategy.exists_strategy (W := W) vf
  rw [← S.correct h]
  exact S.protected_set connected origin vf zero inside safe

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
