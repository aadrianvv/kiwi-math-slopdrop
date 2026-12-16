import KiwiLean.R398.ArmRefresh
import KiwiLean.R398.WiredWeight

/-!
# A common wired circuit survives an arbitrary interior refresh

Take a path to the circuit from outside the domain. If it visits the
interior, the last site before its first entry is already on the
circuit. Hence neither exterior connection uses any refreshed bits.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set
noncomputable section

theorem WiredCircuit.refresh_inside {C : LatticeCycle} {U A : Set Site} {ω : Config}
    (c : WiredCircuit C U ω) (sub : A ⊆ C.inside 0) (ξ : Config) :
    WiredCircuit C U (refresh A ω ξ) := by
  obtain ⟨sur,subU,white,v,hv,y,out,w⟩ := c
  have stay (t : Site) (ht : t ∉ C.inside 0) : refresh A ω ξ t = ω t :=
    refresh_out (fun h => ht (sub h)) ω ξ
  refine ⟨sur,subU,fun z hz => (stay z (fun h =>
    disjoint_left.mp (C.inside_disjoint_vertices 0) h hz)).trans (white hz),?_⟩
  have stop (t : Site) (walk : Walk (openSites ω ∪ Uᶜ) y t) :
      (∃ x ∈ C.vertices, x ∈ wired U (refresh A ω ξ)) ∨
      (t ∉ C.inside 0 ∧ t ∈ wired U (refresh A ω ξ)) := by
    obtain ⟨_,p⟩ := walk
    induction p with
    | refl => exact Or.inr ⟨fun h => out (subU h),wired_outside out _⟩
    | @tail a b _ e ih =>
      rcases ih with ok|⟨ha,wa⟩
      · exact Or.inl ok
      by_cases hb : b ∈ C.inside 0
      · exact Or.inl ⟨a,C.adjacent_leave_inside hb (adjacent_symm e.1) ha,wa⟩
      refine Or.inr ⟨hb,?_⟩
      rcases e.2 with openB|outB
      · exact wired_step wa e.1 ((stay b hb).trans openB)
      · exact wired_outside outB _
  rcases stop v w with ok|⟨_,wv⟩
  · exact ok
  · exact ⟨v,hv,wv⟩

def SharedCircuit (A U V : Set Site) (ω ν : Config) : Prop :=
  ∃ C : LatticeCycle, A ⊆ C.inside 0 ∧ WiredCircuit C U ω ∧ WiredCircuit C V ν ∧
    ∀ x ∈ C.inside 0, x ∉ A → ω x = ν x

theorem SharedCircuit.agree {A U V : Set Site} {ω ν : Config} (h : SharedCircuit A U V ω ν)
    (ξ : Config) : Agreement U V (refresh A ω ξ) (refresh A ν ξ) := by
  obtain ⟨C,sub,w,z,same⟩ := h
  refine common_circuit (w.refresh_inside sub ξ) (z.refresh_inside sub ξ) ?_
  intro x hx
  by_cases a : x ∈ A
  · rw [refresh_in a,refresh_in a]
  · rw [refresh_out a,refresh_out a,same _ hx a]

theorem refreshed_short_arm {r : ℝ} (rp : 0 < r) {U : Set Site} (sub : disk (r+1) ⊆ U)
    {ω ξ : Config} (arm : BoundaryArm U (refresh (disk (r+1)) ω ξ)) : EuclideanArm r ξ :=
  (euclideanArm_agrees_on_finite_disk rp (ω := refresh (disk (r+1)) ω ξ) (ω' := ξ)
    (fun s hs => refresh_in (show s ∈ disk (r+1) from hs.le) ω ξ)).mp
      (boundary_subset_disk sub arm)

end
end KiwiLean.R398.Arm
