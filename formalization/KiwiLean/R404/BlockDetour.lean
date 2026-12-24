import KiwiLean.R404.BlockBoard
import KiwiLean.R404.Dec23StripCircuitCore

/-! Detours for square crossings when a block is recoloured. If an
open path enters a circuit, splice the first entry to the last exit
along the boundary. A closed circuit forbids the entry altogether. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal Block
open scoped Classical

variable {z : Site} {t : ℕ} (C : AnnularCandidate z t)

private theorem before_inside {x y : Site} {U : Set Site} (hx : x ∉ C.inside)
    (w : Walk U x y) :
    Walk (U ∩ C.insideᶜ) x y ∨
    ∃ b ∈ C.boundary, Walk (U ∩ C.insideᶜ) x b := by
  rcases w.stay_or_first_exit (show x ∈ C.insideᶜ from hx) with path | ⟨b,a,path,e,_,ent⟩
  · exact Or.inl path
  have inside : a ∈ C.inside := not_not.mp ent
  exact Or.inr ⟨b,C.val.adjacent_leave_inside inside (adjacent_symm e) path.target_mem.2,path⟩

private theorem detour {x y : Site} {U V : Set Site} (hx : x ∉ C.inside) (hy : y ∉ C.inside)
    (w : Walk U x y) (same : U ∩ C.insideᶜ ⊆ V)
    (rim : C.boundary ⊆ V ∨ Disjoint C.boundary U) : Walk V x y := by
  rcases before_inside C hx w with path | ⟨b,hb,P⟩
  · exact path.mono same
  rcases before_inside C hy w.symm with path | ⟨a,ha,Q⟩
  · exact path.symm.mono same
  rcases rim with good | bad
  · exact ((P.mono same).trans ((C.val.walk_vertices hb ha).mono good)).trans (Q.symm.mono same)
  exact (Set.disjoint_left.mp bad hb P.target_mem.1).elim

def innerBlock (n : ℕ) (z : Site) (t : ℕ) : Prop :=
  ∀ x ∈ boxAround z t, x ∈ axisRectangle 0 0 n n ∧ 0 < x.1 ∧ x.1 < n

theorem reroute {n : ℕ} (ht : 20 ≤ t) (inner : innerBlock n z t) {ω ν : Config}
    (outside : EqOn ω ν (boxAround z (t/4))ᶜ)
    (rim : C.boundary ⊆ openSites ν ∨ Disjoint C.boundary (openSites ω)) :
    ω ∈ horizontalRect 0 0 n n → ν ∈ horizontalRect 0 0 n n := by
  rintro ⟨l,r,hl,hr,path⟩
  have left : l ∉ C.inside := fun h =>
    (inner l (C.inside_subset_box h)).2.1.ne hl.symm
  have right : r ∉ C.inside := by
    intro h
    have := (inner r (C.inside_subset_box h)).2.2
    omega
  refine ⟨l,r,hl,hr,detour C left right path ?_ ?_⟩
  · rintro i ⟨⟨a,b⟩,out⟩
    have e := outside (show i ∉ boxAround z (t/4) from fun h => out (C.inner_box_inside ht h))
    exact ⟨e.symm.trans a,b⟩
  rcases rim with h|h
  · exact Or.inl (fun _ q => ⟨h q,(inner _ (C.boundary_subset_box q)).1⟩)
  exact Or.inr (h.mono_right inter_subset_left)

#print axioms reroute
end KiwiLean.R404.Triangular.Nolin.Gates
