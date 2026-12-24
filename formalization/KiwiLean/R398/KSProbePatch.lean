import KiwiLean.R398.KSPartner

/-!
# Probes confined to a deterministic patch

Use the connected component of the start inside the allowed patch.
The defining routes to its vertices stay in that same component.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped Classical
noncomputable section

variable {X E : Type*}

inductive PatchLink (g : HalfGraph X E) (S : Set X) : X → X → Prop where
  | refl {x : X} : x ∈ S → PatchLink g S x x
  | cons {x y z : X} {e : E} :
      x ∈ S → g.Joins e x y → PatchLink g S y z → PatchLink g S x z

namespace PatchLink

variable {g : HalfGraph X E} {S : Set X} {x y z : X} {e : E}

theorem source (p : PatchLink g S x y) : x ∈ S := by cases p <;> assumption

theorem target (p : PatchLink g S x y) : y ∈ S := by induction p <;> assumption

theorem single (left : x ∈ S) (edge : g.Joins e x y) (right : y ∈ S) : PatchLink g S x y :=
  cons left edge (refl right)

theorem trans (p : PatchLink g S x y) (q : PatchLink g S y z) : PatchLink g S x z := by
  induction p with
  | refl => exact q
  | cons left edge tail ih => exact cons left edge (ih q)

theorem symm (p : PatchLink g S x y) : PatchLink g S y x := by
  induction p with
  | refl mem => exact refl mem
  | cons left edge tail ih => exact ih.trans (single tail.source (g.joins_symm edge) left)

theorem reaches (p : PatchLink g S x y) :
    ∃ es : List E, Route g x y es ∧ ∀ e ∈ es, PatchLink g S x (g.left e) ∧
      PatchLink g S x (g.right e) := by
  induction p with
  | refl mem => exact ⟨[],Route.nil _,by simp⟩
  | @cons a b c e left edge tail ih =>
    obtain ⟨es,r,h⟩ := ih
    refine ⟨e::es,Route.cons edge r,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|sub
    · have step := single left edge tail.source
      rcases edge with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r]
        exact ⟨refl left,step⟩
      · rw [l,r]
        exact ⟨step,refl left⟩
    exact ⟨cons left edge (h _ sub).1,cons left edge (h _ sub).2⟩

theorem probe (p : PatchLink g S x y) : ∃ P : Probe g x y, P.sites ⊆ S := by
  obtain ⟨es,r,inside⟩ := p.reaches
  refine ⟨⟨{t | PatchLink g S x t},es,r,refl p.source,p,inside,?_⟩,fun _ h => target h⟩
  exact fun _ h => reaches h

end PatchLink
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
