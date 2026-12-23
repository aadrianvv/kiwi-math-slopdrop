import KiwiLean.R412.SearchTurnedRulers

/-! # A single fixed-host insertion library, chosen before seeing the input
Index all topology installs by the released finite shape catalogue alone,
not by the optimum interpolation, input graph or tape. Missing or impossible
shapes may carry no entry. Actual shapes are known to be present because
Drawn.oriented gives an honest incidence embedding of all their used tiles.
The maximum number of vertex symbols/incident positions is a constant of H.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
open Finset
variable {X V₀ E₀ : Type} {h : ℕ}

def Shape.skeleton (b : Shape h) : Diagram b.Nodes b.Cells := ⟨b.ruledFrom,b.ruledTo⟩

structure Placement (H₀ : Diagram V₀ E₀) (b : Shape h) where
  Y : Type
  [finite : Fintype Y]
  split : H₀.Split Y
  flip : split.Gap → Bool
  install : b.skeleton.IncidenceEmbedding (split.diagram.turn flip)

attribute [instance] Placement.finite

/-- All choices can be hardwired for H. This does not propose a uniform
procedure with H supplied as an instance input. -/
def placementBook (H₀ : Diagram V₀ E₀) (b : Shape h) : Option (Placement H₀ b) :=
  if hp : Nonempty (Placement H₀ b) then some hp.some else none

def Placement.entries (H₀ : Diagram V₀ E₀) (b : Shape h) [Fintype V₀] [Fintype E₀]
    (p : Placement H₀ b) :=
  Fintype.card p.Y + Fintype.card p.split.Gap + Fintype.card V₀ + Fintype.card E₀ +
    Fintype.card b.Nodes + Fintype.card b.Cells + ∑ e, (p.split.inner e).length

def bookSize (H₀ : Diagram V₀ E₀) [Fintype V₀] [Fintype E₀] (h : ℕ) :=
  Finset.univ.sup fun b : Shape h => ((placementBook H₀ b).map (Placement.entries H₀ b)).getD 0

theorem book_bounded (H₀ : Diagram V₀ E₀) [Fintype V₀] [Fintype E₀] (b : Shape h) {p}
    (hp : placementBook H₀ b = some p) : Placement.entries H₀ b p ≤ bookSize H₀ h := by
  unfold bookSize
  calc
    _ = ((placementBook H₀ b).map (Placement.entries H₀ b)).getD 0 := by rw [hp]; rfl
    _ ≤ _ := Finset.le_sup (f := fun z : Shape h =>
      ((placementBook H₀ z).map (Placement.entries H₀ z)).getD 0) (Finset.mem_univ b)

namespace Physical
variable {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D : ℕ} (P : Physical H₀ G D h)

theorem skeleton_exact : P.shape.skeleton = P.board.turn P.board.turnAtLeaf := by
  exact congrArg₂ Diagram.mk (funext fun e => (P.orientedEnds e).1)
    (funext fun e => (P.orientedEnds e).2)

theorem placement_present [Fintype E₀] :
    ∃ p, placementBook H₀ P.shape = some p := by
  obtain ⟨Y,hY,U,flip,⟨a⟩⟩ := P.drawn.oriented P.w P.short
  let hA : Nonempty (Placement H₀ P.shape) :=
    ⟨{ Y := Y, finite := hY, split := U, flip := flip,
       install := by rw [P.skeleton_exact]; exact a }⟩
  exact ⟨hA.some,by simp [placementBook,hA]⟩

theorem fixed_install [Fintype V₀] [Fintype E₀] :
    ∃ p, placementBook H₀ P.shape = some p ∧ Placement.entries H₀ P.shape p ≤ bookSize H₀ h := by
  obtain ⟨p,hp⟩ := P.placement_present
  exact ⟨p,hp,book_bounded _ _ hp⟩

#print axioms placement_present
#print axioms fixed_install
end Physical
end KiwiLean.R412.Routing.Diagram.Search
