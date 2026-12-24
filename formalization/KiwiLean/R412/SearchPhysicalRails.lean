import KiwiLean.R412.SearchCommonScheme
import KiwiLean.R412.SearchPlotBase

/-! The row accepted by the common uniform preprocessing, not just some
geometry depending on an optimum, is the actual forest/atlas input up to
its explicitly recoverable pin, palette, and directed-end names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X] {g : Adj X} {xs : List X}

private theorem samePlotted (o : X) (a : P.run.oriented.Rails) (e : P.shape.Cells) :
    P.railRead a e=((P.plot g xs o a).scheme.ruler e) := rfl

private theorem fromEquality {Z : Type} {d : ℝ} {n m : ℕ} (a : Ruler Z n d)
    (b c : Ruler Z m d) (q : n=m) (u : Option (Ruler Z n d)) (h : b=c)
    (ha : u=some a) (hb : u=some (Ruler.fromIndex q b)) : a=Ruler.fromIndex q c :=
  (Option.some.inj (ha.symm.trans hb)).trans (congrArg (Ruler.fromIndex q) h)

private theorem row_value (w : P.shape.PreparedRow g xs P.clues D) (o : X) (e : P.shape.Cells) :
    (P.shape.rowRuler g xs P.clues D w.tag e).decode=some ((w.scheme o).ruler e) := by
  rw [RulerRow.decode,dite_eq_left (w.ok.2.2 e)]; rfl

/-- Request the rails with exactly the already accepted tag function.
There is no second table, no equality assertion between independently
selected rails, and no transport through the whole prepared input. -/
theorem prepare_physical (hg : Represents g G) (hx : ∀ x,x ∈ xs) (o : X) :
    ∃ (w : P.shape.PreparedRow g xs P.clues D),
      P.shape.prepareRow g xs P.clues D=some w ∧ (∀ z,w.tag z=P.targetTag z) ∧
      ∃ a : P.run.oriented.Rails, ∀ e,
        ∃ n : P.shape.rowSteps g P.clues D w.tag e=a.steps e,
          (w.scheme o).ruler e=Ruler.fromIndex n ((P.plot g xs o a).scheme.ruler e) := by
  obtain ⟨w,hw,htag⟩ := P.prepare_ok hg hx o
  obtain ⟨a,ha⟩ := P.rails_for hg hx w.tag htag
  refine ⟨w,hw,htag,a,fun e => ?_⟩
  obtain ⟨n,h⟩ := ha e
  exact ⟨n,fromEquality _ _ _ n _ (P.samePlotted (g := g) (xs := xs) o a e) (P.row_value w o e) h⟩

#print axioms prepare_physical
end KiwiLean.R412.Routing.Diagram.Search.Physical
