import KiwiLean.R412.SearchRailSample

/-! # Rejecting invalid projection rows before constructing a ruler
Finite natural and rational comparisons, not hidden reals, determine whether
the input has the endpoint, gap, range, and adjacency properties required by
the LP. A true row recovers the *entire* ruler, including its paired graph and
the forced-zero relation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 20000
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search
open Adaptive
noncomputable section
namespace Physical
open Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

variable {g : Adj X} {xs : List X}

private theorem bind_table {A : Type} {q t u : A → Prop} (ht : ∃ a,q a ∧ t a)
    (get : ∀ a,t a → u a) : ∃ a,q a ∧ u a := by
  obtain ⟨a,ha,h₁⟩ := ht
  exact ⟨a,ha,get a h₁⟩

theorem rails_for (hg : Represents g G) (hx : ∀ x,x ∈ xs) (tag : P.shape.Points (X := X) → P.shape.Palette)
    (hTag : ∀ z,tag z=P.targetTag z) :
    ∃ a : P.run.oriented.Rails, ∀ e,
      ∃ n : P.shape.rowSteps g P.clues D tag e=a.steps e,
        (P.shape.rowRuler g xs P.clues D tag e).decode=some (Ruler.fromIndex n (P.railRead a e)) := by
  obtain ⟨a,hs⟩ := P.observableSites hg hx hTag
  exact ⟨a,fun e => P.trace_agrees (g := g) (xs := xs) (tag := tag) a e hg hTag (hs e).1 (hs e).2⟩

/-- One actual finite graph row recovers every rail datum simultaneously. -/
theorem decoded_rulers (hg : Represents g G) (hx : ∀ x,x ∈ xs) :
    ∃ t, P.shape.colourTable g xs P.clues D = some t ∧
      ∃ a : P.run.oriented.Rails, ∀ e,
        let tag := fun z => (t z).1
        ∃ n : P.shape.rowSteps g P.clues D tag e = a.steps e,
          (P.shape.rowRuler g xs P.clues D tag e).decode =
            some (Ruler.fromIndex n (P.railRead a e)) :=
  bind_table (P.table_exact hg hx) (fun t H => P.rails_for hg hx (fun z => (t z).1) H)

#print axioms decoded_rulers

end Physical
end
end KiwiLean.R412.Routing.Diagram.Search
