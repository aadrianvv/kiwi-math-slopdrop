import KiwiLean.R412.SearchRowSchema
import KiwiLean.R412.SearchRawRuler

/-! # One common pre-LP scheme generator, independent of any optimum
The program first makes the tag table, then rejects invalid graphs, axis
tables, or atlas/plan checks. On success every source-dependent field of the
abstract Scheme is read from the same raw guessed data. The real-valued
Scheme view below is for semantics; the stored numerical tests use rationals.
The final equality of emitted LP arrays and picked/winning code is separate.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 850000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Physical
open Adaptive Stretch.Cone.Run Spread
variable {X V₀ E₀ : Type} {H₀ : Diagram V₀ E₀} {G : SimpleGraph X} {D h : ℕ}
  (P : Physical H₀ G D h) [Fintype X] [DecidableEq X]

/-- Every actual physical row survives the common constructor on bare
data, and the recovered tag is the actual physical tag in canonical names. -/
theorem prepare_ok {g : Adj X} (hg : Represents g G) {xs : List X} (hx : ∀ x, x ∈ xs) (_o : X) :
    ∃ w, P.shape.prepareRow g xs P.clues D = some w ∧ ∀ z, w.tag z = P.targetTag z := by
  obtain ⟨t,ht,tag⟩ := P.table_exact hg hx
  obtain ⟨t',ht',a,ha⟩ := P.decoded_rulers hg hx
  have he := Option.some.inj (ht'.symm.trans ht)
  subst t'
  have gr : Shape.graphChecks (P.shape.augmented g P.clues) := by
    have rr := P.represents_augmented hg
    refine ⟨fun x y h => (rr y x).mpr ((rr x y).mp h).symm,fun x => ?_⟩
    cases hh : P.shape.augmented g P.clues x x
    · rfl
    exact (((Hair.graph G P.run.owner).loopless.irrefl x) ((rr x x).mp hh)).elim
  have ok : P.shape.rowChecks g xs P.clues D (fun z => (t z).1) := by
    refine ⟨gr,P.checks_exact tag,fun e => ?_⟩
    obtain ⟨_,hd⟩ := ha e
    by_contra hn
    simp [RulerRow.decode,hn] at hd
  refine ⟨⟨t,ok⟩,?_,tag⟩
  simp [Shape.prepareRow,ht,ok]

#print axioms prepare_ok
end KiwiLean.R412.Routing.Diagram.Search.Physical
