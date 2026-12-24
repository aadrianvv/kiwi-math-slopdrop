import KiwiLean.R418.CanonicalCategoricity
import KiwiLean.R418.ModelPatternTransfer
import KiwiLean.R418.QuotientTrichotomy

/-! Put the genuinely outstanding external theorem in its natural first-order setting, with
all the canonical-model prerequisites and finite-pattern transfers supplied independently.
It is not a Lean axiom. Neither its premise nor its conclusion refers to growth rates. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u

/-- The order table is allowed in arbitrary models of the theory, not necessarily in a
single original countable structure. The cut tuple includes finitely many parameters if used. -/
def TheoryHasSingletonOrder (L : Language.{0,u}) (T : L.Theory) {k : ℕ}
    (ψ : L.Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)) : Prop :=
  ∀ n : ℕ, ∃ (N : T.ModelType.{0,u,u}) (s : Fin n→N) (c : Fin n→Fin k→N),
    ∀i j,ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (c i) (fun _=>s j))) ↔ j < i

/-- Arbitrarily large true and false cells in a single fixed formula, in any models of T. -/
def TheoryHasUnaryCellCoding (L : Language.{0,u}) (T : L.Theory) {p a b : ℕ}
    (ψ : L.Formula (GridVariables p a b)) : Prop :=
  ∀ m : ℕ, ∃ (N : T.ModelType.{0,u,u}) (t : Fin p→N) (A : Fin m→Fin a→N) (B : Fin m→Fin b→N)
    (C : Fin m×Fin m→N),∀i j z,ψ.Realize (gridTuple t (A i) (B j) (C z)) ↔ z=(i,j)

/-- The mathematical structural theorem still needed. This is a traditional non-growth
consequence of the Bodor hereditary-cellularity theorem, the Baldwin–Shelah/Laskowski
coding theorem and the unary-object criterion for ordinary stability. It is not a name
for a Cameron convergence or numerical-series hypothesis, and it is not asserted here. -/
def FirstOrderCellularTrichotomy : Prop :=
  ∀ (L : Language.{0,u}) [L.IsRelational] [Countable L.Symbols] (β : Type u)
    [L.Structure β] [Countable β] [Infinite β] (Q : Subgroup (_root_.Equiv.Perm β)),
    (Cardinal.aleph0.{u}).Categorical (L.completeTheory β) →
    (∀g : _root_.Equiv.Perm β, g∈Q ↔ ∃ e : β ≃[L] β,e.toEquiv=g) →
    CellularGenerated Q ∨
    (∃(k : ℕ)(ψ:L.Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),TheoryHasSingletonOrder L (L.completeTheory β) ψ) ∨
    (∃(p a b : ℕ)(ψ:L.Formula (GridVariables p a b)),TheoryHasUnaryCellCoding L (L.completeTheory β) ψ)

/-- Every qualification of the independent first-order statement is checked for the actual
closed oligomorphic group; both finite obstruction alternatives are transferred back from
arbitrary elementary models before the orbit estimates ever use them. -/
theorem action_trichotomy_of_first_order (outside : FirstOrderCellularTrichotomy.{u}) : CountableStructureTrichotomy.{u} := by
  intro β count inf Q closed oligo
  let L := actionLanguage Q
  let : L.IsRelational := fun _=>inferInstanceAs (IsEmpty Empty)
  let : ∀n,Finite (L.Relations n) := fun n=>finite_assignment_orbits Q (Fin n) (oligo _)
  let : Countable L.Symbols := by
    change Countable ((Σ n : ℕ,Empty) ⊕ (Σ n : ℕ,L.Relations n)); infer_instance
  have auto (g : _root_.Equiv.Perm β) : g∈Q ↔ ∃e:β ≃[L] β,e.toEquiv=g := by
    simpa only [closed] using closure_iff_canonical_automorphism Q g
  rcases outside L β Q (canonical_countable_categoricity Q oligo) auto with yes|⟨k,ψ,half⟩|⟨p,a,b,ψ,grids⟩
  · exact Or.inl yes
  · refine Or.inr (Or.inl ⟨k,ψ,?_⟩)
    intro n
    obtain ⟨N,s,c,h⟩ := half n
    obtain ⟨s',c',h'⟩ := singleton_cut_pattern_in_original Q oligo N ψ s c h
    exact ⟨s',fun i=>⟨c' i,h' i⟩⟩
  · refine Or.inr (Or.inr ⟨p,a,b,ψ,?_⟩)
    intro m
    obtain ⟨N,t,A,B,C,h⟩ := grids m
    exact formula_grid_in_original Q oligo N ψ t A B C h

#print axioms action_trichotomy_of_first_order
end KiwiLean.R418
