import KiwiLean.R418.ModelPatternTransfer
import KiwiLean.R418.FirstOrderTrichotomy

/-! Absence of the full order property uses this convention, allowing *tuples on both
sides*. A separate model of the original complete theory is allowed for each finite order
table. The entire table transfers simultaneously, not merely its individual true entries. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u

/-- The order property of a fixed arbitrary-arity formula in the complete theory. -/
def TheoryHasTupleOrder (L : Language.{0,u}) (T:L.Theory) {k w:ℕ}
    (ψ:L.Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) : Prop :=
  ∀ n : ℕ, ∃ (M:T.ModelType.{0,u,u}) (a:Fin n→Fin k→M) (b:Fin n→Fin w→M),
    ∀i j,ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (a i) (b j))) ↔ j < i

/-- Usual ordinary stability in its no-order-property form. Constants can always be
carried unchanged in one of the tuple arguments, so no parameter-free restriction is lost. -/
def TheoryStableByOrder (L : Language.{0,u}) (T:L.Theory) : Prop :=
  ∀ k w (ψ:L.Formula (Fin 0 ⊕ Fin k ⊕ Fin w)),¬TheoryHasTupleOrder L T ψ

/-- As in the original stable coding theorem: both sides of the grid and the named
cell are singletons; finitely many distinct or repeated parameters are permitted. -/
def TheoryHasCoding (L : Language.{0,u}) (T:L.Theory) : Prop :=
  ∃ (p:ℕ) (ψ:L.Formula (GridVariables p 1 1)),TheoryHasUnaryCellCoding L T ψ

/-- The exact remaining structural assertion after ordinary stability is proved for the
actual quotient: a countable omega-categorical stable theory without coding has an
actually cellular full automorphism group. These are precisely nonnumerical consequences
of Baldwin–Shelah, plus Bodor/Lachlan on monadically stable structures. Not postulated as
an axiom, and neither a cellular conclusion nor any model-theoretic theorem is asserted here. -/
def StableNoCodingCellularity : Prop :=
  ∀ (L:Language.{0,u}) [L.IsRelational] [Countable L.Symbols] (β:Type u)
    [L.Structure β] [Countable β] [Infinite β] (Q:Subgroup (_root_.Equiv.Perm β)),
    Cardinal.aleph0.{u}.Categorical (L.completeTheory β) →
    (∀g : _root_.Equiv.Perm β,g∈Q ↔ ∃e:β ≃[L] β,e.toEquiv=g) →
    TheoryStableByOrder L (L.completeTheory β) → ¬TheoryHasCoding L (L.completeTheory β) → CellularGenerated Q

/-- Full tuple order tables are witnessed back in the actual group if they are witnessed
in any model at all. The coordinate widths, repetitions and cross-parameter equalities are
unrestricted, including zero and all finite widths. -/
theorem tuple_order_in_original {α : Type u} [Infinite α] (Q:Subgroup (_root_.Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits Q α n)) {k w:ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin w))
    (half : TheoryHasTupleOrder (actionLanguage Q) ((actionLanguage Q).completeTheory α) ψ) :
    ∀n,∃s:Fin n→Fin w→α,∀i:Fin n,∃a:Fin k→α,∀j,ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a (s j))) ↔ j < i := by
  intro n
  obtain ⟨M,a,b,reads⟩ := half n
  let X := (Fin n×Fin k) ⊕ (Fin n×Fin w)
  let t : X→M := Sum.elim (Function.uncurry a) (Function.uncurry b)
  obtain ⟨o,all⟩ := canonical_model_tuple_type Q oligo X M t
  let v : X→α := o.out
  refine ⟨fun j x=>v (.inr (j,x)),fun i=>⟨fun x=>v (.inl (i,x)),?_⟩⟩
  intro j
  let f : Fin 0 ⊕ Fin k ⊕ Fin w→X := Sum.elim Fin.elim0 (Sum.elim (fun x=>.inl (i,x)) (fun x=>.inr (j,x)))
  have eval := all (ψ.relabel f)
  rw [Formula.realize_relabel,Formula.realize_relabel] at eval
  have left : t∘f=Sum.elim Fin.elim0 (Sum.elim (a i) (b j)) := by
    funext x; rcases x with x|x|x; exact Fin.elim0 x; rfl; rfl
  have right : o.out∘f=Sum.elim Fin.elim0 (Sum.elim (fun x=>v (.inl (i,x))) (fun x=>v (.inr (j,x)))) := by
    funext x; rcases x with x|x|x; exact Fin.elim0 x; rfl; rfl
  rw [left,right] at eval
  exact eval.symm.trans (reads i j)

#print axioms tuple_order_in_original
end KiwiLean.R418
