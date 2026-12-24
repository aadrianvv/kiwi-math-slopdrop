import KiwiLean.R418.CanonicalFiniteTypes
import KiwiLean.R418.ComponentHalfGraphs

/-! Model-theoretic coding and order witnesses may originally be provided in a large
model of the complete theory. Each *entire finite array* transfers simultaneously to the
original permutation domain, including repeated parameters, selectors, and cell entries.
There is no assertion that a large model must have been supplied with such a pattern. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
variable {α : Type*} [Infinite α] (G : Subgroup (_root_.Equiv.Perm α))

private theorem tuple_transfer_relabel (oligo : ∀n,Finite (TupleOrbits G α n))
    {τ : Type*} [Fintype τ] (N : Type*) [(actionLanguage G).Structure N]
    [N ⊨ (actionLanguage G).completeTheory α] (u : τ→N) :
    ∃v : τ→α, ∀ {σ : Type} (φ : (actionLanguage G).Formula σ) (f : σ→τ),
      φ.Realize (u∘f) ↔ φ.Realize (v∘f) := by
  obtain ⟨o,h⟩ := canonical_model_tuple_type G oligo τ N u
  exact ⟨o.out,fun φ f=>Formula.realize_relabel.symm.trans ((h (φ.relabel f)).trans Formula.realize_relabel)⟩

/-- Genuine finite halfgraphs transfer from arbitrary models and parameter tuples.
Different arities can come from different models. -/
theorem singleton_cut_pattern_in_original (oligo : ∀n,Finite (TupleOrbits G α n))
    (N : Type*) [(actionLanguage G).Structure N] [N ⊨ (actionLanguage G).completeTheory α]
    {k n : ℕ} (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1))
    (obj : Fin n→N) (cut : Fin n→Fin k→N)
    (eval : ∀ i j, ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (cut i) (fun _=>obj j))) ↔ j < i) :
    ∃ (s : Fin n→α) (marks : Fin n→Fin k→α), ∀ i j,
      ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (marks i) (fun _=>s j))) ↔ j < i := by
  let X := Fin n ⊕ (Fin n×Fin k)
  let u : X→N := Sum.elim obj (Function.uncurry cut)
  obtain ⟨v,h⟩ := tuple_transfer_relabel G oligo N u
  refine ⟨v ∘ Sum.inl,fun i j=>v (.inr (i,j)),?_⟩
  intro i j
  let f : Fin 0 ⊕ Fin k ⊕ Fin 1 → X := Sum.elim Fin.elim0 (Sum.elim (fun t=>.inr (i,t)) (fun _=>.inl j))
  have su : u∘f=Sum.elim Fin.elim0 (Sum.elim (cut i) (fun _=>obj j)) := by
    funext a; rcases a with t|t|t; exact Fin.elim0 t; rfl; rfl
  have sv : v∘f=Sum.elim Fin.elim0 (Sum.elim (fun t=>v (.inr (i,t))) (fun _=>v (.inl j))) := by
    funext a; rcases a with t|t|t; exact Fin.elim0 t; rfl; rfl
  have hz := h ψ f; rw [su,sv] at hz; exact hz.symm.trans (eval i j)

/-- One complete finite coding grid transfers as a unit: it is not sufficient to
choose unrelated realisations of its true cells. The false cells transfer as well. -/
theorem formula_grid_in_original (oligo : ∀n,Finite (TupleOrbits G α n))
    (N : Type*) [(actionLanguage G).Structure N] [N ⊨ (actionLanguage G).completeTheory α]
    {p a b m : ℕ} (ψ : (actionLanguage G).Formula (GridVariables p a b))
    (params : Fin p→N) (left : Fin m→Fin a→N) (right : Fin m→Fin b→N) (cell : Fin m×Fin m→N)
    (detect : ∀i j z, ψ.Realize (gridTuple params (left i) (right j) (cell z)) ↔ z=(i,j)) :
    Nonempty (FormulaGrid G ψ m) := by
  let X := Fin p ⊕ ((Fin m×Fin a) ⊕ ((Fin m×Fin b) ⊕ (Fin m×Fin m)))
  let u : X→N := Sum.elim params (Sum.elim (Function.uncurry left) (Sum.elim (Function.uncurry right) cell))
  obtain ⟨v,h⟩ := tuple_transfer_relabel G oligo N u
  let cp := v ∘ Sum.inl
  let cl (i : Fin m) (t : Fin a) := v (.inr (.inl (i,t)))
  let cr (j : Fin m) (t : Fin b) := v (.inr (.inr (.inl (j,t))))
  let cc (z : Fin m×Fin m) := v (.inr (.inr (.inr z)))
  refine ⟨⟨cp,cl,cr,cc,?_⟩⟩
  intro i j z
  let f : GridVariables p a b→X := gridTuple Sum.inl (fun t=>.inr (.inl (i,t)))
    (fun t=>.inr (.inr (.inl (j,t)))) (.inr (.inr (.inr z)))
  have su : u∘f=gridTuple params (left i) (right j) (cell z) := by funext t; rcases t with t|t|t|t <;> rfl
  have sv : v∘f=gridTuple cp (cl i) (cr j) (cc z) := by funext t; rcases t with t|t|t|t <;> rfl
  have hz := h ψ f; rw [su,sv] at hz; exact hz.symm.trans (detect i j z)

#print axioms singleton_cut_pattern_in_original
#print axioms formula_grid_in_original
end KiwiLean.R418
