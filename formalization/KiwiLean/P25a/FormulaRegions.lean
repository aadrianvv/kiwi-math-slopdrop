import KiwiLean.P25a.Projections

/-! R407. Uniform finite row bounds for formulas with unary colors.
Functions need only respect the original group. A unary predicate of
a term is projected from the term's graph and a unary predicate of a
variable. This accommodates composed functions and constants. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language FirstOrder.Language.Structure
set_option autoImplicit false

universe u
variable {α : Type u} {G : GroupOn α} {k : ℕ} {σ : Type} {L : Language}
    [L.Structure α]

structure ColoredAction (G : GroupOn α) (L : Language) [L.Structure α] : Prop where
  ops : ∀ g ∈ G, ∀ {n} (f : L.Functions n) (x : Fin n → α), funMap f (g ∘ x) = g (funMap f x)
  rel : ∀ {n} (R : L.Relations n), n = 1 ∨
    ∀ g ∈ G, ∀ x : Fin n → α, RelMap R (g ∘ x) ↔ RelMap R x

namespace ColoredAction
variable (h : ColoredAction G L)
include h

theorem term (t : L.Term σ) (g) (hg : g ∈ G) (x : σ → α) :
    t.realize (g ∘ x) = g (t.realize x) := by
  induction t with
  | var => rfl
  | func f t ih =>
    rw [Term.realize_func,Term.realize_func]
    simp only [ih]
    exact h.ops g hg f _

variable [Infinite α] [Countable α] [Fintype σ]
    (o : Oligo G Set.univ) (cl : Closed G)
include o cl

theorem marked (t : L.Term σ) (P : α → Prop) :
    Rectangular G k (fun x => P (t.realize x)) := by
  let R (x : σ ⊕ Unit → α) := t.realize (x ∘ Sum.inl) = x (.inr ())
  have r : Rectangular G k R := by
    apply Rectangular.invariant o cl
    intro g hg x
    change t.realize (g ∘ (x ∘ Sum.inl)) = g (x (.inr ())) ↔ _
    rw [h.term t g hg,g.apply_eq_iff_eq]
  have b := r.bool (Rectangular.unary (.inr ()) P) And
  apply b.project.congr
  intro x
  change (∃ z, t.realize x = z ∧ P z) ↔ P (t.realize x)
  simp

private def last (σ : Type) (n : ℕ) :
    σ ⊕ Fin (n+1) → (σ ⊕ Fin n) ⊕ Unit :=
  Sum.elim (fun i => .inl (.inl i))
    (Fin.lastCases (.inr ()) (fun i => .inl (.inr i)))

theorem bounded {n : ℕ} (φ : L.BoundedFormula σ n) :
    Rectangular G k (fun x : σ ⊕ Fin n → α => φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
  induction φ with
  | falsum => exact Rectangular.invariant o cl (fun _ _ _ => Iff.rfl)
  | equal a b =>
    apply Rectangular.invariant o cl
    intro g hg x
    simp only [BoundedFormula.Realize,Sum.elim_comp_inl_inr]
    rw [h.term a g hg,h.term b g hg,g.apply_eq_iff_eq]
  | @rel n l R t =>
    rcases h.rel R with rfl|inv
    · let P (a : α) := RelMap R (fun _ => a)
      apply (h.marked o cl (t 0) P).congr
      intro x
      simp only [BoundedFormula.Realize,Sum.elim_comp_inl_inr]
      have eq : (fun i => (t i).realize x) = fun _ => (t 0).realize x :=
        funext fun i => by rw [Subsingleton.elim i (0 : Fin 1)]
      rw [eq]
    · apply Rectangular.invariant o cl
      intro g hg x
      simp only [BoundedFormula.Realize,Sum.elim_comp_inl_inr,h.term _ g hg]
      exact inv g hg (fun i => (t i).realize x)
  | imp p q i j => exact i.bool j (fun a b => a → b)
  | @all n p i =>
    apply (i.pull (last σ n)).forall_extra.congr
    intro x
    rw [BoundedFormula.realize_all]
    apply forall_congr'
    intro z
    have eq : (extra x z ∘ last σ n) ∘ Sum.inr =
        (Fin.snoc (x ∘ Sum.inr) z : Fin (n+1) → α) := by
      funext t
      cases t using Fin.lastCases <;> simp [extra,last]
    rw [eq]
    rfl

theorem formula (φ : L.Formula σ) : Rectangular G k (fun x => φ.Realize x) := by
  let d : σ ⊕ Fin 0 → σ := Sum.elim id Fin.elim0
  apply ((h.bounded (k := k) o cl φ).pull d).congr
  intro x
  exact Formula.boundedFormula_realize_eq_realize φ x _

#print axioms formula
end ColoredAction
end KiwiLean.P25a
