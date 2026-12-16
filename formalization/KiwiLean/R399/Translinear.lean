import KiwiLean.R399.Traces
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# R399 §§1–2: finite marked-graph transductions

A formula has m available unary marks and n free variable positions.
Universal quantification binds position zero and shifts the remaining
positions. The language has adjacency, equality, unary predicates, and
the usual Boolean operations. Existential quantification is definable
by negation. There are no graph-dependent syntax nodes.

For an output, interpret a two-variable formula on an arbitrary marking,
symmetrize, delete loops and restrict by *any* injection into the input
vertices. This allows induced subgraphs with any relabelling. The trace
constant is chosen after the formula, but before all graphs and markings.
No closure assumption on the input class is made.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

universe u

/-- Finite first-order syntax in the language of m-marked graphs. -/
inductive MarkedFO (m : ℕ) : ℕ → Type where
  | edge {n} (x y : Fin n) : MarkedFO m n
  | equal {n} (x y : Fin n) : MarkedFO m n
  | mark {n} (p : Fin m) (x : Fin n) : MarkedFO m n
  | neg {n} (p : MarkedFO m n) : MarkedFO m n
  | conj {n} (p q : MarkedFO m n) : MarkedFO m n
  | disj {n} (p q : MarkedFO m n) : MarkedFO m n
  | impl {n} (p q : MarkedFO m n) : MarkedFO m n
  | equiv {n} (p q : MarkedFO m n) : MarkedFO m n
  | all {n} (p : MarkedFO m (n+1)) : MarkedFO m n

namespace MarkedFO

variable {V : Type*} {m n : ℕ}

def realize (G : SimpleGraph V) (M : Fin m → Finset V) :
    {n : ℕ} → (Fin n → V) → MarkedFO m n → Prop
  | _, e, edge x y => G.Adj (e x) (e y)
  | _, e, equal x y => e x = e y
  | _, e, mark p x => e x ∈ M p
  | _, e, neg p => ¬ realize G M e p
  | _, e, conj p q => realize G M e p ∧ realize G M e q
  | _, e, disj p q => realize G M e p ∨ realize G M e q
  | _, e, impl p q => realize G M e p → realize G M e q
  | _, e, equiv p q => realize G M e p ↔ realize G M e q
  | _, e, all p => ∀ z, realize G M (Fin.cons z e) p

def pair (x y : V) : Fin 2 → V := Fin.cases x (fun _ => y)

@[simp] theorem pair_zero (x y : V) : pair x y 0 = x := rfl
@[simp] theorem pair_one (x y : V) : pair x y 1 = y := rfl

/-- Symmetrization and deletion of loops precede taking the output domain. -/
def interpret (φ : MarkedFO m 2) (G : SimpleGraph V) (M : Fin m → Finset V) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ (realize G M (pair x y) φ ∨ realize G M (pair y x) φ)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem interpret_edge (G : SimpleGraph V) (M : Fin m → Finset V) :
    (interpret (edge 0 1) G M).Adj = G.Adj := by
  funext x y
  apply propext
  change (x ≠ y ∧ (G.Adj x y ∨ G.Adj y x)) ↔ _
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm,fun h => ⟨h.ne,Or.inl h⟩⟩

end MarkedFO

/-- Any predicate on finite simple graphs. -/
abbrev GraphClass := ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop

/-- Linear neighbourhood complexity for every fixed FO transduction.
Quantifying over all outputs suffices for every class contained in them. -/
def Translinear (𝒞 : GraphClass.{u}) : Prop :=
  ∀ (m : ℕ) (φ : MarkedFO m 2), ∃ a : ℕ, 1 ≤ a ∧
    ∀ {V W : Type u} [Fintype V] [Fintype W] (G : SimpleGraph V), 𝒞 G →
      ∀ (M : Fin m → Finset V) (e : W ↪ V),
        TraceBound (fun x y => (φ.interpret G M).Adj (e x) (e y)) a

variable {𝒞 : GraphClass.{u}}

theorem Translinear.full_domain (h : Translinear 𝒞) {m : ℕ} (φ : MarkedFO m 2) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), 𝒞 G →
      ∀ M, TraceBound (φ.interpret G M).Adj a := by
  obtain ⟨a,ha,hout⟩ := h m φ
  exact ⟨a,ha,fun G hG M => hout G hG M (Function.Embedding.refl _)⟩

theorem Translinear.trace_bound (h : Translinear 𝒞) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      𝒞 G → TraceBound G.Adj a := by
  obtain ⟨a,ha,hout⟩ := h.full_domain (m := 0) (.edge 0 1)
  refine ⟨a,ha,?_⟩
  intro V _ G hG
  have hh := hout G hG (fun _ => ∅)
  rwa [MarkedFO.interpret_edge] at hh

end KiwiLean.R399
