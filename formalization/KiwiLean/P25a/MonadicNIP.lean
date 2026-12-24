import KiwiLean.P25a.FormulaCoding

/-! R407. Monadic NIP and the exponential orbit bound.
The language may include function symbols. Omega-categoricity is used
in its oligomorphic form. A single unary predicate in a single model
suffices to convert an infinite coding square to the independence
property for one fixed formula. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language
open scoped FirstOrder
set_option autoImplicit false

universe u

/-- Absence of the independence property, tested by shattering
arbitrarily long finite lists of tuples with one formula. -/
def NIP (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (ψ : L.Formula (σ ⊕ τ)),
    ¬∀ n : ℕ, ∃ r : Fin n → σ → M, ∀ S : Finset (Fin n),
      ∃ s : τ → M, ∀ i, ψ.Realize (Sum.elim (r i) s) ↔ i ∈ S

/-- A language consisting of k unary predicates. -/
def predicates (k : ℕ) : Language where
  Functions _ := Empty
  Relations n := Fin k × PLift (n = 1)

@[instance_reducible] def interpret {k : ℕ} {M : Type*} (P : Fin k → Set M) : (predicates k).Structure M where
  funMap r := nomatch r
  RelMap {n} r x := x ⟨0,by rw [r.2.down]; decide⟩ ∈ P r.1

/-- Every expansion of every model of the complete theory by finitely
many unary predicates is NIP. Each formula uses only finitely many
predicates. -/
def MonadicallyNIP (L : Language) (α : Type u) [L.Structure α] : Prop :=
  ∀ (M : Type u) [L.Structure M] [M ⊨ L.completeTheory α] (k : ℕ) (P : Fin k → Set M),
    let _ := interpret P
    NIP (L.sum (predicates k)) M

variable {α : Type u} {L : Language} [L.Structure α]

theorem MonadicallyNIP.no_infinite_square (h : MonadicallyNIP L α)
    {σ τ : Type} [Fintype σ] [Fintype τ] (φ : L.Formula ((σ ⊕ τ) ⊕ Unit))
    (M : Type u) [L.Structure M] [M ⊨ L.completeTheory α] (g : Squares φ M ℕ) : False := by
  classical
  obtain ⟨r,s,c,detect⟩ := g
  let code := (nonempty_equiv_of_countable.some : Finset ℕ ≃ ℕ)
  let Y : Set M := {z | ∃ (T : Finset ℕ) (i : ℕ), i ∈ T ∧ z = c (i,code T)}
  let P : Fin 1 → Set M := fun _ => Y
  let _ := interpret P
  let L' := L.sum (predicates 1)
  let j : L →ᴸ L' := LHom.sumInl
  let tag : L'.Relations 1 := Sum.inr (0,⟨rfl⟩)
  let A : L'.Formula ((σ ⊕ τ) ⊕ Unit) := tag.formula (fun _ => Term.var (.inr ()))
  let test := ((j.onFormula φ) ⊓ A).iExs Unit
  have read (x : σ → M) (y : τ → M) :
      test.Realize (Sum.elim x y) ↔ ∃ z ∈ Y, φ.Realize (inputs x y z) := by
    rw [Formula.realize_iExs]
    constructor
    · rintro ⟨z,hz⟩
      have e : z = fun _ => z () := by ext t; cases t; rfl
      rw [e,Formula.realize_inf,LHom.realize_onFormula] at hz
      exact ⟨z (),Formula.realize_rel.mp hz.2,hz.1⟩
    · rintro ⟨z,hz,hφ⟩
      refine ⟨fun _ => z,Formula.realize_inf.mpr ⟨?_,?_⟩⟩
      · exact (j.realize_onFormula φ).mpr hφ
      · exact Formula.realize_rel.mpr hz
  apply h M 1 P test
  intro n
  refine ⟨fun i => r i.val,fun S => ?_⟩
  let T := S.map Fin.valEmbedding
  refine ⟨s (code T),fun i => ?_⟩
  rw [read]
  constructor
  · rintro ⟨z,⟨V,b,hb,rfl⟩,ok⟩
    obtain ⟨bi,vt⟩ := Prod.mk.inj ((detect _ _ _).mp ok)
    have mem : i.val ∈ T := bi ▸ code.injective vt ▸ hb
    exact (mem_map' (f := Fin.valEmbedding)).mp mem
  · intro hi
    exact ⟨c (i.val,code T),⟨T,i.val,mem_map_of_mem Fin.valEmbedding hi,rfl⟩,
      (detect _ _ _).mpr rfl⟩

/-- R407 in the Ryll–Nardzewski formulation of omega-categoricity. -/
theorem exponential_orbit_growth [Countable α] [Infinite α] [DecidableEq α]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits (automorphisms L α) α n))
    (h : MonadicallyNIP L α) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card (SetOrbits (automorphisms L α) α n) ≤ C ^ n := by
  apply growth_of_no_pair_coding (automorphisms_closed L α) oligo
  by_contra no
  obtain ⟨σ,τ,_,_,φ,grids⟩ := formula_coding oligo no
  obtain ⟨M,_,_,g⟩ := infinite_coding grids
  exact h.no_infinite_square φ M g

#print axioms MonadicallyNIP.no_infinite_square
#print axioms exponential_orbit_growth
end KiwiLean.P25a
