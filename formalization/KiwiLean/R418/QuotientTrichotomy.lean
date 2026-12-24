import KiwiLean.R418.CellularActions
import KiwiLean.R418.ComponentHalfGraphs
import KiwiLean.R418.TupleCodingGrowth
import KiwiLean.R418.CanonicalAutomorphisms

/-! Precisely which model-theoretic obstructions the actual finite-rate quotient excludes,
independently of the shuffle/analytic assembly. The only classification theorem below is a
parameter; neither a growth theorem nor any structural external fact is installed as an axiom. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
universe u
variable {α β : Type*}

theorem finiteAgreementClosure_idempotent (H : Subgroup (Equiv.Perm β)) :
    finiteAgreementClosure (finiteAgreementClosure H) = finiteAgreementClosure H := by
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro g hg S
  obtain ⟨f,hf,move⟩ := hg S
  obtain ⟨t,ht,atS⟩ := hf S
  exact ⟨t,ht,fun x hx=>(atS x hx).trans (move x hx)⟩

/-- The outstanding model-theoretic classification, quantified independently of a
Cameron target. Either a true hereditary cellular construction, a finite-tuple cut sequence
on singleton objects (including ordinary instability), or a recognised tuple coding grid.
No bound on any orbit coefficient is included. This formulates a consequence of the standard
structural classification (Bodor; Baldwin–Shelah/Laskowski on coding; unary stability).
It must itself be proved to remove the final classification condition. -/
def CountableStructureTrichotomy : Prop :=
  ∀ (β : Type u) [Countable β] [Infinite β] (Q : Subgroup (Equiv.Perm β)),
    finiteAgreementClosure Q=Q → (∀n,Finite (TupleOrbits Q β n)) →
    CellularGenerated Q ∨ (∃(k:ℕ)(ψ:(actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),SingletonHalfGraphs Q ψ) ∨
      ∃ (p a b : ℕ) (φ : (actionLanguage Q).Formula (GridVariables p a b)),∀m,Nonempty (FormulaGrid Q φ m)

/-- The order table itself forces arbitrarily many different singleton positions. -/
theorem singleton_halfgraphs_force_infinite (Q : Subgroup (Equiv.Perm β)) {k : ℕ}
    {ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)} (half : SingletonHalfGraphs Q ψ) : Infinite β := by
  rcases finite_or_infinite β with f|f
  · let : Finite β := f
    let n := Nat.card β+1
    obtain ⟨s,cut⟩ := half n
    have no (u v : Fin n) (lt : u < v) (e : s u=s v) : False := by
      obtain ⟨x,h⟩ := cut v
      exact ((h v).not.mpr (lt_irrefl _)) (e ▸ (h u).mpr lt)
    have inj : Function.Injective s := fun i j e=>le_antisymm (le_of_not_gt (fun h=>no j i h e.symm)) (le_of_not_gt (fun h=>no i j h e))
    have bound := Nat.card_le_card_of_injective s inj; rw [Nat.card_fin] at bound; dsimp only [n] at bound; omega
  · exact f

/-- Unconditional exclusion on the *true* component quotient, for arbitrary infinite degree
and every genuine quotient supergroup. Both arbitrary-width scalar cuts and unary-cell coding
are impossible when the quotient's own lower labelled growth is finite. -/
theorem component_finite_rate_forbids_patterns [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q)
    (finite : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) :
    (∀ k (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs Q ψ) ∧
    (∀ p a b (φ : (actionLanguage Q).Formula (GridVariables p a b)), ¬∀m,Nonempty (FormulaGrid Q φ m)) := by
  have qfin (n) : Finite (TupleOrbits Q (GenuineComponents G ℚ) n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cover n).some
    exact Finite.of_injective e e.injective
  refine ⟨?_,fun _ _ _ φ h=>finite (formula_grids_liminf_top Q qfin φ h)⟩
  intro k ψ h
  let : Infinite (GenuineComponents G ℚ) := singleton_halfgraphs_force_infinite Q h
  exact finite (shattering_liminf_top Q qfin ψ (component_halfgraphs_shatter G oligo Q cover ψ h))

/-- A parameter-defined order among singletons is a special case of the weaker one-sided
order table. Its cut side is the original parameter tuple followed by the upper marker. -/
theorem self_order_yields_halfgraphs (Q : Subgroup (Equiv.Perm β)) {k : ℕ} (a : Fin k→β) (U : ℕ→β)
    (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)) (order : ∀i j,comparisonAt Q ψ a (U i) (U j) ↔ i < j) :
    ∃φ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin (k+1) ⊕ Fin 1),SingletonHalfGraphs Q φ := by
  let adr : Fin k ⊕ Bool → Fin 0 ⊕ Fin (k+1) ⊕ Fin 1 := Sum.elim (fun t=>.inr (.inl t.castSucc))
    (fun b=>if b then .inr (.inl (Fin.last k)) else .inr (.inr 0))
  refine ⟨ψ.relabel adr,?_⟩
  intro n
  refine ⟨fun i=>U i.val,?_⟩
  intro c
  let mark : Fin (k+1)→β := Fin.snoc a (U c.val)
  refine ⟨mark,?_⟩
  intro i
  let v : Fin 0 ⊕ Fin (k+1) ⊕ Fin 1 → β := Sum.elim Fin.elim0 (Sum.elim mark (fun _=>U i.val))
  have eval : v∘adr=Sum.elim a (fun t=>cond t (U c.val) (U i.val)) := by
    funext t
    rcases t with p|b
    · change mark p.castSucc=a p
      exact Fin.snoc_castSucc (α:=fun _ : Fin (k+1)=>β) (U c.val) a p
    · cases b
      · rfl
      · change mark (Fin.last k)=U c.val
        exact Fin.snoc_last (α:=fun _ : Fin (k+1)=>β) (U c.val) a
  change (ψ.relabel adr).Realize v ↔ _
  rw [FirstOrder.Language.Formula.realize_relabel,eval]
  exact order i.val c.val

/-- In fact the *quotient's own* full normalized liminf is infinite under a self-order.
Thus no re-interpretation of a large model and no separate Ramsey extraction for self-orders
is needed at the Cameron endpoint. -/
theorem component_order_implies_quotient_liminf_top [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q) {k : ℕ} (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
    (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)) (order : ∀i j,comparisonAt Q ψ a (U i) (U j) ↔ i < j) :
    liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop=⊤ := by
  by_contra finite
  obtain ⟨φ,h⟩ := self_order_yields_halfgraphs Q a U ψ order
  exact (component_finite_rate_forbids_patterns G oligo Q cover finite).1 _ φ h

/-- The nonnumerical trichotomy, if supplied, actually instantiates the cellular hierarchy,
with neither stability nor monadic stability as an assumed property of this quotient. -/
theorem quotient_cellular_from_finite_rate {α : Type u} [Countable α] [Infinite α]
    (classification : CountableStructureTrichotomy.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (hinf : Infinite (GenuineComponents G ℚ))
    (finite : liminf (rootRate (tupleOrbitSeq (finiteAgreementClosure (componentAction G ℚ).range) (GenuineComponents G ℚ))) atTop≠⊤) :
    CellularGenerated (finiteAgreementClosure (componentAction G ℚ).range) := by
  classical
  let β := GenuineComponents G ℚ
  let : Infinite β := hinf
  let : Countable β := Quotient.countable
  let K := (componentAction G ℚ).range
  let Q := finiteAgreementClosure K
  have cont : K≤Q := le_finiteAgreementClosure _
  have qfin (n) : Finite (TupleOrbits Q β n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cont n).some
    exact Finite.of_injective e e.injective
  obtain ⟨noH,noG⟩ := component_finite_rate_forbids_patterns G oligo Q cont finite
  rcases classification β Q (finiteAgreementClosure_idempotent K) qfin with yes|⟨k,ψ,h⟩|⟨p,a,b,φ,h⟩
  · exact yes
  · exact (noH k ψ h).elim
  · exact (noG p a b φ h).elim

#print axioms component_finite_rate_forbids_patterns
#print axioms component_order_implies_quotient_liminf_top
#print axioms quotient_cellular_from_finite_rate
end KiwiLean.R418
