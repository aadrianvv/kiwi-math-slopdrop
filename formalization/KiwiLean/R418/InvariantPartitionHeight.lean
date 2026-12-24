import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Data.Set.Card

/-! Oligomorphy precludes unbounded strict *canonical* refinement depth without any
stability assumption. The rank budget is the actual number of pair orbits, not the
number of points or an abstract well-foundedness premise. This supplies a termination
criterion for intrinsic hereditary partition constructions that are equivariant at
every original level; it does not assert existence of a splitting congruence. -/
namespace KiwiLean.R418
open Finset
variable {α:Type*} (G:Subgroup (Equiv.Perm α))

abbrev InvariantBlockSystem := {E:Setoid α // ∀g:G,∀x y,E.r (g.val x) (g.val y) ↔ E.r x y}
abbrev RepeatedPairOrbits := Quotient (actionTupleSetoid G (Fin 2))

/-- The diagonal is retained: this is the genuine orbit space of all pairs, with
repetitions, not the generally smaller collection of unlabelled 2-set orbits. -/
noncomputable def blockSpectrum (E:InvariantBlockSystem G) : Set (RepeatedPairOrbits G) :=
  {q|E.val.r (q.out 0) (q.out 1)}

private theorem spectrum_on_words (E:InvariantBlockSystem G) (v:Fin 2→α) :
    Quotient.mk (actionTupleSetoid G (Fin 2)) v∈blockSpectrum G E ↔ E.val.r (v 0) (v 1) := by
  let q : RepeatedPairOrbits G := Quotient.mk _ v
  have move : MatchOrbit G ∅ q.out v := Quotient.exact (show Quotient.mk _ q.out=Quotient.mk _ v from q.out_eq)
  obtain ⟨g,hg,_,hm⟩ := move
  have eq := E.property ⟨g,hg⟩ (q.out 0) (q.out 1)
  change E.val.r (g (q.out 0)) (g (q.out 1)) ↔ _ at eq
  rw [hm,hm] at eq
  exact eq.symm

theorem block_spectrum_subset {E F:InvariantBlockSystem G} : blockSpectrum G E ⊆ blockSpectrum G F ↔ E ≤ F := by
  constructor
  · intro sub x y h
    let v : Fin 2→α := Fin.cases x (fun _=>y)
    exact (spectrum_on_words G F v).mp (sub ((spectrum_on_words G E v).mpr h))
  · intro H q h; exact H h

/-- Exact cap on every successive distinguishing pair-orbit. It yields the
original-group height bound even if the partition was discovered by another route. -/
theorem partition_height [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n))
    {t:ℕ} (E:Fin (t+1)→InvariantBlockSystem G) (strict : ∀i:Fin t, E i.succ < E i.castSucc) :
    t ≤ Nat.card (RepeatedPairOrbits G) := by
  let : Finite (RepeatedPairOrbits G) := finite_assignment_orbits G (Fin 2) (oligo _)
  let mass (i:Fin (t+1)) := (blockSpectrum G (E i)).ncard
  have drop (i:Fin t) : mass i.succ < mass i.castSucc := by
    apply Set.ncard_lt_ncard
    exact ⟨(block_spectrum_subset G).mpr (strict i).le,fun h=>(strict i).not_ge ((block_spectrum_subset G).mp h)⟩
    exact Set.toFinite _
  have cap (i:Fin (t+1)) : i.val+mass i≤mass 0 := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => have h:=drop i; change i.val+1+mass i.succ≤_; change i.val+mass i.castSucc≤_ at ih; omega
  have endcap:=cap (Fin.last t)
  have size := Set.ncard_le_card (blockSpectrum G (E 0))
  change t+mass (Fin.last t)≤mass 0 at endcap
  exact (Nat.le_add_right _ _).trans (endcap.trans size)

/-- No infinite strict sequence of globally invariant equivalence refinements can be
hidden inside a finite pair-orbit profile, regardless of original degree. -/
theorem no_infinite_invariant_refinement [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n)) :
    ¬∃E:ℕ→InvariantBlockSystem G,∀n,E (n+1)<E n := by
  rintro ⟨E,desc⟩
  let t:=Nat.card (RepeatedPairOrbits G)+1
  have h:=partition_height G oligo (t:=t) (fun i=>E i.val) (fun i=>desc i.val)
  dsimp only [t] at h; omega

#print axioms partition_height
#print axioms no_infinite_invariant_refinement
end KiwiLean.R418
