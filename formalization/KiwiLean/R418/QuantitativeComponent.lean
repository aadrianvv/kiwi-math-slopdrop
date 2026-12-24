import KiwiLean.R418.OrbitAllowances
import KiwiLean.R418.QuantitativePatch
import KiwiLean.R418.ContactCriterion

/-! Sections 3–5 connected end to end from singleton model-theoretic
inputs. The complete finite-exterior colour bounds are actual integers
from the two original global liminf values, not unspecified K(n)'s. -/
namespace KiwiLean.R418

open Finset Filter
open scoped NNReal ENNReal Pointwise
variable {ι α : Type*} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    [Infinite α] {G : Subgroup (Equiv.Perm α)}

/-- Pigeonhole form of the exact quantitative labelled bound. In arity
zero there is one empty tuple; no marker estimate at n=0 is assumed. -/
theorem quantified_tuple_palette (I : ι ↪ α) (seq : PatchSequence G I)
    (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m))
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) (n : ℕ) :
    PatchBound G (PersistentPatch G I) n (tupleAllowance G α n) := by
  classical
  intro D hD f
  by_cases hn : n = 0
  · subst n; refine ⟨0,1,by change (0 : Fin 2)≠1; decide,1,G.one_mem,by simp,fun j => Fin.elim0 j⟩
  · by_contra! h
    have B := tuple_patch_estimate I seq D hD oligo (Nat.pos_of_ne_zero hn) (fun i => (f i).val)
      (fun i j => (f i).property j) (fun a c g fix move => by
        by_contra hc; exact h a c hc ⟨g.val,g.property,fix,move⟩) finite
    have pos : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have B' := (div_le_iff₀ pos).mp B
    rw [tupleAllowance,ite_eq_right hn,Nat.cast_add,Nat.cast_one] at B'
    exact (Nat.lt_floor_add_one _).not_ge B'

/-- Pigeonhole form for finite *unlabelled* sets, with precisely the same
finite-parameter orbit relation used by `unlabelled_component_palette`. -/
theorem quantified_set_palette [DecidableEq α] (I : ι ↪ α) (seq : PatchSequence G I)
    (oligo : ∀ m : ℕ, Finite (SetOrbits G α m))
    (finite : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) (n : ℕ) :
    ConfigBound G (fun x : Set.powersetCard α n => x.val) (PersistentPatch G I) (setAllowance G α n) := by
  classical
  intro D hD f inside
  by_cases hn : n = 0
  · subst n; refine ⟨0,1,by change (0 : Fin 2)≠1; decide,1,G.one_mem,by simp,?_⟩
    rw [one_smul]; apply Subtype.ext
    exact (card_eq_zero.mp (f 0).property).trans (card_eq_zero.mp (f 1).property).symm
  · by_contra! h
    have B := set_patch_estimate I seq D hD oligo (Nat.pos_of_ne_zero hn) f inside (fun a c g fix move => by
      by_contra hc; exact h a c hc ⟨g.val,g.property,fix,move⟩) finite
    rw [setAllowance,ite_eq_right hn,Nat.cast_add,Nat.cast_one] at B
    exact (Nat.lt_floor_add_one _).not_ge B

/-- The nontrivial components compress into a single patch. Neither a
uniform local-count hypothesis nor the contact alternative is a premise:
both have already been derived for this permutation action. -/
theorem compresses_from_singleton_inputs (F : Set (ι ↪ α))
    (invariant : ∀ (I : ι ↪ α), I ∈ F → ∀ g ∈ G, I.trans g.toEmbedding ∈ F)
    (seq : ∀ I ∈ F, PatchSequence G I) (oneCut : ∀ I ∈ F, OneCutProfiles G I)
    (triv : ∀ I ∈ F, EndlessTrivial G I) (dp : ∀ I ∈ F, ∀ J ∈ F, NoDoubleBreak G I J)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    {I₀ : ι ↪ α} (hI₀ : I₀ ∈ F) {r : α} (hr : r ∈ PersistentPatch G (I₀ : ι → α)) :
    CompressesInto G (SeqPatches G F)
      {v | Relation.ReflTransGen (CommonPatch (SeqPatches G F)) r v} :=
  compresses_of_triviality_contact F invariant (fun I hi => (seq I hi).triviality)
    (fun I hi J hj => persistent_contact I J (oneCut I hi) (oneCut J hj) (triv I hi) (triv J hj) (dp I hi J hj))
    (tupleAllowance G α) (fun I hi n => quantified_tuple_palette I (seq I hi) oligo finite n) hI₀ hr

#print axioms quantified_tuple_palette
#print axioms quantified_set_palette
#print axioms compresses_from_singleton_inputs
end KiwiLean.R418
