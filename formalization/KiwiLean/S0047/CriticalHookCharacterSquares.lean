import OAI.RepresentationTheory.Saxl.SpechtClassification
import Mathlib.Data.Finite.Perm

/-! The sum-of-squares identity directly for the complex polytabloid modules
used by the split-square theorem.  Expand the regular character (the spike at
the identity) in the existing orthonormal Specht character basis at 1. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section
open scoped Classical

def spechtDim {n : ℕ} (p : Nat.Partition n) := Module.finrank ℂ (Specht (partitionTableau p))

theorem specht_at_one {n : ℕ} (p : Nat.Partition n) : (spechtCharacter p).val 1=(spechtDim p:ℂ) :=
  Representation.char_one _

def regularSpike (n : ℕ) : classFunctions n := by
  refine ⟨fun g=>if permPartition g = permPartition 1 then (Nat.card (Equiv.Perm (Fin n)) : ℂ) else 0,?_⟩
  intro g h eh
  change (if permPartition g = _ then _ else _) = (if permPartition h = _ then _ else _)
  rw [eh]

lemma spike_at {n : ℕ} (g : Equiv.Perm (Fin n)) : (regularSpike n).val g =
    if g=1 then (Nat.card (Equiv.Perm (Fin n)):ℂ) else 0 := by
  change (if permPartition g = permPartition 1 then _ else _) = _
  have E : permPartition g = permPartition 1 ↔ g=1 :=
    ⟨fun h=>isConj_one_right.mp (isConj_of_permPartition_eq h).symm,fun h=>congrArg _ h⟩
  simp only [E]

lemma spike_coefficient {n : ℕ} (p : Nat.Partition n) :
    charFunctional (spechtCharacter p).val (regularSpike n).val = (spechtCharacter p).val 1 := by
  change (Nat.card (Equiv.Perm (Fin n)):ℂ)⁻¹ *
    (∑g,(regularSpike n).val g*(spechtCharacter p).val g⁻¹) = _
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [spike_at]
    simp
  · intro j _ hj
    rw [spike_at,ite_eq_right hj,zero_mul]
  · simp

lemma expand_identity {n : ℕ} (F : classFunctions n) : F.val 1 =
    ∑p : Nat.Partition n,charFunctional (spechtCharacter p).val F.val * (spechtCharacter p).val 1 := by
  have B : F ∈ Submodule.span ℂ (Set.range (spechtCharacter (n:=n))) := by
    rw [spechtCharacter_span];trivial
  induction B using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩:=hx
    simp [spechtCharacter_orthonormal]
  | zero=>simp
  | add x y _ _ ix iy =>
    simpa only [Submodule.coe_add,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib] using congrArg₂ (·+·) ix iy
  | smul a x _ ix =>
    simpa only [Submodule.coe_smul,Pi.smul_apply,map_smul,smul_eq_mul,←Finset.mul_sum,mul_assoc]
      using congrArg (a*·) ix

theorem actual_dimension_squares (n : ℕ) : (∑p : Nat.Partition n,spechtDim p ^ 2) = n.factorial := by
  have H := expand_identity (regularSpike n)
  simp only [spike_coefficient,specht_at_one,spike_at,ite_true,Nat.card_perm,Nat.card_fin] at H
  exact_mod_cast (show (∑p : Nat.Partition n,(spechtDim p:ℂ)^2)=(n.factorial:ℂ) by
    simpa only [pow_two] using H.symm)

#print axioms expand_identity
#print axioms actual_dimension_squares
end
end KiwiLean.S0047.CriticalHook
