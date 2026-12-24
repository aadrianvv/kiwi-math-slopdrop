import CoverExcessAccounting
import FiniteReachableCycle

namespace KiwiLean.P3a
open Finset
open scoped BigOperators

abbrev CoverMemory (d : ℕ) := Fin d → Bool

def coverMemoryPush {d : ℕ} (u : CoverMemory d) (x : Bool) : CoverMemory d :=
  fun i => if i.val = 0 then x else u ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

def coverMemoryAt (d : ℕ) (T : ℕ → Bool) (t : ℕ) : CoverMemory d :=
  fun i => if i.val + 1 ≤ t then T (t-(i.val+1)) else false

def coverMemoryRead {d : ℕ} (u : CoverMemory d) (x : Bool) (k : ℕ) : Bool :=
  if k = 0 then x
  else if h : 0 < k ∧ k ≤ d then u ⟨k-1,by omega⟩ else false

def coverMemoryMass (B : Finset ℕ) (u : CoverMemory (B.sup id)) (x : Bool) : ℕ :=
  ∑ k ∈ B, (coverMemoryRead u x k).toNat

theorem coverMemoryAt_zero (d : ℕ) (T : ℕ → Bool) :
    coverMemoryAt d T 0 = fun _ => false := by
  funext i
  simp [coverMemoryAt]

theorem coverMemoryAt_succ (d : ℕ) (T : ℕ → Bool) (t : ℕ) :
    coverMemoryAt d T (t+1) = coverMemoryPush (coverMemoryAt d T t) (T t) := by
  funext i
  by_cases h : i.val = 0
  · simp [coverMemoryAt,coverMemoryPush,h]
  · have hh : i.val-1+1=i.val := Nat.sub_add_cancel (by omega)
    simp only [coverMemoryAt,coverMemoryPush,ite_eq_right h,hh]
    have h₁ : i.val+1 ≤ t+1 ↔ i.val ≤ t := by omega
    simp only [h₁,show t+1-(i.val+1)=t-i.val by omega]

theorem coverMemoryMass_eq_coverMass (B : Finset ℕ) (T : ℕ → Bool) (t : ℕ) :
    coverMemoryMass B (coverMemoryAt (B.sup id) T t) (T t) =
      coverMass B (fun j => (T j).toNat) t := by
  unfold coverMemoryMass coverMass
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : k = 0
  · simp [h,coverMemoryRead]
  · have hh : 0 < k ∧ k ≤ B.sup id := ⟨by omega,Finset.le_sup (f := id) hk⟩
    have h₁ : k-1+1=k := Nat.sub_add_cancel hh.1
    simp only [coverMemoryRead,ite_eq_right h,dite_eq_left hh,coverMemoryAt,h₁]
    by_cases hkt : k ≤ t <;> simp [hkt]

/-- At fixed excess budget, keep both the memory and the spent amount as the
finite state. The latter is unchanged on a zero-cost edge. -/
abbrev CoverCostState (B : Finset ℕ) (E : ℕ) := CoverMemory (B.sup id) × Fin (E+1)

def coverCostEdge {B : Finset ℕ} {E : ℕ} (u v : CoverCostState B E) : Prop :=
  ∃ x : Bool, 0 < coverMemoryMass B u.1 x ∧ v.1 = coverMemoryPush u.1 x ∧
    v.2.val = u.2.val + (coverMemoryMass B u.1 x - 1)

def coverCostZeroEdge {B : Finset ℕ} {E : ℕ} (u v : CoverCostState B E) : Prop :=
  coverCostEdge u v ∧ u.2.val = E ∧ v.2.val = E

instance {B : Finset ℕ} {E : ℕ} : DecidableRel (@coverCostEdge B E) :=
  fun _u _v => inferInstanceAs (Decidable (∃ _x : Bool, _ ∧ _ ∧ _))

instance {B : Finset ℕ} {E : ℕ} : DecidableRel (@coverCostZeroEdge B E) :=
  fun _u _v => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coverCostInitial (B : Finset ℕ) (E : ℕ) : CoverCostState B E :=
  (fun _ => false, ⟨0,Nat.zero_lt_succ E⟩)

def coverCostTest (B : Finset ℕ) (E : ℕ) : Bool :=
  reachableCycleB coverCostEdge coverCostZeroEdge (coverCostInitial B E)

theorem coverCostTest_iff_machine (B : Finset ℕ) (E : ℕ) :
    coverCostTest B E = true ↔ ∃ t,
      Relation.ReflTransGen coverCostEdge (coverCostInitial B E) t ∧
      Relation.TransGen coverCostZeroEdge t t :=
  reachableCycleB_correct _ _ _

#print axioms coverMemoryMass_eq_coverMass
#print axioms coverCostTest_iff_machine
end KiwiLean.P3a
