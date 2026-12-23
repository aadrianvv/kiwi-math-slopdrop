import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! The finite polynomial envelope, definitionally the same Growth relation used by GuessResources. -/
set_option autoImplicit false
namespace KiwiLean.R412

def VisitGrowth {α : Type*} (size cost : α → ℕ) :=
  ∃ k : ℕ, ∀ i, cost i ≤ (size i + 2)^k

namespace VisitGrowth

variable {α β : Type*} {r a b : α → ℕ}

theorem self (r : α → ℕ) : VisitGrowth r r :=
  ⟨1,fun i => by rw [pow_one]; exact Nat.le_add_right ..⟩

theorem const (n : ℕ) : VisitGrowth r (fun _ => n) :=
  ⟨n,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem mono (ha : VisitGrowth r a) (h : ∀ i, b i ≤ a i) : VisitGrowth r b := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun i => (h i).trans (hk i)⟩

theorem small (h : ∀ i, a i ≤ r i) : VisitGrowth r a := (self r).mono h

theorem mul (ha : VisitGrowth r a) (hb : VisitGrowth r b) : VisitGrowth r (fun i => a i * b i) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  exact ⟨k+l,fun i => (Nat.mul_le_mul (hk i) (hl i)).trans_eq (pow_add ..).symm⟩

theorem pow (ha : VisitGrowth r a) (d : ℕ) : VisitGrowth r (fun i => a i ^ d) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k*d,fun i => (Nat.pow_le_pow_left (hk i) d).trans_eq (pow_mul ..).symm⟩

theorem add (ha : VisitGrowth r a) (hb : VisitGrowth r b) : VisitGrowth r (fun i => a i + b i) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨max k l+1,fun i => ?_⟩
  have hh : 1 ≤ r i + 2 := by omega
  have h₁ := (hk i).trans (Nat.pow_le_pow_right hh (le_max_left k l))
  have h₂ := (hl i).trans (Nat.pow_le_pow_right hh (le_max_right k l))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((mul_two _).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

theorem succ (ha : VisitGrowth r a) : VisitGrowth r (fun i => a i + 1) := ha.add (const 1)

theorem trans (ha : VisitGrowth r a) (hb : VisitGrowth a b) : VisitGrowth r b := by
  obtain ⟨k,hk⟩ := hb
  exact ((ha.add (const 2)).pow k).mono hk

theorem pull (ha : VisitGrowth r a) (f : β → α) :
    VisitGrowth (fun i => r (f i)) (fun i => a (f i)) := by
  obtain ⟨k,hk⟩ := ha
  exact ⟨k,fun i => hk (f i)⟩

theorem clog (ha : VisitGrowth r a) (b : α → ℕ) :
    VisitGrowth r (fun i => Nat.clog (b i) (a i)) :=
  ha.mono (fun i => by
    by_cases h : 1 < b i
    · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _))
    rw [Nat.clog_of_left_le_one (le_of_not_gt h)]
    exact Nat.zero_le _)

#print axioms trans
end VisitGrowth
end KiwiLean.R412
