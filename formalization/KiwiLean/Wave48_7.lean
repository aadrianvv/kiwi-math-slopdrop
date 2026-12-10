import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-! Sun, MO316143. The rational witness and the exceptional three-level
permutation spectrum. Slots and assigned values are indexed from zero. -/
namespace KiwiLean.Wave48_7
open Finset

def assignments (A : Finset ℚ) : Finset ℚ :=
  A.biUnion fun x => A.biUnion fun y => A.biUnion fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then {x+y+2*z} else ∅

theorem mem_assignments (A : Finset ℚ) (s : ℚ) : s ∈ assignments A ↔
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = x+y+2*z := by
  simp only [assignments, mem_biUnion]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,h⟩
    split at h
    · rename_i ht
      exact ⟨x,hx,y,hy,z,hz,ht.1,ht.2.1,ht.2.2,mem_singleton.mp h⟩
    · simp at h
  · rintro ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,rfl⟩
    exact ⟨x,hx,y,hy,z,hz, by simp [hxy,hxz,hyz]⟩

def A : Finset ℚ := {1,2,3,4}

theorem rational_counterexample : A.card = 4 ∧ Nat.gcd 1 (Nat.gcd 1 2) = 1 ∧
    assignments A = {7,8,9,11,12,13} ∧
    (assignments A).card < (1+1+2)*(A.card-3)+(3+1-2)*(2-1)+1 := by decide +kernel

private def value {n : ℕ} (i : Fin n) : ℤ := i.val + 1

/-- Common middle weight m, with one weight m−1 and one weight m+1. -/
def score {n : ℕ} (m : ℤ) (a b : Fin n) (p : Equiv.Perm (Fin n)) :=
  ∑ i, (m + (if i = b then 1 else 0) - (if i = a then 1 else 0)) * value (p i)

def center (n : ℕ) (m : ℤ) := m * ∑ i : Fin n, value i

private theorem score_eq {n : ℕ} (m : ℤ) (a b : Fin n) (p : Equiv.Perm (Fin n)) :
    score m a b p = center n m + value (p b) - value (p a) := by
  simp only [score, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ite_mul, one_mul, zero_mul]
  simp [center, p.sum_comp]

private theorem pairPerm {n : ℕ} {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ p : Equiv.Perm (Fin n), p a = x ∧ p b = y := by
  let t := Equiv.swap a x
  have ha : t a = x := Equiv.swap_apply_left _ _
  have hb : x ≠ t b := by rw [← ha]; exact fun h => hab (t.injective h)
  refine ⟨t.trans (Equiv.swap (t b) y), ?_, ?_⟩
  · simp [ha, Equiv.swap_apply_of_ne_of_ne hb hxy]
  · simp

theorem exceptional_spectrum {n : ℕ} (m : ℤ) {a b : Fin n} (hab : a ≠ b) (s : ℤ) :
    (∃ p : Equiv.Perm (Fin n), score m a b p = s) ↔
      -(n : ℤ) < s - center n m ∧ s - center n m < n ∧ s ≠ center n m := by
  constructor
  · rintro ⟨p,rfl⟩
    rw [score_eq]
    have h := p.injective.ne hab
    have hne : (p a).val ≠ (p b).val := fun e => h (Fin.ext e)
    have ha := (p a).isLt
    have hb := (p b).isLt
    unfold value
    omega
  · rintro ⟨hlo,hhi,hne⟩
    let d := s - center n m
    let x : Fin n := ⟨(-d).toNat, by dsimp [d]; omega⟩
    let y : Fin n := ⟨d.toNat, by dsimp [d]; omega⟩
    have hd : value y - value x = d := by dsimp [value,y,x,d]; omega
    have hxy : x ≠ y := by intro e; rw [e, sub_self] at hd; dsimp [d] at hd; omega
    obtain ⟨p,ha,hb⟩ := pairPerm hab hxy
    exact ⟨p, by rw [score_eq,ha,hb]; dsimp [d] at hd; omega⟩

#print axioms mem_assignments
#print axioms rational_counterexample
#print axioms exceptional_spectrum
end KiwiLean.Wave48_7
