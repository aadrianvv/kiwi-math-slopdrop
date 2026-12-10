module
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-! Root counts for actual monic integer polynomials modulo prime powers. -/
@[expose] public section
namespace KiwiLean.AuditA3
open Polynomial Finset

def rootsMod (p k : ℕ) (f : ℤ[X]) : Finset ℕ :=
  (range (p^k)).filter fun x => (p:ℤ)^k ∣ f.eval (x:ℤ)

def rootCount (p k : ℕ) (f : ℤ[X]) : ℕ := (rootsMod p k f).card

theorem rootCount_le (p k : ℕ) (f : ℤ[X]) : rootCount p k f ≤ p^k :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range _)

def Attains (p d k m : ℕ) : Prop := ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧ rootCount p k f = m

noncomputable def maxRoots (p d k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Attains p d k) (p^k)

theorem maxRoots_attained (p d k : ℕ) : ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
    rootCount p k f = maxRoots p d k := by
  classical
  unfold maxRoots
  exact Nat.findGreatest_spec (P := Attains p d k) (rootCount_le p k (X^d))
    ⟨X^d,monic_X_pow d,natDegree_X_pow d,rfl⟩

theorem rootCount_le_maxRoots (p d k : ℕ) (f : ℤ[X]) (hmon : f.Monic) (hdeg : f.natDegree = d) :
    rootCount p k f ≤ maxRoots p d k := by
  classical
  exact Nat.le_findGreatest (P := Attains p d k) (rootCount_le p k f) ⟨f,hmon,hdeg,rfl⟩

noncomputable def mass (p d k : ℕ) : ℚ := (maxRoots p d k : ℚ) / (p : ℚ)^k

def vpFact (p n : ℕ) : ℕ := padicValNat p n.factorial

theorem mass_le_one (p d k : ℕ) (hp : 0 < p) : mass p d k ≤ 1 := by
  obtain ⟨f,_,_,hf⟩ := maxRoots_attained p d k
  rw [mass,div_le_one (by positivity),← hf]
  exact_mod_cast rootCount_le p k f

#print axioms maxRoots_attained
end KiwiLean.AuditA3
