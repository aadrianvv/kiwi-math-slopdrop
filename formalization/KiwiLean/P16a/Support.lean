module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Prime supports and the Erdős–Straus function. The quantifiers in `Forces`
put the prescribed size before the choice of the family of integers.
-/

@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

/-- All members of A whose prime divisors belong to P. -/
def supported (A P : Finset ℕ) : Finset ℕ := A.filter fun x ↦ x.primeFactors ⊆ P

/-- Exactly r primes support strictly more than r members of A. -/
def Witness (A : Finset ℕ) (r : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = r ∧ (∀ p ∈ P, p.Prime) ∧ r < (supported A P).card

/-- The same r works for every k-element subset of [1,n]. -/
def Forces (k n r : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → A.card = k → Witness A r

/-- The least common witness size. We use this for π(n) < k, when the
set of possible sizes is nonempty by `forces_primeCounting`. -/
noncomputable def f (k n : ℕ) : ℕ := sInf {r | Forces k n r}

variable {A B P Q : Finset ℕ} {k l n r x p : ℕ}

@[simp] lemma mem_supported : x ∈ supported A P ↔ x ∈ A ∧ x.primeFactors ⊆ P :=
  mem_filter

lemma supported_mono (h : A ⊆ B) (h' : P ⊆ Q) : supported A P ⊆ supported B Q :=
  fun _ hx ↦ mem_supported.mpr ⟨h (mem_supported.mp hx).1, (mem_supported.mp hx).2.trans h'⟩

lemma primeFactors_subset (hA : A ⊆ Icc 1 n) (hx : x ∈ A) :
    x.primeFactors ⊆ Nat.primesLE n := by
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (hA hx)).2,
    Nat.prime_of_mem_primeFactors hp⟩

/-- Pad a set of primes alone, with no assertion about new supported integers. -/
lemma pad_primes (hP : ∀ p ∈ P, p.Prime) (hr : P.card ≤ r) :
    ∃ Q : Finset ℕ, P ⊆ Q ∧ Q.card = r ∧ ∀ p ∈ Q, p.Prime := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨P, Subset.rfl, rfl, hP⟩
  | succ r _ ih =>
    obtain ⟨Q,hQ,hcard,hprime⟩ := ih
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (Q.sup id + 1)
    have hne : p ∉ Q := fun h ↦ (Nat.not_lt_of_le (le_sup (f := id) h)) hp
    refine ⟨insert p Q, hQ.trans (subset_insert _ _), by rw [card_insert_of_notMem hne, hcard], ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact hpr
    · exact hprime _ h

/-- Equivalent formulation by taking r+1 members and counting the distinct
prime divisors in their union. -/
theorem witness_iff :
    Witness A r ↔ ∃ B ⊆ A, B.card = r+1 ∧ (B.biUnion Nat.primeFactors).card ≤ r := by
  constructor
  · rintro ⟨P,rfl,_,hc⟩
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hc
    exact ⟨B, hB.trans (filter_subset _ _), hb, card_le_card (biUnion_subset.mpr fun x hx ↦
      (mem_supported.mp (hB hx)).2)⟩
  · rintro ⟨B,hB,hb,hc⟩
    have hp : ∀ p ∈ B.biUnion Nat.primeFactors, p.Prime := by
      intro p h
      obtain ⟨_,_,hx⟩ := mem_biUnion.mp h
      exact Nat.prime_of_mem_primeFactors hx
    obtain ⟨P,hP,hcard,hprime⟩ := pad_primes hp hc
    have hs : B ⊆ supported A P := fun x hx ↦
      mem_supported.mpr ⟨hB hx, biUnion_subset.mp hP x hx⟩
    exact ⟨P,hcard,hprime,lt_of_lt_of_le (by omega) (card_le_card hs)⟩

theorem forces_primeCounting (hk : π n < k) : Forces k n (π n) := by
  intro A hA ha
  have hs : A ⊆ supported A (Nat.primesLE n) :=
    fun _ hx ↦ mem_supported.mpr ⟨hx, primeFactors_subset hA hx⟩
  exact ⟨Nat.primesLE n, Nat.primesLE_card_eq_primeCounting n,
    fun _ hp ↦ Nat.prime_of_mem_primesLE hp, (hk.trans_eq ha.symm).trans_le (card_le_card hs)⟩

theorem f_spec (hk : π n < k) : Forces k n (f k n) :=
  Nat.sInf_mem (s := {r | Forces k n r}) ⟨π n, forces_primeCounting hk⟩

theorem f_le (h : Forces k n r) : f k n ≤ r := Nat.sInf_le (s := {r | Forces k n r}) h

theorem f_le_primeCounting (hk : π n < k) : f k n ≤ π n := f_le (forces_primeCounting hk)

theorem f_minimal (hk : π n < k) : IsLeast {r | Forces k n r} (f k n) :=
  ⟨f_spec hk, fun _ h ↦ f_le h⟩

theorem Forces.mono (h : Forces k n r) (hkl : k ≤ l) : Forces l n r := by
  intro A hA ha
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (hkl.trans_eq ha.symm)
  obtain ⟨P,hP,hprime,hc⟩ := h B (hB.trans hA) hb
  exact ⟨P,hP,hprime,hc.trans_le (card_le_card (supported_mono hB Subset.rfl))⟩

theorem f_antitone (hk : π n < k) (hkl : k ≤ l) : f l n ≤ f k n :=
  f_le ((f_spec hk).mono hkl)

theorem f_pos (hk : π n < k) (hkn : k < n) : 0 < f k n := by
  have hc : k ≤ #(Icc 2 n) := by rw [Nat.card_Icc]; omega
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hc
  by_contra! h
  have hz : f k n = 0 := by omega
  have hw := f_spec hk A (hA.trans (Icc_subset_Icc (by decide) le_rfl)) ha
  rw [hz] at hw
  obtain ⟨P,hP,_,hs⟩ := hw
  obtain ⟨x,hx⟩ := card_pos.mp hs
  obtain ⟨hxa,hxp⟩ := mem_supported.mp hx
  have hx0 := Nat.primeFactors_eq_empty.mp (subset_empty.mp (card_eq_zero.mp hP ▸ hxp))
  have := (mem_Icc.mp (hA hxa)).1
  omega

end KiwiLean.P16a
