module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! The sum coloring and its unique extension from quintics to sextics. -/

@[expose] public section
namespace KiwiLean.Audit2_3

open Finset

/-- Each variable label contributes its multiplicity to the sum coloring. -/
def color {α : Type*} [AddCommMonoid α] {r : ℕ} (m : Sym α r) : α :=
  (m : Multiset α).sum

variable (n : ℕ) [NeZero n]

/-- The degree-six monomials of color one. -/
def colorClass : Finset (Sym (ZMod n) 6) :=
  univ.filter (fun m => color m = 1)

@[simp] theorem mem_colorClass {m : Sym (ZMod n) 6} :
    m ∈ colorClass n ↔ color m = 1 := by
  simp [colorClass]

/-- The only variable that can be appended to obtain color one has label
one minus the original color. -/
def colorExtension (q : Sym (ZMod n) 5) : Sym (ZMod n) 6 :=
  Sym.cons (1 - color q) q

theorem colorExtension_mem (q : Sym (ZMod n) 5) : colorExtension n q ∈ colorClass n := by
  rw [mem_colorClass]
  change ((1-color q) ::ₘ (q : Multiset (ZMod n))).sum = _
  rw [Multiset.sum_cons]
  exact sub_add_cancel _ _

omit [NeZero n] in
theorem colorExtension_le (q : Sym (ZMod n) 5) :
    (q : Multiset (ZMod n)) ≤ (colorExtension n q : Multiset (ZMod n)) :=
  Multiset.le_cons_self _ _

theorem colorExtension_eq {q : Sym (ZMod n) 5} {m : Sym (ZMod n) 6}
    (hc : m ∈ colorClass n) (hq : (q : Multiset (ZMod n)) ≤ m) :
    m = colorExtension n q := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hq
  have hcard := congrArg Multiset.card hu
  simp only [Multiset.card_add, Sym.card_coe] at hcard
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (show u.card = 1 by omega)
  have ha : color q + a = 1 := by
    have hh := (mem_colorClass n).mp hc
    simpa [color, hu, Multiset.sum_add] using hh
  have ha' : a = 1 - color q :=
    (eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using ha))
  apply Sym.ext
  rw [hu, ha', add_comm]
  rfl

/-- Every quintic divides exactly one color-one sextic. -/
theorem colorClass_unique_extension (q : Sym (ZMod n) 5) :
    ∃! m : Sym (ZMod n) 6, m ∈ colorClass n ∧ (q : Multiset (ZMod n)) ≤ m :=
  ⟨colorExtension n q, ⟨colorExtension_mem n q, colorExtension_le n q⟩,
    fun _ h => colorExtension_eq n h.1 h.2⟩

/-- The indicator of the coprimality condition. -/
def residueUnitFlag (k n : ℕ) : ℕ := if k.Coprime n then 1 else 0

omit [NeZero n] in
theorem residueUnitFlag_two :
    residueUnitFlag 2 n = if 2 ∣ n then 0 else 1 := by
  by_cases h : 2 ∣ n <;>
    simp [residueUnitFlag, (show Nat.Prime 2 by decide).coprime_iff_not_dvd, h]

omit [NeZero n] in
theorem residueUnitFlag_three :
    residueUnitFlag 3 n = if 3 ∣ n then 0 else 1 := by
  by_cases h : 3 ∣ n <;>
    simp [residueUnitFlag, (show Nat.Prime 3 by decide).coprime_iff_not_dvd, h]

omit [NeZero n] in
theorem residueUnitFlag_six :
    residueUnitFlag 6 n = residueUnitFlag 2 n * residueUnitFlag 3 n := by
  have h6 : Nat.Coprime 6 n ↔ Nat.Coprime 2 n ∧ Nat.Coprime 3 n :=
    Nat.coprime_mul_iff_left (m := 2) (n := 3)
  simp only [residueUnitFlag]
  by_cases h2 : Nat.Coprime 2 n
  · by_cases h3 : Nat.Coprime 3 n
    · rw [ite_eq_left (h6.mpr ⟨h2,h3⟩), ite_eq_left h2, ite_eq_left h3]
    · rw [ite_eq_right (fun h => h3 (h6.mp h).2), ite_eq_left h2, ite_eq_right h3]
  · rw [ite_eq_right (fun h => h2 (h6.mp h).1), ite_eq_right h2, Nat.zero_mul]

omit [NeZero n] in
theorem existsUnique_mul_eq_one (k : ℕ) (hk : k.Coprime n) :
    ∃! x : ZMod n, (k : ZMod n)*x = 1 := by
  have hu := (ZMod.isUnit_iff_coprime k n).mpr hk
  obtain ⟨u, hu'⟩ := hu
  have h1 : (k : ZMod n) * (↑u⁻¹ : ZMod n) = 1 := hu' ▸ u.mul_inv
  exact ⟨↑u⁻¹, h1, fun x hx =>
    (show IsUnit (k : ZMod n) from ⟨u,hu'⟩).mul_right_injective (hx.trans h1.symm)⟩

omit [NeZero n] in
theorem coprime_of_mul_eq_one {k : ℕ} {x : ZMod n} (hx : (k : ZMod n)*x = 1) :
    k.Coprime n := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  exact ⟨⟨k,x,hx,(mul_comm _ _).trans hx⟩,rfl⟩

omit [NeZero n] in
theorem card_mul_eq_one (k : ℕ) :
    Nat.card {x : ZMod n // (k : ZMod n)*x=1} = residueUnitFlag k n := by
  by_cases hk : k.Coprime n
  · obtain ⟨x,hx,hu⟩ := existsUnique_mul_eq_one n k hk
    rw [residueUnitFlag, ite_eq_left hk, Nat.card_eq_one_iff_exists]
    exact ⟨⟨x,hx⟩, fun y => Subtype.ext (hu y.val y.property)⟩
  · let _ : IsEmpty {x : ZMod n // (k : ZMod n)*x=1} :=
      ⟨fun x => hk (coprime_of_mul_eq_one n x.property)⟩
    simp [residueUnitFlag, hk]

#print axioms colorClass_unique_extension

end KiwiLean.Audit2_3
