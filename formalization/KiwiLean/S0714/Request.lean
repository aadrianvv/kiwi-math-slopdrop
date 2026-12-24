module

public import KiwiLean.S0714.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace KiwiLean.S0714

set_option linter.style.haveILetI false

open RankedOrder

def Conflict {V : Type} [PartialOrder V] (q q' : V × V) : Prop :=
  q.2 ≤ q'.1 ∧ q'.2 ≤ q.1

theorem not_two_fulfillments {V : Type} [PartialOrder V] {k : ℕ}
    {r : Fin k → RankedOrder V} (hr : IsRealizer (· ≤ ·) r)
    {q q' : V × V} (hqq' : Conflict q q') (i : Fin k) :
    ¬((r i).lt q.1 q.2 ∧ (r i).lt q'.1 q'.2) := by
  rintro ⟨hi, hi'⟩
  letI := (r i).order
  have h₁ : (r i).toFun q.1 < (r i).toFun q.2 := hi
  have h₂ : (r i).toFun q.2 ≤ (r i).toFun q'.1 := hr.1 i _ _ hqq'.1
  have h₃ : (r i).toFun q'.1 < (r i).toFun q'.2 := hi'
  have h₄ : (r i).toFun q'.2 ≤ (r i).toFun q.1 := hr.1 i _ _ hqq'.2
  have h : (r i).toFun q.1 < (r i).toFun q.1 := calc
    _ < _ := h₁
    _ ≤ _ := h₂
    _ < _ := h₃
    _ ≤ _ := h₄
  exact lt_irrefl _ h

theorem exists_fulfillment {V : Type} {k : ℕ} {rel : V → V → Prop}
    {r : Fin k → RankedOrder V} (hr : IsRealizer rel r) {a b : V} (hab : ¬rel b a) :
    ∃ i, (r i).lt a b := by
  classical
  by_contra! h
  apply hab
  apply hr.2
  intro i
  letI := (r i).order
  exact le_of_not_gt (h i)

theorem fulfillment_ne_of_conflict {V : Type} [PartialOrder V] {k : ℕ}
    {r : Fin k → RankedOrder V} (hr : IsRealizer (· ≤ ·) r)
    {q q' : V × V} (hqq' : Conflict q q') {i j : Fin k}
    (hi : (r i).lt q.1 q.2) (hj : (r j).lt q'.1 q'.2) : i ≠ j := by
  intro hij
  subst j
  exact not_two_fulfillments hr hqq' i ⟨hi, hj⟩

structure Request (V : Type) [PartialOrder V] where
  pair : V × V
  not_reverse : ¬pair.2 ≤ pair.1

namespace Request

variable {V : Type} [PartialOrder V]

noncomputable def color {k : ℕ} (r : Fin k → RankedOrder V)
    (hr : IsRealizer (· ≤ ·) r) (q : Request V) : Fin k :=
  Classical.choose (exists_fulfillment hr q.not_reverse)

theorem color_spec {k : ℕ} (r : Fin k → RankedOrder V)
    (hr : IsRealizer (· ≤ ·) r) (q : Request V) :
    (r (color r hr q)).lt q.pair.1 q.pair.2 :=
  Classical.choose_spec (exists_fulfillment hr q.not_reverse)

theorem color_ne_of_conflict {k : ℕ} (r : Fin k → RankedOrder V)
    (hr : IsRealizer (· ≤ ·) r) {q q' : Request V}
    (h : Conflict q.pair q'.pair) : color r hr q ≠ color r hr q' :=
  fulfillment_ne_of_conflict hr h (color_spec r hr q) (color_spec r hr q')

end Request

noncomputable def padOrder {V : Type} {k : ℕ} (r : Fin k → RankedOrder V)
    (hk : 0 < k) {l : ℕ} (i : Fin l) : RankedOrder V :=
  r ⟨i.val % k, Nat.mod_lt _ hk⟩

theorem isRealizer_pad {V : Type} {rel : V → V → Prop} {k l : ℕ}
    {r : Fin k → RankedOrder V} (hr : IsRealizer rel r) (hk : 0 < k) (hkl : k ≤ l) :
    IsRealizer rel (padOrder r hk (l := l)) := by
  refine ⟨?_, ?_⟩
  · intro i a b hab
    exact hr.1 _ _ _ hab
  · intro a b hab
    apply hr.2
    intro i
    have h := hab ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩
    simpa [padOrder, Nat.mod_eq_of_lt i.isLt] using h

theorem HasRealizer.pad {V : Type} {rel : V → V → Prop} {k l : ℕ}
    (hr : HasRealizer rel k) (hk : 0 < k) (hkl : k ≤ l) : HasRealizer rel l := by
  obtain ⟨r, hr⟩ := hr
  exact ⟨padOrder r hk (l := l), isRealizer_pad hr hk hkl⟩

theorem realizer_pos {V : Type} {rel : V → V → Prop} {k : ℕ} {a b : V}
    (hr : HasRealizer rel k) (hab : ¬rel a b) : 0 < k := by
  by_contra! hk
  have hk0 : k = 0 := by omega
  obtain ⟨r, hr⟩ := hr
  subst k
  exact hab (hr.2 a b (fun i => Fin.elim0 i))

end KiwiLean.S0714
