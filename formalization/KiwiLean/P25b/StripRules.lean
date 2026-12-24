import KiwiLean.P25b.Strip
import KiwiLean.P25b.HistoryRepeat

/-! R408 §6. Local stopping predicates at a fixed stage. -/

namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)} {N : ℕ}

def AllNodes (R : Picture Q N → Prop) : Picture Q N → Prop
  | t@(.tip _ _ _) => R t
  | t@(.pass _ _ x) | t@(.gate _ _ x) => R t ∧ AllNodes R x
  | t@(.fork _ _ x y) => R t ∧ AllNodes R x ∧ AllNodes R y

def GateLE (k : ℕ) : Picture Q N → Prop
  | .gate a _ _ => a.level.val ≤ k
  | _ => True

def Reducible : Picture Q N → Prop
  | .pass a _ (.pass b _ t) => min a.level t.top.level ≤ b.level
  | _ => False

def Eligible (k : ℕ) (x : Picture Q N) :=
  ∃ (y z u : Picture Q N) (L M R : Context P) (e : Products P),
    Strip k x y L ∧ Strip k y z M ∧ Strip k z u R ∧ x.top.level.val = k ∧
    x.top = y.top ∧ y.top = z.top ∧ z.top = u.top ∧
    y.branches < x.branches ∧ z.branches < y.branches ∧ u.branches < z.branches ∧
    Context.prod L = e ∧ Context.prod M = e ∧ Context.prod R = e ∧ e * e = e

variable {R : Picture Q N → Prop} {x y : Picture Q N} {k : ℕ} {L : Context P}

theorem AllNodes.here (h : AllNodes R x) : R x := by
  cases x with
  | tip => exact h
  | _ => exact h.1

theorem Strip.all (s : Strip k x y L) (h : AllNodes R x) : AllNodes R y := by
  induction s with
  | nil => exact h
  | pass _ _ ih => exact ih h.2
  | left _ _ ih => exact ih h.2.1
  | right _ _ ih => exact ih h.2.2

#print axioms Strip.all
end KiwiLean.P25b.Surgery.Picture
