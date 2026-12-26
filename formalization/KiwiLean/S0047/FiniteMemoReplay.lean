import Mathlib.Data.List.Basic

/-! A certificate for a recursion over a list can reuse any checked nodes, while evaluating
a lookup miss by the original evaluator. Full tables, unique encodings and topological sorting
are not assumptions. The only necessary fact about the recurrence is that recursive reads
at a nonempty argument use its proper tail. -/
namespace KiwiLean.S0047.FiniteMemoReplay

universe u v w

def read {A : Type u} {B : Type v} {Z : Type w} (T : A → List B → Option Z)
    (F : A → List B → Z) (a : A) (c : List B) : Z := (T a c).getD (F a c)

theorem sound {A : Type u} {B : Type v} {Z : Type w}
    (T : A → List B → Option Z) (F : A → List B → Z)
    (step : (A → List B → Z) → A → List B → Z)
    (evaluate : ∀ a c, step F a c = F a c)
    (initial : ∀ G a, step G a [] = step F a [])
    (locality : ∀ G a b s, (∀ a', G a' s = F a' s) → step G a (b :: s) = step F a (b :: s))
    (checked : ∀ a c z, T a c = some z → step (read T F) a c = z) :
    read T F = F := by
  funext a c
  induction c generalizing a with
  | nil =>
    cases h : T a [] with
    | none => simp [read,h]
    | some z =>
      change (T a []).getD (F a []) = _
      rw [h, Option.getD_some, ← checked _ _ _ h, initial, evaluate]
  | cons b s ih =>
    cases h : T a (b :: s) with
    | none => simp [read,h]
    | some z =>
      change (T a (b :: s)).getD (F a (b :: s)) = _
      rw [h, Option.getD_some, ← checked _ _ _ h, locality _ _ _ _ ih, evaluate]

#print axioms sound
end KiwiLean.S0047.FiniteMemoReplay
