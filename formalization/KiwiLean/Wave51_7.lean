module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-! Wave 51.7: transfer between the real interval and its quarter grid.
The finite no-coloring premise is separate from the Lean theorem below. -/
@[expose] public section

namespace KiwiLean.Wave51_7

def RealSchurFree (color : ℝ → Fin 4) : Prop :=
  ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x + y ≤ 41 →
    color x = color y → color x ≠ color (x + y)

/-- Same test as the quarter-grid replay: the largest endpoint is the sum,
and repeated summands are allowed. -/
def QuarterSchurFree (color : ℕ → Fin 4) : Prop :=
  ∀ a b : ℕ, 4 ≤ a → 4 ≤ b → a + b ≤ 164 →
    color a = color b → color a ≠ color (a + b)

theorem quarter_restriction (color : ℝ → Fin 4) (h : RealSchurFree color) :
    QuarterSchurFree (fun a => color ((a : ℝ) / 4)) := by
  intro a b ha hb hab hc hsum
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (a : ℝ) + (b : ℝ) ≤ 164 := by exact_mod_cast hab
  have hadd : (↑(a + b) : ℝ) / 4 = (a : ℝ) / 4 + (b : ℝ) / 4 := by
    push_cast
    linarith
  exact h _ _ (by linarith) (by linarith) (by linarith) hc (by simpa only [hadd] using hsum)

/-- The replay's 161 vertices, exactly the integers from 4 through 164. -/
def QuarterPoint := {a : ℕ // 4 ≤ a ∧ a ≤ 164}

def FiniteQuarterSchurFree (color : QuarterPoint → Fin 4) : Prop :=
  ∀ a b : QuarterPoint, ∀ h : a.val + b.val ≤ 164,
    color a = color b → color a ≠ color ⟨a.val + b.val, ⟨by have := a.property.1; omega, h⟩⟩

theorem quarter_colorability_iff :
    (∃ color : ℕ → Fin 4, QuarterSchurFree color) ↔
      (∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) := by
  constructor
  · rintro ⟨color, hc⟩
    exact ⟨fun a => color a.val, fun a b h => hc a.val b.val a.property.1 b.property.1 h⟩
  · rintro ⟨color, hc⟩
    let extension (a : ℕ) : Fin 4 := if ha : 4 ≤ a ∧ a ≤ 164 then color ⟨a, ha⟩ else 0
    refine ⟨extension, ?_⟩
    intro a b ha hb hab
    have h₁ : 4 ≤ a ∧ a ≤ 164 := ⟨ha, by omega⟩
    have h₂ : 4 ≤ b ∧ b ≤ 164 := ⟨hb, by omega⟩
    have h₃ : 4 ≤ a + b ∧ a + b ≤ 164 := ⟨by omega, hab⟩
    simpa only [extension, dite_eq_left h₁, dite_eq_left h₂, dite_eq_left h₃] using
      hc ⟨a, h₁⟩ ⟨b, h₂⟩ hab

/-- External replay interface: a certified finite obstruction implies the
continuous upper bound. This theorem does not prove its finite premise. -/
theorem real_obstruction_of_quarter_obstruction
    (certificate : ¬ ∃ color : QuarterPoint → Fin 4, FiniteQuarterSchurFree color) :
    ¬ ∃ color : ℝ → Fin 4, RealSchurFree color := by
  rintro ⟨color, hc⟩
  exact certificate (quarter_colorability_iff.mp ⟨_, quarter_restriction color hc⟩)

#print axioms quarter_restriction
#print axioms real_obstruction_of_quarter_obstruction

end KiwiLean.Wave51_7
