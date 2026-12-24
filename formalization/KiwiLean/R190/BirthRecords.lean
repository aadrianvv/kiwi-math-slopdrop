import KiwiLean.R190.BirthStages
import KiwiLean.R190.FiniteOrdinalColoring

/-!
# R190 §4: finite records along earlier births

A record ends in the singleton label at a zero birth. Each earlier
trace contributes a local label and its dimension. The recursion is
on the ordinal birth while changing levels; the resulting records
form a countable set of finite strings.
-/

set_option autoImplicit false

universe u v

namespace KiwiLean.R190

inductive BirthRecord
  | terminal (color : ℕ)
  | step (color dimension : ℕ) (earlier : BirthRecord)
  deriving DecidableEq

namespace BirthRecord

def dimension : BirthRecord → ℕ
  | .terminal _ => 1
  | .step _ d earlier => earlier.dimension + d

theorem dimension_pos (r : BirthRecord) : 0 < r.dimension := by
  induction r with
  | terminal _ => exact Nat.one_pos
  | step _ _ _ ih => exact ih.trans_le (Nat.le_add_right _ _)

/-- Distinguish terminal and nonterminal symbols in a finite list. -/
def symbols : BirthRecord → List (ℕ ⊕ (ℕ × ℕ))
  | .terminal k => [.inl k]
  | .step k d earlier => .inr (k, d) :: earlier.symbols

theorem symbols_injective : Function.Injective symbols := by
  intro r
  induction r with
  | terminal k =>
    intro t h
    cases t with
    | terminal l => simpa [symbols] using h
    | step l d earlier => simp [symbols] at h
  | step k d earlier ih =>
    intro t h
    cases t with
    | terminal l => simp [symbols] at h
    | step l e prior =>
      simp only [symbols, List.cons.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, same⟩ := h
      rw [ih same]

def code : BirthRecord → ℕ := Encodable.encode ∘ symbols

theorem code_injective : Function.Injective code :=
  Encodable.encode_injective.comp symbols_injective

instance : Countable BirthRecord := ⟨⟨code, code_injective⟩⟩

instance : Inhabited BirthRecord := ⟨.terminal 0⟩

end BirthRecord

/-- The only coloring inputs are the countable bottom stages and the
already colored successor layers. Relative trace witnesses are given
separately from the local colors. -/
structure BirthRecordInputs {P : ℕ → Type u} [∀ n, LE (P n)]
    (S : ContinuousOrdinalStages.{u, v} P) where
  traces : RelativeStageTraces S
  terminal : (n : ℕ) → (S.stage 0 n) ↪ ℕ
  localColoring : (n : ℕ) → (a : Ordinal.{v}) → FiniteOrdinalColoring (S.layer a n)

namespace BirthRecordInputs

variable {P : ℕ → Type u} [∀ n, LE (P n)] {S : ContinuousOrdinalStages.{u, v} P}
variable (I : BirthRecordInputs S)

noncomputable def localPoint (n : ℕ) (x : P n) (nonzero : S.birth n x ≠ 0) :
    S.layer (S.prevBirth n x nonzero) n :=
  ⟨x, S.mem_prev_layer nonzero⟩

noncomputable def localColor (n : ℕ) (x : P n) (nonzero : S.birth n x ≠ 0) : ℕ :=
  (I.localColoring n (S.prevBirth n x nonzero)).color (localPoint n x nonzero)

noncomputable def localDimension (n : ℕ) (x : P n) (nonzero : S.birth n x ≠ 0) : ℕ :=
  (I.localColoring n (S.prevBirth n x nonzero)).dimension (I.localColor n x nonzero)

noncomputable def record (n : ℕ) (x : P n) : BirthRecord :=
  if zero : S.birth n x = 0 then
    .terminal (I.terminal n ⟨x, S.birth_eq_zero_iff.mp zero⟩)
  else
    .step (I.localColor n x zero) (I.localDimension n x zero)
      (record (n + 1) (I.traces.traceNode n x zero))
termination_by S.birth n x
decreasing_by exact I.traces.traceNode_birth_lt zero

theorem record_zero {n : ℕ} {x : P n} (zero : S.birth n x = 0) :
    I.record n x = .terminal (I.terminal n ⟨x, S.birth_eq_zero_iff.mp zero⟩) := by
  rw [record, dite_eq_left zero]

theorem record_nonzero {n : ℕ} {x : P n} (nonzero : S.birth n x ≠ 0) :
    I.record n x = .step (I.localColor n x nonzero) (I.localDimension n x nonzero)
      (I.record (n + 1) (I.traces.traceNode n x nonzero)) := by
  rw [record, dite_eq_right nonzero]

theorem birth_zero_of_record_terminal {n : ℕ} {x : P n} {k : ℕ}
    (isTerminal : I.record n x = .terminal k) : S.birth n x = 0 := by
  by_contra nonzero
  rw [I.record_nonzero nonzero] at isTerminal
  cases isTerminal

theorem birth_ne_zero_of_record_step {n : ℕ} {x : P n} {k d : ℕ} {prior : BirthRecord}
    (isStep : I.record n x = .step k d prior) : S.birth n x ≠ 0 := by
  intro zero
  rw [I.record_zero zero] at isStep
  cases isStep

theorem terminal_unique {n : ℕ} {x y : P n} {k : ℕ}
    (xTerminal : I.record n x = .terminal k) (yTerminal : I.record n y = .terminal k) : x = y := by
  have xZero := I.birth_zero_of_record_terminal xTerminal
  have yZero := I.birth_zero_of_record_terminal yTerminal
  rw [I.record_zero xZero] at xTerminal
  rw [I.record_zero yZero] at yTerminal
  have same := (BirthRecord.terminal.inj xTerminal).trans (BirthRecord.terminal.inj yTerminal).symm
  exact congrArg Subtype.val ((I.terminal n).injective same)

/-- The label, dimension and recursive predecessor obtained from a
record's step constructor. -/
theorem step_fields {n : ℕ} {x : P n} {k d : ℕ} {prior : BirthRecord}
    (isStep : I.record n x = .step k d prior) :
    I.localColor n x (I.birth_ne_zero_of_record_step isStep) = k ∧
      I.localDimension n x (I.birth_ne_zero_of_record_step isStep) = d ∧
      I.record (n + 1) (I.traces.traceNode n x (I.birth_ne_zero_of_record_step isStep)) = prior := by
  have unfolded := I.record_nonzero (I.birth_ne_zero_of_record_step isStep)
  exact BirthRecord.step.inj (unfolded.symm.trans isStep)

theorem step_dimension_pos {n : ℕ} {x : P n} {k d : ℕ} {prior : BirthRecord}
    (isStep : I.record n x = .step k d prior) : 0 < d := by
  rw [← (I.step_fields isStep).2.1]
  exact (I.localColoring n _).positive _

end BirthRecordInputs
end KiwiLean.R190
