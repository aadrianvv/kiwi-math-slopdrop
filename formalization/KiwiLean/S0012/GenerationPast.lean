import KiwiLean.S0012.Generation
import KiwiLean.S0012.FreshSelection

/-! A legal generation is known before any coordinates at the same or
greater depth have been exposed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

abbrev beforeLevel (n : ℕ) : Set Address := {w | w.length < n}
abbrev exactLevel (n : ℕ) : Set Address := {w | w.length = n}

theorem level_eq_of_agree {n : ℕ} {T U : Tree} (h : EqOn T U (beforeLevel n)) :
    level T n = level U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun v hv => h (show v ∈ beforeLevel (n+1) from Nat.lt_succ_of_lt hv))
    simp only [level,he]
    apply Finset.biUnion_congr rfl
    intro v hv
    have hl := ((mem_level U n v).mp hv).1
    rw [h (show v∈beforeLevel (n+1) from hl ▸ Nat.lt_succ_self _)]

theorem measurable_level (n : ℕ) : Measurable (fun T => level T n) :=
  measurable_to_countable' (fun s => measurableSet_level_eq n s)

theorem measurable_level_past (n : ℕ) : Measurable[coords (beforeLevel n)] (fun T => level T n) :=
  measurable_of_reads_only (measurable_level n) (fun _ _ h => level_eq_of_agree h)

#print axioms measurable_level_past
end
end KiwiLean.S0012
