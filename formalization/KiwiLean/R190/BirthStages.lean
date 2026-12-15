import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Least birth stages and earlier trace nodes for R190, §4

This works with any continuous increasing ordinal stages covering
the levels. Actual stages made from a least closed hull come from
another module. The relation describing containment in the next
level is explicit, so the comparison uses the genuine trace, not
a monotonicity assumption on the choice of trace nodes.
-/

set_option autoImplicit false

universe u v

namespace KiwiLean.R190

open Set Order

structure ContinuousOrdinalStages (P : ℕ → Type u) where
  stage : Ordinal.{v} → (n : ℕ) → Set (P n)
  monotone : ∀ n, Monotone (fun a => stage a n)
  covers : ∀ n (x : P n), ∃ a, x ∈ stage a n
  continuous : ∀ n {a : Ordinal.{v}}, IsSuccLimit a →
    ∀ {x : P n}, x ∈ stage a n → ∃ b < a, x ∈ stage b n

namespace ContinuousOrdinalStages

variable {P : ℕ → Type u} (S : ContinuousOrdinalStages.{u, v} P)

/-- The new points at successor stage of a, relative to stage a. -/
def layer (a : Ordinal.{v}) (n : ℕ) : Set (P n) :=
  S.stage (succ a) n \ S.stage a n

/-- The first stage at which a given point is present. -/
noncomputable def birth (n : ℕ) (x : P n) : Ordinal.{v} :=
  WellFoundedLT.min {a | x ∈ S.stage a n} (S.covers n x)

theorem mem_birth (n : ℕ) (x : P n) : x ∈ S.stage (S.birth n x) n :=
  wellFounded_lt.min_mem {a : Ordinal.{v} | x ∈ S.stage a n} (S.covers n x)

theorem birth_le_of_mem {n : ℕ} {x : P n} {a : Ordinal.{v}} (mem : x ∈ S.stage a n) :
    S.birth n x ≤ a :=
  le_of_not_gt (wellFounded_lt.not_lt_min {b | x ∈ S.stage b n} mem)

theorem mem_of_birth_le {n : ℕ} {x : P n} {a : Ordinal.{v}} (le : S.birth n x ≤ a) :
    x ∈ S.stage a n :=
  S.monotone n le (S.mem_birth n x)

theorem birth_eq_zero_iff {n : ℕ} {x : P n} : S.birth n x = 0 ↔ x ∈ S.stage 0 n :=
  ⟨fun eq => S.mem_of_birth_le eq.le, fun mem => (S.birth_le_of_mem mem).antisymm zero_le⟩

theorem birth_eq_succ_iff_mem_layer {n : ℕ} {x : P n} {a : Ordinal.{v}} :
    S.birth n x = succ a ↔ x ∈ S.layer a n := by
  constructor
  · intro eq
    refine ⟨S.mem_of_birth_le eq.le, ?_⟩
    intro mem
    have le := S.birth_le_of_mem mem
    rw [eq] at le
    exact (not_le_of_gt (lt_succ a)) le
  · intro mem
    have le := S.birth_le_of_mem mem.1
    have notLe : ¬ S.birth n x ≤ a := fun xLe => mem.2 (S.mem_of_birth_le xLe)
    exact le.antisymm (succ_le_iff.mpr (lt_of_not_ge notLe))

theorem exists_prev_of_birth_ne_zero {n : ℕ} {x : P n} (nonzero : S.birth n x ≠ 0) :
    ∃ a : Ordinal.{v}, S.birth n x = succ a := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (S.birth n x) with zero | ⟨a, succEq⟩ | limit
  · exact (nonzero zero).elim
  · exact ⟨a, succEq.symm⟩
  · obtain ⟨a, less, xIn⟩ := S.continuous n limit (S.mem_birth n x)
    exact (not_lt_of_ge (S.birth_le_of_mem xIn) less).elim

/-- Predecessor of a nonzero birth. Dependence on the nonzero proof is
irrelevant. -/
noncomputable def prevBirth (n : ℕ) (x : P n) (nonzero : S.birth n x ≠ 0) : Ordinal.{v} :=
  Classical.choose (S.exists_prev_of_birth_ne_zero nonzero)

theorem birth_eq_succ_prev {n : ℕ} {x : P n} (nonzero : S.birth n x ≠ 0) :
    S.birth n x = succ (S.prevBirth n x nonzero) :=
  Classical.choose_spec (S.exists_prev_of_birth_ne_zero nonzero)

theorem mem_prev_layer {n : ℕ} {x : P n} (nonzero : S.birth n x ≠ 0) :
    x ∈ S.layer (S.prevBirth n x nonzero) n :=
  (S.birth_eq_succ_iff_mem_layer).mp (S.birth_eq_succ_prev nonzero)

end ContinuousOrdinalStages

/-- Each point can be represented on the next level by a node already
at the earlier stage, with its membership relation restricted to the
old points recording exactly the principal lower set. -/
structure RelativeStageTraces {P : ℕ → Type u} [∀ n, LE (P n)]
    (S : ContinuousOrdinalStages.{u, v} P) where
  contains : ∀ n, P n → P (n + 1) → Prop
  inclusion : ∀ n {D E : P (n + 1)}, D ≤ E → ∀ x, contains n x D → contains n x E
  exists_trace : ∀ n a (x : P n), ∃ D ∈ S.stage a (n + 1), contains n x D ∧
    ∀ z ∈ S.stage a n, (contains n z D ↔ z ≤ x)

namespace RelativeStageTraces

variable {P : ℕ → Type u} [∀ n, LE (P n)] {S : ContinuousOrdinalStages.{u, v} P}
variable (T : RelativeStageTraces S)

/-- Choose the earlier-stage trace at the predecessor of a nonzero birth. -/
noncomputable def traceNode (n : ℕ) (x : P n) (nonzero : S.birth n x ≠ 0) : P (n + 1) :=
  Classical.choose (T.exists_trace n (S.prevBirth n x nonzero) x)

theorem traceNode_spec {n : ℕ} {x : P n} (nonzero : S.birth n x ≠ 0) :
    T.traceNode n x nonzero ∈ S.stage (S.prevBirth n x nonzero) (n + 1) ∧
      T.contains n x (T.traceNode n x nonzero) ∧
      ∀ z ∈ S.stage (S.prevBirth n x nonzero) n,
        (T.contains n z (T.traceNode n x nonzero) ↔ z ≤ x) :=
  Classical.choose_spec (T.exists_trace n (S.prevBirth n x nonzero) x)

theorem traceNode_birth_lt {n : ℕ} {x : P n} (nonzero : S.birth n x ≠ 0) :
    S.birth (n + 1) (T.traceNode n x nonzero) < S.birth n x := by
  rw [S.birth_eq_succ_prev nonzero]
  exact (S.birth_le_of_mem (T.traceNode_spec nonzero).1).trans_lt (lt_succ _)

/-- Across different births, comparison of the two trace nodes forces
comparison of the original points (manuscript (3)). -/
theorem le_of_traceNode_le_of_birth_lt {n : ℕ} {x y : P n}
    (xNonzero : S.birth n x ≠ 0) (yNonzero : S.birth n y ≠ 0)
    (earlier : S.birth n x < S.birth n y)
    (traceLE : T.traceNode n x xNonzero ≤ T.traceNode n y yNonzero) : x ≤ y := by
  have inEarlier : x ∈ S.stage (S.prevBirth n y yNonzero) n := by
    apply S.mem_of_birth_le
    rw [S.birth_eq_succ_prev yNonzero] at earlier
    exact lt_succ_iff.mp earlier
  have inYTrace := T.inclusion n traceLE x (T.traceNode_spec xNonzero).2.1
  exact ((T.traceNode_spec yNonzero).2.2 x inEarlier).mp inYTrace

end RelativeStageTraces
end KiwiLean.R190
