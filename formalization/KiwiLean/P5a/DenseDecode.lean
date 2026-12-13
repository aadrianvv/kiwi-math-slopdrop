module

public import KiwiLean.P5a.DenseScanReplay

/-!
# Predictable replay of a sequence of cut records

At boundary `t` each search uses only marks through `t`.  The sentinel
`t + 1` means that the required mark has not yet been seen, so the remaining
labels are inactive.  The spacing is allowed to vary across labels.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseDecode
open Finset MeasureTheory ClockCut

/-- Absolute mark count strictly before the clipped incoming pointer. -/
noncomputable def base (Q : ℕ → ℝ) (s : ℝ) (t p : ℕ) : ℕ :=
  skipped Q s 0 (min p (t + 1))

/-- Count the boundaries preceding the requested mark, stopping at the
current boundary. When no marks are requested the input pointer is retained. -/
noncomputable def advance (Q : ℕ → ℝ) (s : ℝ) (t p q : ℕ) : ℕ :=
  ∑ r ∈ range (t + 1), if r < p ∨ level Q s r + 1 < base Q s t p + q then 1 else 0

/-- Input record of a label, defaulting to no marks. -/
def entry (l : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := l[i]?.getD (0, 0)

noncomputable def pointer (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (l : List (ℕ × ℕ)) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    advance (P i) (s i) t (pointer P s l t i) ((entry l i).1 + (entry l i).2)

noncomputable def start (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (l : List (ℕ × ℕ)) (i t : ℕ) : ℕ :=
  base (P i) (s i) t (pointer P s l t i) + (entry l i).1

def active (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (l : List (ℕ × ℕ)) (i t : ℕ) : Prop :=
  let u := start P s l i t
  pointer P s l t i ≤ t ∧ ClockCut.active (P i) (s i) u (u + (entry l i).2 - 1) t

noncomputable def target (P : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (l : List (ℕ × ℕ)) (i t : ℕ) : ℝ :=
  let u := start P s l i t
  ClockCut.target (P i) (s i) u (u + (entry l i).2 - 1) t

variable {P R : ℕ → ℕ → ℝ} {Q : ℕ → ℝ} {t : ℕ}
    (s : ℕ → ℝ) (l : List (ℕ × ℕ))

section Prefix
variable (h : ∀ i, ∀ r < t, P i r = R i r)
include h

theorem base_prefix (i p : ℕ) : base (P i) (s i) t p = base (R i) (s i) t p := by
  classical
  unfold base skipped
  congr 1
  apply filter_congr
  intro r hr
  exact mark_prefix (h i) (s i) (by have := (mem_Ico.mp hr).2; omega)

theorem pointer_prefix (i : ℕ) : pointer P s l t i = pointer R s l t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pointer, pointer, ih, advance, advance]
    apply sum_congr rfl
    intro r hr
    rw [level_prefix (h i) (s i) (Nat.le_of_lt_succ (mem_range.mp hr)), base_prefix s h]

theorem start_prefix (i : ℕ) : start P s l i t = start R s l i t := by
  rw [start, start, pointer_prefix s l h, base_prefix s h]

theorem active_prefix (i : ℕ) : active P s l i t ↔ active R s l i t := by
  simp only [active, pointer_prefix s l h, start_prefix s l h, ClockCut.active_prefix (h i)]

theorem target_prefix (i : ℕ) : target P s l i t = target R s l i t := by
  simp only [target, start_prefix s l h, ClockCut.target_prefix (h i)]

end Prefix

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ → ℕ → ℝ}
    (hx : ∀ i, ∀ r < t, Measurable (fun ω => X ω i r))

private theorem measurable_at_nat {α : Type*} [MeasurableSpace α]
    (f : Ω → ℕ → α) (hf : ∀ u, Measurable (fun ω => f ω u)) {p : Ω → ℕ}
    (hp : Measurable p) : Measurable (fun ω => f ω (p ω)) := by
  have hm : Measurable (fun z : Ω × ℕ => f z.1 z.2) :=
    measurable_from_prod_countable_left (f := fun z : Ω × ℕ => f z.1 z.2) hf
  exact hm.comp (measurable_id.prodMk hp)

include hx

theorem measurable_base (i : ℕ) {p : Ω → ℕ} (hp : Measurable p) :
    Measurable (fun ω => base (X ω i) (s i) t (p ω)) := by
  refine measurable_at_nat (fun ω u => base (X ω i) (s i) t u) ?_ hp
  · intro u
    classical
    simp only [base, skipped]
    have he (ω : Ω) : ((Ico 0 (min u (t + 1))).filter (mark (X ω i) (s i))).card =
        ∑ r ∈ Ico 0 (min u (t + 1)), if mark (X ω i) (s i) r then 1 else 0 := by
      rw [sum_boole, Nat.cast_id]
    simp_rw [he]
    apply Finset.measurable_fun_sum
    intro r hr
    have hrt : r ≤ t := by have := (mem_Ico.mp hr).2; omega
    exact Measurable.ite (measurable_mark (X := fun ω => X ω i) (hx i) (s i) hrt)
      measurable_const measurable_const

theorem measurable_pointer (i : ℕ) :
    Measurable (fun ω => pointer (X ω) s l t i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [pointer, advance]
    apply Finset.measurable_fun_sum
    intro r hr
    apply Measurable.ite _ measurable_const measurable_const
    have hrt := Nat.le_of_lt_succ (mem_range.mp hr)
    exact (measurableSet_lt measurable_const ih).union (measurableSet_lt
      ((measurable_level (X := fun ω => X ω i) (hx i) (s i) hrt).add_const 1)
      ((measurable_base s hx i ih).add_const _))

theorem measurable_start (i : ℕ) : Measurable (fun ω => start (X ω) s l i t) :=
  (measurable_base s hx i (measurable_pointer s l hx i)).add_const _

theorem measurable_active (i : ℕ) : MeasurableSet {ω | active (X ω) s l i t} := by
  have hu := measurable_start s l hx i
  have hv : Measurable (fun ω => start (X ω) s l i t + (entry l i).2 - 1) :=
    (measurable_of_countable (fun u : ℕ => u + (entry l i).2 - 1)).comp hu
  have hm := measurable_level (X := fun ω => X ω i) (hx i) (s i) le_rfl
  exact (measurableSet_le (measurable_pointer s l hx i) measurable_const).inter
    ((measurableSet_le hu hm).inter (measurableSet_lt hm hv))

theorem measurable_target (i : ℕ) : Measurable (fun ω => target (X ω) s l i t) := by
  refine measurable_at_nat (fun ω u => ClockCut.target (X ω i) (s i) u
    (u + (entry l i).2 - 1) t) ?_ (measurable_start s l hx i)
  intro u
  exact ClockCut.measurable_target (X := fun ω => X ω i) (hx i) (s i) u (u + (entry l i).2 - 1)

end Measurability

section Exclusivity
variable {s l} {i j : ℕ}

theorem target_bounds : 0 ≤ target P s l i t ∧ target P s l i t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem sentinel (hp : pointer P s l t i = t + 1) (hij : i ≤ j) :
    pointer P s l t j = t + 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact hp
  | succ j _ ih =>
    rw [pointer, ih, advance, sum_boole, Nat.cast_id,
      filter_true_of_mem (fun _ hr => Or.inl (mem_range.mp hr)), card_range]

theorem sentinel_of_active (h : ClockCut.Valid (P i) (s i)) (ha : active P s l i t) :
    pointer P s l t (i+1) = t + 1 := by
  have hu := ha.2.2
  unfold start at hu
  rw [pointer, advance, sum_boole, Nat.cast_id, filter_true_of_mem, card_range]
  intro r hr
  have := h.level_mono (Nat.le_of_lt_succ (mem_range.mp hr))
  exact Or.inr (by omega)

/-- Any fixed records, including arbitrary invalid inputs, activate at
most one of the labels with valid clocks at each boundary. -/
theorem active_unique (hi : ClockCut.Valid (P i) (s i)) (hj : ClockCut.Valid (P j) (s j))
    (hai : active P s l i t) (haj : active P s l j t) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hp := haj.1
    rw [sentinel (sentinel_of_active hi hai) h] at hp
    omega
  · exact h
  · have hp := hai.1
    rw [sentinel (sentinel_of_active hj haj) h] at hp
    omega

end Exclusivity
end KiwiLean.P5a.DenseDecode
