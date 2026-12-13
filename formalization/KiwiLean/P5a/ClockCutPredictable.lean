module

public import KiwiLean.P5a.ClockCutFraction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Decoding a clock cut from its two threshold indices

For fixed indices u and v the decoder knows whether the cut is active,
and its current target, using only observations strictly before t. The
interval that led to the choice of indices need not be predictable. -/

@[expose] public section
namespace KiwiLean.P5a.ClockCut
open Finset MeasureTheory

/-- The lower index is inclusive and the upper index is exclusive. -/
def active (P : ℕ → ℝ) (s : ℝ) (u v t : ℕ) : Prop :=
  u ≤ level P s t ∧ level P s t < v

open Classical in
/-- At most one summand is nonzero for a valid clock, by mark uniqueness. -/
noncomputable def startMass (P : ℕ → ℝ) (s : ℝ) (u t : ℕ) : ℝ :=
  ∑ r ∈ range (t + 1), if mark P s r ∧ level P s r = u then mass P r else 0

/-- Target fraction decoded from two fixed threshold indices. -/
noncomputable def target (P : ℕ → ℝ) (s : ℝ) (u v t : ℕ) : ℝ :=
  clip ((mass P t - startMass P s u t) / ((v - u : ℕ) * s))

variable {P Q : ℕ → ℝ} {s : ℝ} {i j t : ℕ}

namespace Valid
variable (h : Valid P s)
include h

theorem startMass_eq (hi : mark P s i) (hit : i ≤ t) :
    startMass P s (level P s i) t = mass P i := by
  classical
  unfold startMass
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hit)), ite_eq_left ⟨hi, rfl⟩]
  intro b _ hbi
  exact ite_eq_right fun hb => hbi (h.mark_unique hb.1 hi hb.2)

/-- A cut with no mark or a single mark has equal endpoint indices, and
hence is decoded as empty. -/
theorem active_iff (i j t : ℕ) :
    active P s (level P s (first P s i j)) (level P s (last P s i j)) t ↔
      t ∈ cut P s i j := by
  by_cases hm : (marks P s i j).Nonempty
  · rw [cut, mem_Ico]
    have h₁ := (mem_marks.mp (first_mem hm)).2
    have h₂ := (mem_marks.mp (last_mem hm)).2
    constructor
    · intro ht
      exact ⟨le_of_not_gt fun hlt => (h.level_before_mark h₁ hlt).not_ge ht.1,
        lt_of_not_ge fun hle => ht.2.not_ge (h.level_mono hle)⟩
    · exact fun ht => ⟨h.level_mono ht.1, h.level_before_mark h₂ ht.2⟩
  · simp only [active, cut, mem_Ico, first, last, dite_eq_right hm]
    omega

theorem target_eq (ht : t ∈ cut P s i j) :
    target P s (level P s (first P s i j)) (level P s (last P s i j)) t =
      fraction P s i j t := by
  have h₁ := (mem_marks.mp (first_mem (marks_of_mem_cut ht))).2
  rw [target, h.startMass_eq h₁ (mem_Ico.mp ht).1]
  rfl

end Valid

theorem mass_prefix (hp : ∀ r < t, P r = Q r) {b : ℕ} (hb : b ≤ t) : mass P b = mass Q b :=
  sum_congr rfl fun r hr => hp r ((mem_range.mp hr).trans_le hb)

theorem level_prefix (hp : ∀ r < t, P r = Q r) (s : ℝ) {b : ℕ} (hb : b ≤ t) :
    level P s b = level Q s b := by rw [level, level, mass_prefix hp hb]

theorem mark_prefix (hp : ∀ r < t, P r = Q r) (s : ℝ) {b : ℕ} (hb : b ≤ t) :
    mark P s b ↔ mark Q s b := by
  rw [mark, mark, level_prefix hp s hb, level_prefix hp s (show b - 1 ≤ t by omega)]

theorem active_prefix (hp : ∀ r < t, P r = Q r) (s : ℝ) (u v : ℕ) :
    active P s u v t ↔ active Q s u v t := by
  rw [active, active, level_prefix hp s le_rfl]

theorem target_prefix (hp : ∀ r < t, P r = Q r) (s : ℝ) (u v : ℕ) :
    target P s u v t = target Q s u v t := by
  have he : startMass P s u t = startMass Q s u t := by
    refine sum_congr rfl fun b hb => ?_
    have hbt := Nat.le_of_lt_succ (mem_range.mp hb)
    by_cases h : mark P s b ∧ level P s b = u
    · have hq : mark Q s b ∧ level Q s b = u :=
        ⟨(mark_prefix hp s hbt).mp h.1, (level_prefix hp s hbt).symm.trans h.2⟩
      rw [ite_eq_left h, ite_eq_left hq, mass_prefix hp hbt]
    · have hq : ¬(mark Q s b ∧ level Q s b = u) :=
        fun h₁ => h ⟨(mark_prefix hp s hbt).mpr h₁.1, (level_prefix hp s hbt).trans h₁.2⟩
      rw [ite_eq_right h, ite_eq_right hq]
  rw [target, target, mass_prefix hp le_rfl, he]

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℕ → ℝ}
    (hx : ∀ r < t, Measurable (fun ω => X ω r))
include hx

theorem measurable_mass {b : ℕ} (hb : b ≤ t) : Measurable (fun ω => mass (X ω) b) :=
  Finset.measurable_fun_sum (range b) fun r hr => hx r ((mem_range.mp hr).trans_le hb)

theorem measurable_level (s : ℝ) {b : ℕ} (hb : b ≤ t) :
    Measurable (fun ω => level (X ω) s b) :=
  Nat.floor_mono.measurable.comp ((measurable_mass hx hb).div_const s)

theorem measurable_mark (s : ℝ) {b : ℕ} (hb : b ≤ t) :
    MeasurableSet {ω | mark (X ω) s b} := by
  cases b with
  | zero => simp
  | succ b =>
    simp only [mark_succ]
    exact measurableSet_lt (measurable_level hx s (by omega)) (measurable_level hx s hb)

/-- Predictability for each fixed pair of threshold indices. The measurable
space on Ω can be taken to be the information at boundary t. -/
theorem measurable_active (s : ℝ) (u v : ℕ) :
    MeasurableSet {ω | active (X ω) s u v t} :=
  (measurableSet_le measurable_const (measurable_level hx s le_rfl)).inter
    (measurableSet_lt (measurable_level hx s le_rfl) measurable_const)

theorem measurable_startMass (s : ℝ) (u : ℕ) :
    Measurable (fun ω => startMass (X ω) s u t) := by
  unfold startMass
  apply Finset.measurable_fun_sum
  intro r hr
  have hrt := Nat.le_of_lt_succ (mem_range.mp hr)
  apply Measurable.ite _ (measurable_mass hx hrt) measurable_const
  exact (measurable_mark hx s hrt).inter
    (measurableSet_eq_fun (measurable_level hx s hrt) measurable_const)

theorem measurable_target (s : ℝ) (u v : ℕ) :
    Measurable (fun ω => target (X ω) s u v t) :=
  measurable_const.max (measurable_const.min
    (((measurable_mass hx le_rfl).sub (measurable_startMass hx s u)).div_const _))

end Measurability
end KiwiLean.P5a.ClockCut
