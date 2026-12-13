module

public import KiwiLean.P5a.ClockCutCounts
public import KiwiLean.P5a.PolicyCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense encoding of canonical cuts

All labels use the same mass spacing but may use different clocks.
The incoming boundary is included in each scan. Charging only the time up to
the last mark visited makes the charged intervals disjoint, even when the
same boundary is recorded repeatedly.
-/

@[expose] public section
namespace KiwiLean.P5a.DenseScan

open Finset Real ClockCut

/-- The first `M` labels have disjoint, ordered time intervals inside
the horizon `n`. The right endpoint of an interval may be the next start. -/
structure Valid (P : ℕ → ℕ → ℝ) (s : ℝ) (a b : ℕ → ℕ) (M n : ℕ) : Prop where
  pos : 0 < s
  clock : ∀ i < M, ClockCut.Valid (P i) s
  bounds : ∀ i < M, a i ≤ b i ∧ b i ≤ n
  order : ∀ i, i + 1 < M → b i ≤ a (i + 1)

/-- Uniform occupation bound for ordered schedules of these clocks. -/
def OrderedBound (P : ℕ → ℕ → ℝ) (M n : ℕ) (F : ℝ) : Prop :=
  ∀ l r : ℕ → ℕ, (∀ i < M, l i ≤ r i ∧ r i ≤ n) →
    (∀ i j, i < j → j < M → r i ≤ l j) →
    (∑ i ∈ range M, ∑ t ∈ Ico (l i) (r i), P i t) ≤ F

/-- Boundary before processing label `i`. When no mark is reached, the
definition of `last` leaves this boundary unchanged. -/
noncomputable def pointer (P : ℕ → ℕ → ℝ) (s : ℝ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => last (P i) s (pointer P s b i) (b i)

/-- Skip marks up to the desired start and keep all marks in the closure. -/
noncomputable def record (P : ℕ → ℕ → ℝ) (s : ℝ) (a b : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  (skipped (P i) s (pointer P s b i) (a i), kept (P i) s (a i) (b i))

noncomputable def records (P : ℕ → ℕ → ℝ) (s : ℝ) (a b : ℕ → ℕ) (M : ℕ) :
    List (ℕ × ℕ) := (List.range M).map (record P s a b)

variable {P : ℕ → ℕ → ℝ} {s F : ℝ} {a b : ℕ → ℕ} {M n i : ℕ}

theorem records_length : (records P s a b M).length = M := by simp [records]

theorem records_get (hi : i < M) :
    (records P s a b M)[i]? = some (record P s a b i) := by
  simp [records, List.getElem?_range hi]

theorem pointer_mono (P : ℕ → ℕ → ℝ) (s : ℝ) (b : ℕ → ℕ) :
    Monotone (pointer P s b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [pointer]
  by_cases h : (marks (P i) s (pointer P s b i) (b i)).Nonempty
  · exact (mem_marks.mp (last_mem h)).1.1
  · simp [last, h]

/-- The number of recorded marks is charged to the interval over which
the pointer actually advances. Two extra units cover both ends. -/
theorem mark_charge {Q : ℕ → ℝ} (h : ClockCut.Valid Q s) {p u v : ℕ}
    (hp : p ≤ u) (hu : u ≤ v) :
    ((skipped Q s p u + kept Q s u v : ℕ) : ℝ) * s ≤
      (∑ t ∈ Ico p (last Q s p v), Q t) + 2 * s := by
  have he : skipped Q s 0 p + (skipped Q s p u + kept Q s u v) = level Q s v + 1 := by
    rw [← add_assoc, skipped_add Q s (Nat.zero_le _) hp,
      skipped_kept Q s hu, h.count_through]
  have he' : (skipped Q s 0 p : ℝ) + (skipped Q s p u + kept Q s u v : ℕ) =
      level Q s v + (1 : ℝ) := by exact_mod_cast he
  have hlast := (h.level_bounds (last Q s p v)).1
  rw [h.level_last (hp.trans hu)] at hlast
  rw [sum_Ico_eq_sub Q (h.pointer_bounds (hp.trans hu)).1]
  change _ ≤ mass Q _ - mass Q _ + 2 * s
  linarith only [hlast, congrArg (· * s) he', (abs_le.mp (h.skipped_mass p)).1]

namespace Valid

variable (v : Valid P s a b M n)
include v

theorem pointer_le_start (hi : i < M) : pointer P s b i ≤ a i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < M := by omega
    rw [pointer]
    have hp := (ih hi').trans (v.bounds i hi').1
    exact ((v.clock i hi').pointer_bounds hp).2.1.trans (v.order i hi)

theorem pointer_le_end (hi : i < M) : pointer P s b (i + 1) ≤ b i :=
  ((v.clock i hi).pointer_bounds ((v.pointer_le_start hi).trans (v.bounds i hi).1)).2.1

theorem record_charge (hi : i < M) :
    (((record P s a b i).1 + (record P s a b i).2 : ℕ) : ℝ) * s ≤
      (∑ t ∈ Ico (pointer P s b i) (pointer P s b (i + 1)), P i t) + 2 * s :=
  mark_charge (v.clock i hi) (v.pointer_le_start hi) (v.bounds i hi).1

theorem total_charge (hF : OrderedBound P M n F) :
    ((∑ i ∈ range M, ((record P s a b i).1 + (record P s a b i).2) : ℕ) : ℝ) ≤
      2 * M + F / s := by
  have hm := pointer_mono P s b
  have hcost := hF (pointer P s b) (fun i => pointer P s b (i + 1))
    (fun i hi => ⟨hm (Nat.le_succ _), (v.pointer_le_end hi).trans (v.bounds i hi).2⟩)
    (fun _ _ hij _ => hm hij)
  have hs := sum_le_sum (s := range M) fun i hi => v.record_charge (mem_range.mp hi)
  rw [← sum_mul, sum_add_distrib, ← Nat.cast_sum, sum_const, card_range, nsmul_eq_mul] at hs
  rw [← sub_le_iff_le_add', le_div_iff₀ v.pos]
  linarith only [hcost, hs]

end Valid

/-- Interleave the skip and keep counts. -/
def flatten (l : List (ℕ × ℕ)) : List ℕ := l.flatMap fun z => [z.1, z.2]

theorem flatten_injective : Function.Injective flatten := by
  intro l r h
  induction l generalizing r with
  | nil => cases r <;> simp [flatten] at h ⊢
  | cons x l ih =>
    cases r with
    | nil => simp [flatten] at h
    | cons y r =>
      change x.1 :: x.2 :: flatten l = y.1 :: y.2 :: flatten r at h
      simp only [List.cons.injEq] at h
      exact congrArg₂ List.cons (Prod.ext h.1 h.2.1) (ih h.2.2)

theorem flatten_length (l : List (ℕ × ℕ)) : (flatten l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (x.1 :: x.2 :: flatten l).length = _
    simp only [List.length_cons, ih]
    omega

theorem flatten_sum (l : List (ℕ × ℕ)) :
    (flatten l).sum = (l.map fun z => z.1 + z.2).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (x.1 :: x.2 :: flatten l).sum = _
    simp only [List.sum_cons, List.map_cons, ih, add_assoc]

/-- This is injective on policy records. Distinct interval choices can
give the same records and recover the same canonical cuts. -/
def code (l : List (ℕ × ℕ)) : List Bool := PolicyCode.encode (flatten l)

theorem code_injective : Function.Injective code :=
  PolicyCode.encode_injective.comp flatten_injective

namespace Valid
variable (v : Valid P s a b M n)
include v

theorem records_sum (hF : OrderedBound P M n F) :
    ((flatten (records P s a b M)).sum : ℝ) ≤ 2 * M + F / s := by
  rw [flatten_sum, records, List.map_map, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  exact v.total_charge hF

/-- If the available mass is at most `A` mark spacings per label,
the natural-number code costs at most `8 M log(e (2+A/2))` bits. -/
theorem code_length_of_budget (hF : OrderedBound P M n F) {A : ℝ} (hA : 0 ≤ A)
    (hbudget : F / s ≤ M * A) :
    ((code (records P s a b M)).length : ℝ) ≤
      8 * M * (1 + log (2 + A / 2)) := by
  have h := PolicyCode.encode_length_of_sum_le (flatten (records P s a b M))
    (show 0 ≤ 1 + A / 2 by positivity) (by
      rw [flatten_length, records_length, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [v.records_sum hF, hbudget])
  rw [flatten_length, records_length, Nat.cast_mul, Nat.cast_ofNat,
    show 1 + (1 + A / 2) = 2 + A / 2 by ring] at h
  exact h.trans_eq (by ring)

/-- Total dense scan cost in terms of ordered occupation divided by
the product of the number of labels and the common spacing. -/
theorem code_length (hF : OrderedBound P M n F) (hF₀ : 0 ≤ F) :
    ((code (records P s a b M)).length : ℝ) ≤
      8 * M * (1 + log (2 + F / (2 * M * s))) := by
  by_cases hM : M = 0
  · simp [hM, records, code, flatten]
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h := v.code_length_of_budget hF (A := F / s / M)
    (div_nonneg (div_nonneg hF₀ v.pos.le) (Nat.cast_nonneg _))
    (mul_div_cancel₀ _ hM').symm.le
  rwa [div_div, div_div, show s * (M * 2) = 2 * M * s by ring] at h

end Valid
end KiwiLean.P5a.DenseScan
