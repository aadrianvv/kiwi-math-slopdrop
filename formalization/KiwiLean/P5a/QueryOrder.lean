module

public import KiwiLean.P5a.Query

/-!
# Order of the multiscale queries

Round `j` visits the `16^j` cells in increasing order. Each cell has a
unique time, and the times in earlier rounds form an initial segment.
-/

@[expose] public section

namespace KiwiLean.P5a.Query

open Finset

/-- Number of queries completed before round `h` starts. -/
def scanLength (h : ℕ) : ℕ := ∑ j ∈ range h, 16 ^ j

/-- Round visited at time `t`, starting at zero. -/
def scanLevel (t : ℕ) : ℕ := Nat.findGreatest (fun j => scanLength j ≤ t) t

/-- Cell within the round visited at time `t`. -/
def scanCell (t : ℕ) : ℕ := t - scanLength (scanLevel t)

variable {t j i h : ℕ}

@[simp] theorem scanLength_zero : scanLength 0 = 0 := by simp [scanLength]

theorem scanLength_succ (j : ℕ) : scanLength (j + 1) = scanLength j + 16 ^ j :=
  sum_range_succ _ _

theorem scanLength_strictMono : StrictMono scanLength := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [scanLength_succ]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

theorem scanLength_le (h : ℕ) : scanLength h ≤ 16 ^ h := by
  induction h with
  | zero => simp
  | succ h ih => rw [scanLength_succ, pow_succ]; omega

theorem scanLevel_mono : Monotone scanLevel := by
  intro s t hst
  exact Nat.findGreatest_mono (P := fun j => scanLength j ≤ s)
    (Q := fun j => scanLength j ≤ t) (fun _ hj => hj.trans hst) hst

theorem scanLength_scanLevel_le (t : ℕ) : scanLength (scanLevel t) ≤ t :=
  Nat.findGreatest_spec (P := fun j => scanLength j ≤ t) (Nat.zero_le t) (by simp)

theorem le_scanLevel_iff : j ≤ scanLevel t ↔ scanLength j ≤ t := by
  refine ⟨fun hj => (scanLength_strictMono.monotone hj).trans (scanLength_scanLevel_le t),
    fun hj => ?_⟩
  exact Nat.le_findGreatest (P := fun j => scanLength j ≤ t)
    ((scanLength_strictMono.id_le j).trans hj) hj

theorem scanLevel_lt_iff : scanLevel t < h ↔ t < scanLength h := by
  rw [← not_le, le_scanLevel_iff, not_le]

theorem scanLevel_lt (ht : t < scanLength h) : scanLevel t < h :=
  scanLevel_lt_iff.mpr ht

theorem scanCell_lt (t : ℕ) : scanCell t < 16 ^ scanLevel t := by
  have hu := scanLevel_lt_iff.mp (Nat.lt_succ_self (scanLevel t))
  rw [scanLength_succ] at hu
  unfold scanCell
  have := scanLength_scanLevel_le t
  omega

@[simp] theorem scanLength_add_scanCell (t : ℕ) :
    scanLength (scanLevel t) + scanCell t = t :=
  Nat.add_sub_of_le (scanLength_scanLevel_le t)

theorem scan_injective : Function.Injective (fun t => (scanLevel t, scanCell t)) := by
  intro s t he
  obtain ⟨hj, hi⟩ := Prod.mk.inj he
  calc
    s = scanLength (scanLevel s) + scanCell s := (scanLength_add_scanCell s).symm
    _ = t := by rw [hj, hi, scanLength_add_scanCell]

theorem scanLevel_add (hi : i < 16 ^ j) : scanLevel (scanLength j + i) = j := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ (scanLevel_lt (by rw [scanLength_succ]; omega))
  · exact le_scanLevel_iff.mpr (Nat.le_add_right _ _)

theorem scanCell_add (hi : i < 16 ^ j) : scanCell (scanLength j + i) = i := by
  rw [scanCell, scanLevel_add hi, Nat.add_sub_cancel_left]

theorem scanIndex_lt_iff (hi : i < 16 ^ j) : scanLength j + i < scanLength h ↔ j < h := by
  rw [← scanLevel_lt_iff, scanLevel_add hi]

/-- A query in an earlier round is available at the time of a later one. -/
theorem scanIndex_lt (hi : i < 16 ^ j) (hj : j < scanLevel t) : scanLength j + i < t :=
  ((scanIndex_lt_iff hi).mpr hj).trans_le (scanLength_scanLevel_le t)

/-- Sum an arbitrary statistic in scan order or round by round. -/
theorem sum_scan {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (h : ℕ) :
    ∑ t ∈ range (scanLength h), f (scanLevel t) (scanCell t) =
      ∑ j ∈ range h, ∑ i ∈ range (16 ^ j), f j i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [scanLength_succ, sum_range_add, ih, sum_range_succ]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    rw [scanLevel_add (mem_range.mp hi), scanCell_add (mem_range.mp hi)]

/-- Every round contributes one unit of total width. -/
theorem sum_scan_width (h : ℕ) :
    ∑ t ∈ range (scanLength h), width (scanLevel t) = (h : ℝ) := by
  have he := sum_scan (fun j _ => width j) h
  simpa only [sum_const, card_range, nsmul_eq_mul, width_grid, mul_one] using he

end KiwiLean.P5a.Query
