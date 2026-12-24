import KiwiLean.P5e.TimePrefix
import KiwiLean.P5e.TileSide

/-! The finite tree of occupied closed cells is eligible for the
small-branching bound. A cell meeting the time set yields a lineage
with that terminal index and with all prefixes occupied. -/
namespace KiwiLean.P5e.Pieces.Calendar
open Finset Branching Spatial
open scoped Classical
noncomputable section

def children (R : ℕ) (E : Set ↥unitInterval) (p : List (Fin (R^2))) :=
  univ.filter fun i : Fin (R^2) ↦ ∃ t ∈ E, Sample R i.val (time p t)

def big (r : ℕ) (E : Set ↥unitInterval) (p : List (Fin ((r^2)^2))) : Bool :=
  decide (r ≤ (children (r^2) E p).card)

def sparse (r n : ℕ) (E : Set ↥unitInterval) : Finset ℕ :=
  (boundedPaths (children (r^2) E) (big r E) [] n (n/5)).image code

theorem sparse_count {r : ℕ} (hr : 32 ≤ r) (n : ℕ) (E : Set ↥unitInterval) :
    (sparse r n E).card^5 ≤ r^(9*n) := by
  have he (p : List (Fin ((r^2)^2))) :
      (children (r^2) E p).card ≤ if big r E p then r^4 else r := by
    unfold big
    by_cases h : r ≤ (children (r^2) E p).card
    · rw [decide_eq_true h,ite_eq_left rfl]
      have h' := card_le_univ (children (r^2) E p)
      exact h'.trans_eq (by rw [Fintype.card_fin,← pow_mul])
    · simpa only [decide_eq_false h,Bool.false_eq_true,↓reduceIte] using (not_le.mp h).le
  exact (Nat.pow_le_pow_left card_image_le 5).trans (subcritical hr he [] n)

variable {R n : ℕ} {u : ℕ → Fin (R^2)} {t : ↥unitInterval} {E : Set ↥unitInterval}

theorem sample_of_next (hr : 0 < R)
    (ht : lineageClock u t (n+1) ∈ Set.Icc (0:ℝ) 1) :
    Sample R (u n).val (lineageClock u t n) := by
  rw [lineageClock] at ht
  have hp : (0:ℝ) < ((R^2:ℕ):ℝ) := by positivity
  refine ⟨(u n).isLt,?_,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [ht.1]
  · rw [le_div_iff₀ hp]
    linarith only [ht.2]

theorem clock_early (hr : 0 < R) (ht : lineageClock u t n ∈ Set.Icc (0:ℝ) 1)
    {j : ℕ} (hj : j ≤ n) : lineageClock u t j ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => simpa only [Nat.eq_zero_of_le_zero hj] using ht
  | succ n ih =>
    rcases hj.eq_or_lt with rfl | hj'
    · exact ht
    exact ih ((sample_of_next hr ht).unit hr) (Nat.le_of_lt_succ hj')

theorem follows_trail (hr : 0 < R) (he : t ∈ E)
    (ht : lineageClock u t n ∈ Set.Icc (0:ℝ) 1) :
    follows (children R E) [] (trail u n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hh := sample_of_next hr ht
    rw [trail]
    apply follows_snoc (ih (hh.unit hr))
    rw [List.nil_append]
    exact mem_filter.mpr ⟨mem_univ _,t,he,by rw [time_trail]; exact hh⟩

#print axioms sparse_count
#print axioms follows_trail
end
end KiwiLean.P5e.Pieces.Calendar