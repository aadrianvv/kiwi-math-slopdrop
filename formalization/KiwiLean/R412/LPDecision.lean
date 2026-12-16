import KiwiLean.R412.LPUnitRows
import KiwiLean.R412.LPStrict
import Mathlib.Data.List.FinRange

/-!
# R412: an exact executable decision algorithm for the boxed base LP

The order list enumerates the original inequalities. Inputs include
the coefficient size budget, but no point, no inverse condition
number and no oracle. Extra inequalities enforce a bounded box even
for an inconsistent input. The output is a Boolean, not a purported
solution obtained by treating a small residual as zero.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} {m : ℕ}

def rows (order : List ι) (m : ℕ) : List (Row ι m) :=
  order.map Sum.inl ++ ((List.finRange (m+1)).map (fun i => Sum.inr (Sum.inl i)) ++
    (List.finRange (m+1)).map (fun i => Sum.inr (Sum.inr i)))

lemma rows_cover {order : List ι} (ho : ∀ i, i ∈ order) : ∀ j, j ∈ rows order m := by
  rintro (i|i|i) <;> simp [rows,ho]

lemma rows_length (order : List ι) (m : ℕ) :
    (rows order m).length = order.length + (m+1+(m+1)) := by simp [rows]

def budget (m n s : ℕ) := s+2+(m+1)+(m+1)+(slackBits m n s+1)

variable [Fintype ι]

def matrix (P : System ι m) (s : ℕ) (j : Row ι m) :=
  mult (margin (s+2+(m+1))) (affine P (margin (slackBits m (Fintype.card ι) s+1)) j)

variable {P : System ι m} {s : ℕ}

lemma matrix_size (h : P.bits s) (j : Row ι m) : size (matrix P s j) ≤ 1 :=
  scale_size (affine_entries h (margin_pos _).le (margin_le _) j)

lemma matrix_margin (hb : P.box) {x : Point m} (hx : P.feasible x) (s : ℕ) (j : Row ι m) :
    margin (budget m (Fintype.card ι) s) ≤
      dot (matrix P s j) (mult (margin (m+1)) (pack 1 (mult (1/2) x))) := by
  rw [matrix,dot_mult,dot_swap,dot_mult,dot_swap,budget,margin_add,
    margin_add (s+2+(m+1)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (affine_witness hb hx (margin_le _) j) (margin_pos _).le) (margin_pos _).le

lemma matrix_exact (h : P.bits s) {y : Point (m+1)} (hy : strict (matrix P s) y) :
    ∃ x, P.feasible x := by
  have hw : strict (affine P (margin (slackBits m (Fintype.card ι) s+1))) y := by
    intro i
    have hh := hy i
    rw [matrix,dot_mult] at hh
    exact (mul_pos_iff_of_pos_left (margin_pos _)).mp hh
  exact remove_slack h (affine_decode hw (margin_pos _).le (margin_le _))
    (by simp [pack])

variable [DecidableEq ι]

def decision (P : System ι m) (order : List ι) (s : ℕ) : Bool :=
  (strictLP (rows order m) (budget m (Fintype.card ι) s) (matrix P s)).isSome

theorem decision_spec {order : List ι} (ho : ∀ i, i ∈ order)
    (hb : P.box) (h : P.bits s) :
    decision P order s = true ↔ ∃ x, P.feasible x := by
  unfold decision
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,hy⟩
    exact matrix_exact h (strictLP_sound (rows_cover ho) hy)
  rintro ⟨x,hx⟩
  exact strictLP_complete (rows_cover ho) (matrix_size h) (matrix_margin hb hx s)
    (pack_size (hb _ hx))

#print axioms decision_spec
end KiwiLean.R412.Adaptive.ExactLP
