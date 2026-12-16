import KiwiLean.R412.RowBits
import KiwiLean.R412.RealPathSearch

/-!
# R412: the concrete sparse rows of the base block

A list of variables is a sum with multiplicities. Store one list
on each side and a rational upper bound on the difference. This
covers the metric axioms, diameter payments and the uniform-mass
volume constraint. The actual rational coefficient of each column
is its signed occurrence count.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive

structure SparseRow (m : ℕ) where
  left : List (Fin m)
  right : List (Fin m)
  rhs : ℚ

namespace SparseRow

variable {m b : ℕ} (a : SparseRow m)

def coeff (j : Fin m) : ℚ := (a.left.count j : ℚ) - a.right.count j

def valid (w : Fin m → ℝ) := cost w a.left - cost w a.right ≤ a.rhs

def short (b : ℕ) := a.left.length + a.right.length ≤ 2^b ∧ Short b a.rhs

theorem count_cost (w : Fin m → ℝ) (l : List (Fin m)) :
    ∑ j, (l.count j : ℝ)*w j = cost w l := by
  induction l with
  | nil => simp [cost]
  | cons i l ih =>
    have he (j : Fin m) : ((i::l).count j : ℝ)*w j =
        (l.count j : ℝ)*w j + if i = j then w j else 0 := by
      by_cases h : i = j
      · simp [h,add_mul]
      · simp [h]
    simp only [he,sum_add_distrib,ih]
    simp [cost,add_comm]

theorem evaluate_coeff (w : Fin m → ℝ) :
    evaluate a.coeff w = cost w a.left - cost w a.right := by
  simp only [evaluate,coeff,Rat.cast_sub,Rat.cast_natCast,sub_mul,sum_sub_distrib,count_cost]

theorem coeff_short (h : a.short b) (j : Fin m) : Short b (a.coeff j) := by
  let z : ℤ := a.left.count j - (a.right.count j : ℤ)
  have he : a.coeff j = (z:ℚ) := by simp [z,coeff]
  rw [he,Short,Rat.num_intCast,Rat.den_intCast]
  refine ⟨one_le_pow₀ (by norm_num),?_⟩
  have hl := List.count_le_length (a := j) (l := a.left)
  have hr := List.count_le_length (a := j) (l := a.right)
  have hb : ((2:ℕ)^b:ℤ) = 2^b := by norm_cast
  have hh := h.1
  unfold z
  rw [← hb]
  exact abs_le.mpr ⟨by omega,by omega⟩

end SparseRow

abbrev Tests (ι : Type*) (m : ℕ) := ι → SparseRow m

namespace Tests

variable {ι J : Type*} {m b : ℕ} (P : Tests ι m)

def matrix : System ι m := ⟨fun i => (P i).coeff,fun i => (P i).rhs⟩

def Holds (w : Fin m → ℝ) := ∀ i, (P i).valid w
def ShortRows (b : ℕ) := ∀ i, (P i).short b

theorem real_matrix (w : Fin m → ℝ) :
    P.Holds w ↔ ∀ i, evaluate (P.matrix.row i) w ≤ P.matrix.rhs i := by
  simp only [Holds,SparseRow.valid,matrix,SparseRow.evaluate_coeff]

theorem rat_matrix (y : Point m) :
    P.Holds (fun i => (y i:ℝ)) ↔ P.matrix.feasible y := by
  rw [P.real_matrix]
  unfold System.feasible
  apply forall_congr'
  intro i
  rw [← Rat.cast_le (K := ℝ)]
  simp [evaluate,dot]

theorem bits (h : P.ShortRows b) : P.matrix.bits b :=
  fun i => ⟨(h i).2,(P i).coeff_short (h i)⟩

def merge (Q : Tests J m) : Tests (ι ⊕ J) m := Sum.elim P Q
def each (F : ι → Tests J m) : Tests (ι × J) m := fun a => F a.1 a.2
def guard (p : Prop) [Decidable p] (r : SparseRow m) := if p then r else ⟨[],[],0⟩

theorem holds_merge (Q : Tests J m) (w : Fin m → ℝ) :
    (P.merge Q).Holds w ↔ P.Holds w ∧ Q.Holds w := by
  simp [Holds,merge,Sum.forall]

theorem holds_each (F : ι → Tests J m) (w : Fin m → ℝ) :
    (each F).Holds w ↔ ∀ i, (F i).Holds w := by
  simp [Holds,each]

theorem valid_guard (p : Prop) [Decidable p] (r : SparseRow m) (w : Fin m → ℝ) :
    (guard p r).valid w ↔ (p → r.valid w) := by
  by_cases h : p <;> simp [guard,h,SparseRow.valid,cost]

end Tests
end KiwiLean.R412.Adaptive
