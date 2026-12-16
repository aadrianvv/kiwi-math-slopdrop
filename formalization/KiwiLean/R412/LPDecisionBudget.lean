import KiwiLean.R412.LPPerceptronBits

/-!
# R412: the bit budget and loop limits of an actual decision call

These bounds apply to every prefix of every perceptron pass, to
every partial inner product used by a row test, and to the returned
homogeneous vector. They depend on the input dimensions and coefficient
bits, not on feasibility or on any condition number.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m s : ℕ} {P : System ι m}

def rowCount (m n : ℕ) := n + (m+1+(m+1))
def outerCount (m n s : ℕ) := rounds (rowCount m n) (budget m n s)
def innerCount (m n s : ℕ) := passes (rowCount m n) (outerCount m n s)
def workBits (m n s : ℕ) := matrixBits m n s + outerCount m n s * stepDen (m+1) (outerCount m n s)
def dotBits (m n s : ℕ) := workBits m n s + workBits m n s + ((m+1)+(1+(innerCount m n s+1)))
def answerBits (m n s : ℕ) :=
  matrixBits m n s + 2 * outerCount m n s * stepDen (m+1) (outerCount m n s) + (innerCount m n s+1)

omit [DecidableEq ι] in
lemma card_rows : Fintype.card (Row ι m) = rowCount m (Fintype.card ι) := by
  simp [Row,rowCount]

def execution (P : System ι m) (order : List ι) (s : ℕ) :=
  let n := Fintype.card ι
  trace (rows order m) (budget m n s) (outerCount m n s) (outerCount m n s) (matrix P s)

theorem execution_length (P : System ι m) (order : List ι) (s : ℕ) :
    (execution P order s).length ≤ outerCount m (Fintype.card ι) s :=
  trace_length ..

theorem execution_bits (hs : P.bits s) (order : List ι) {a : Row ι m → Point (m+1)}
    (ha : a ∈ execution P order s)
    {k : ℕ} (hk : k ≤ innerCount m (Fintype.card ι) s)
    (i : Row ι m) (S : Finset (Fin (m+1))) :
    let n := Fintype.card ι
    let v := fun j => normalized (budget m n s) (a j)
    let u := (run v (rows order m) k).1
    Short (dotBits m n s) (∑ j ∈ S, v i j * u j) := by
  have H := trace_ready (rounds_pos ..) ⟨matrix_size hs,input_grid hs⟩ ha
  exact H.comparisons _ _ hk i S

private lemma energy (T : ℕ) {a : ℚ} (ha : a ≤ 4 * (T:ℚ)) : a ≤ ((2:ℚ)^(T+1))^2 := by
  have ht : (T:ℚ) ≤ 2^T := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [pow_succ (2:ℚ) T]
  nlinarith [show (1:ℚ) ≤ 2^T from one_le_pow₀ (by norm_num)]

theorem answer_bits (hs : P.bits s) (order : List ι) {u : Point (m+1)}
    (hu : strictLP (rows order m) (budget m (Fintype.card ι) s) (matrix P s) = some u) :
    ∀ j, Short (answerBits m (Fintype.card ι) s) (u j) := by
  obtain ⟨he,d,hd,hd',hg⟩ := scan_answer (rounds_pos ..) ⟨matrix_size hs,input_grid hs⟩ hu
  rw [card_rows] at he hd'
  apply hg.short hd hd'
  exact energy (innerCount m (Fintype.card ι) s) he

#print axioms execution_bits
#print axioms answer_bits
end KiwiLean.R412.Adaptive.ExactLP
