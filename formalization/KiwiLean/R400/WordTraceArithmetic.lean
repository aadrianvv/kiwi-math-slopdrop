import KiwiLean.R400.WordCertificate
import Mathlib.Data.List.Count

/-!
# R400 §1: exact arithmetic of the actual marked word

The scalar matrix recurrence preserves diagonal entries 1 modulo 4
and even off-diagonal entries. The signed trace is therefore 2 modulo
4, so an absolute trace below 18 is at most 14. The same actual word
matrices implement interchange of the two marked values and the
integer conjugation relating the two trace-ten deck presentations.
-/

namespace KiwiLean.R400

private def Entries.HasGammaTwoCongruence (state : Entries) : Prop :=
  state.topLeft % 4 = 1 ∧ state.topRight % 2 = 0 ∧
  state.bottomLeft % 2 = 0 ∧ state.bottomRight % 4 = 1

private theorem multiplyLetter_preserves_congruence {state : Entries}
    (congruence : state.HasGammaTwoCongruence) (letter : Letter) :
    (multiplyLetter state letter).HasGammaTwoCongruence := by
  rcases congruence with ⟨topLeft, topRight, bottomLeft, bottomRight⟩
  cases letter <;>
    simp only [Entries.HasGammaTwoCongruence, multiplyLetter, moveSecondColumn,
      moveFirstColumn] <;> omega

private theorem fold_preserves_congruence (word : Word) {state : Entries}
    (congruence : state.HasGammaTwoCongruence) :
    (word.foldl multiplyLetter state).HasGammaTwoCongruence := by
  induction word generalizing state with
  | nil => exact congruence
  | cons letter rest induction =>
    exact induction (multiplyLetter_preserves_congruence congruence letter)

/-- The trace congruence for the exact signed Γ(2) word lift. -/
theorem integerTrace_mod_four (word : Word) : (integerTrace word) % 4 = 2 := by
  have initial : initialEntries.HasGammaTwoCongruence := by
    norm_num [initialEntries, Entries.HasGammaTwoCongruence]
  obtain ⟨topLeft, _, _, bottomRight⟩ := fold_preserves_congruence word initial
  change ((word.foldl multiplyLetter initialEntries).topLeft +
    (word.foldl multiplyLetter initialEntries).bottomRight) % 4 = 2
  omega

theorem wordMatrix_trace_mod_four (word : Word) : (wordMatrix word).trace % 4 = 2 := by
  rw [← integerTrace_eq_matrixTrace]
  exact integerTrace_mod_four word

/-- The magnitude is also 2 modulo 4, regardless of the sign of the lift. -/
theorem wordMatrix_traceMagnitude_mod_four (word : Word) :
    (wordMatrix word).trace.natAbs % 4 = 2 := by
  have signed := wordMatrix_trace_mod_four word
  generalize equation : (wordMatrix word).trace = t at *
  cases t with
  | ofNat n => simp at signed ⊢; omega
  | negSucc n =>
    simp only [Int.negSucc_eq] at signed ⊢
    omega

/-- The precise transition needed to invoke the five-row census. -/
theorem wordMatrix_traceMagnitude_le_fourteen {word : Word}
    (belowEighteen : (wordMatrix word).trace.natAbs < 18) :
    (wordMatrix word).trace.natAbs ≤ 14 := by
  have congruence := wordMatrix_traceMagnitude_mod_four word
  omega

theorem exponentA_append (left right : Word) :
    exponentA (left ++ right) = exponentA left + exponentA right := by
  simp only [exponentA, List.count_append, Nat.cast_add]
  ring

theorem exponentB_append (left right : Word) :
    exponentB (left ++ right) = exponentB left + exponentB right := by
  simp only [exponentB, List.count_append, Nat.cast_add]
  ring

theorem exponentA_rotate (word : Word) (i : ℕ) : exponentA (rotate word i) = exponentA word := by
  rw [rotate, exponentA_append, add_comm, ← exponentA_append, List.take_append_drop]

theorem exponentB_rotate (word : Word) (i : ℕ) : exponentB (rotate word i) = exponentB word := by
  rw [rotate, exponentB_append, add_comm, ← exponentB_append, List.take_append_drop]

/-- The deck generators after the interchange of marked values. -/
def Letter.switchValues : Letter → Letter
  | .A => .B
  | .B => .A
  | .Ainv => .Binv
  | .Binv => .Ainv

theorem Letter.switchValues_involutive : Function.Involutive Letter.switchValues := by
  intro letter
  cases letter <;> rfl

theorem Letter.switchValues_inverse (letter : Letter) :
    letter.switchValues.inverse = letter.inverse.switchValues := by
  cases letter <;> rfl

def switchWordValues (word : Word) : Word := word.map Letter.switchValues

theorem switchWordValues_involutive : Function.Involutive switchWordValues := by
  intro word
  simp only [switchWordValues, List.map_map]
  rw [show Letter.switchValues ∘ Letter.switchValues = id from
    funext Letter.switchValues_involutive, List.map_id]

theorem switchWordValues_rotate (word : Word) (i : ℕ) :
    switchWordValues (rotate word i) = rotate (switchWordValues word) i := by
  simp [switchWordValues, rotate, List.map_drop]

theorem cyclicallyReduced_switchValues {word : Word} (reduced : CyclicallyReduced word) :
    CyclicallyReduced (switchWordValues word) := by
  unfold CyclicallyReduced switchWordValues
  rw [← List.map_take, ← List.map_append, List.isChain_map]
  apply reduced.imp
  intro a b ne same
  apply ne
  apply Letter.switchValues_involutive.injective
  simpa only [Letter.switchValues_inverse] using same

theorem exponentA_switchValues (word : Word) :
    exponentA (switchWordValues word) = exponentB word := by
  have a := List.count_map_of_injective word Letter.switchValues
    Letter.switchValues_involutive.injective Letter.B
  have aInv := List.count_map_of_injective word Letter.switchValues
    Letter.switchValues_involutive.injective Letter.Binv
  change (switchWordValues word).count .A = word.count .B at a
  change (switchWordValues word).count .Ainv = word.count .Binv at aInv
  simp only [exponentA, exponentB, a, aInv]

theorem exponentB_switchValues (word : Word) :
    exponentB (switchWordValues word) = exponentA word := by
  rw [← exponentA_switchValues, switchWordValues_involutive]

/-- The literal matrix implementing the generator swap. -/
def switchValueMatrix : IntMatrix := !![0, -1; 1, 0]

def switchValueMatrixInverse : IntMatrix := !![0, 1; -1, 0]

theorem switchValueMatrix_mul_inverse :
    switchValueMatrix * switchValueMatrixInverse = (1 : IntMatrix) := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [switchValueMatrix, switchValueMatrixInverse, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]

theorem switchValueMatrix_inverse_mul :
    switchValueMatrixInverse * switchValueMatrix = (1 : IntMatrix) := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [switchValueMatrix, switchValueMatrixInverse, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]

private theorem switchValueMatrix_generator (letter : Letter) :
    switchValueMatrix * letter.generator = letter.switchValues.generator * switchValueMatrix := by
  cases letter <;> ext row col <;> fin_cases row <;> fin_cases col <;>
    norm_num [Letter.generator, Letter.switchValues, switchValueMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem wordMatrix_switchValues (word : Word) :
    wordMatrix (switchWordValues word) =
      switchValueMatrix * wordMatrix word * switchValueMatrixInverse := by
  have intertwines (w : Word) :
      switchValueMatrix * wordMatrix w = wordMatrix (switchWordValues w) * switchValueMatrix := by
    induction w with
    | nil => simp [wordMatrix, switchWordValues]
    | cons letter rest ih =>
      have consMatrix (a : Letter) (tail : Word) :
          wordMatrix (a :: tail) = a.generator * wordMatrix tail := by
        simp [wordMatrix]
      rw [consMatrix, ← mul_assoc, switchValueMatrix_generator, mul_assoc, ih, ← mul_assoc]
      rfl
  rw [intertwines, mul_assoc, switchValueMatrix_mul_inverse, mul_one]

theorem trace_switchValues (word : Word) :
    (wordMatrix (switchWordValues word)).trace = (wordMatrix word).trace := by
  rw [wordMatrix_switchValues, Matrix.trace_mul_comm, ← mul_assoc,
    switchValueMatrix_inverse_mul, one_mul]

/-- The conjugating matrix U used to identify the two trace-ten models. -/
def traceTenConjugator : IntMatrix := !![1, -1; 1, 0]

def traceTenConjugatorInverse : IntMatrix := !![0, 1; -1, 1]

theorem traceTenConjugator_mul_inverse :
    traceTenConjugator * traceTenConjugatorInverse = (1 : IntMatrix) := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [traceTenConjugator, traceTenConjugatorInverse, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]

theorem traceTenConjugator_inverse_mul :
    traceTenConjugatorInverse * traceTenConjugator = (1 : IntMatrix) := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [traceTenConjugator, traceTenConjugatorInverse, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]

/-- Both multiplication orders certify the displayed literal inverse of A³B. -/
theorem inverseMatrix_A3B :
    wordMatrix [.A, .A, .A, .B] * wordMatrix [.Binv, .Ainv, .Ainv, .Ainv] = 1 ∧
    wordMatrix [.Binv, .Ainv, .Ainv, .Ainv] * wordMatrix [.A, .A, .A, .B] = 1 := by
  constructor <;> ext row col <;> fin_cases row <;> fin_cases col <;>
    norm_num [wordMatrix, Letter.generator, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]

/-- The exact signed lift of U(A³B)⁻¹U⁻¹. The minus sign disappears
in the induced Möbius transformation. -/
theorem traceTenConjugation_BABAB :
    traceTenConjugator * wordMatrix [.Binv, .Ainv, .Ainv, .Ainv] * traceTenConjugatorInverse =
      -wordMatrix [.B, .A, .B, .A, .B] := by
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [traceTenConjugator, traceTenConjugatorInverse, wordMatrix,
      Letter.generator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Conjugating the same signed lift by B gives the actual B²ABA word
of the second trace-ten case. -/
theorem traceTenConjugation_B2ABA :
    Letter.B.generator *
        (traceTenConjugator * wordMatrix [.Binv, .Ainv, .Ainv, .Ainv] *
          traceTenConjugatorInverse) * Letter.Binv.generator =
      -wordMatrix [.B, .B, .A, .B, .A] := by
  rw [traceTenConjugation_BABAB]
  ext row col
  fin_cases row <;> fin_cases col <;>
    norm_num [wordMatrix, Letter.generator, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply]

end KiwiLean.R400
