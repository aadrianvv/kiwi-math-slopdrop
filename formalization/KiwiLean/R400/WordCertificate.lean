module

public import Mathlib.Data.List.Chain
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400: the bounded cyclic word census

This formalizes the integer word census in §1 of the Goldberg proof and
`checks/general.py::words`. It does not derive the trace and length cutoffs
from holomorphic maps or prove the later analytic estimates.
-/

namespace KiwiLean.R400

/-- The order A, B, a, b is the order used by Python on the four characters.
The last two constructors are the inverse letters. -/
inductive Letter where
  | A | B | Ainv | Binv
  deriving DecidableEq, Repr

abbrev Word := List Letter

def Letter.inverse : Letter → Letter
  | .A => .Ainv
  | .B => .Binv
  | .Ainv => .A
  | .Binv => .B

def Letter.rank : Letter → Nat
  | .A => 0
  | .B => 1
  | .Ainv => 2
  | .Binv => 3

def alphabet : List Letter := [.A, .B, .Ainv, .Binv]

/-- Adjacent letters are not inverse, including the last-to-first pair.
Appending the first letter makes the wraparound pair part of the same chain. -/
def CyclicallyReduced (word : Word) : Prop :=
  (word ++ word.take 1).IsChain fun current next => next ≠ current.inverse

instance (word : Word) : Decidable (CyclicallyReduced word) :=
  inferInstanceAs (Decidable ((word ++ word.take 1).IsChain
    fun current next => next ≠ current.inverse))

def exponentA (word : Word) : Int := (word.count .A : Int) - word.count .Ainv

def exponentB (word : Word) : Int := (word.count .B : Int) - word.count .Binv

/-- Move a prefix of length `i` to the end of the word. -/
def rotate (word : Word) (i : Nat) : Word := word.drop i ++ word.take i

def chooseEarlier (first next : Word) : Word :=
  if next.lex first (fun x y => x.rank < y.rank) then next else first

/-- Compare every rotation in the order A < B < a < b. No primitivity filter. -/
def canonicalRotation (word : Word) : Word :=
  ((List.range word.length).map (rotate word)).foldl chooseEarlier word

private theorem foldChoice (choices : List Word) (initial : Word) :
    choices.foldl chooseEarlier initial = initial ∨ choices.foldl chooseEarlier initial ∈ choices := by
  induction choices generalizing initial with
  | nil => simp
  | cons next rest ih =>
    simp only [List.foldl_cons]
    rcases ih (chooseEarlier initial next) with head | tail
    · rw [head]
      unfold chooseEarlier
      split <;> simp
    · exact Or.inr (List.mem_cons_of_mem _ tail)

theorem canonicalRotation_isRotation {word : Word} (nonempty : 0 < word.length) :
    ∃ i < word.length, canonicalRotation word = rotate word i := by
  rcases foldChoice ((List.range word.length).map (rotate word)) word with first | other
  · exact ⟨0, nonempty, first.trans (by simp [rotate])⟩
  · obtain ⟨i, hi, eq⟩ := List.mem_map.mp other
    exact ⟨i, List.mem_range.mp hi, eq.symm⟩

abbrev IntMatrix := Matrix (Fin 2) (Fin 2) Int

/-- The two positive generators from the manuscript and their actual inverses. -/
def Letter.generator : Letter → IntMatrix
  | .A => !![1, 2; 0, 1]
  | .B => !![1, 0; -2, 1]
  | .Ainv => !![1, -2; 0, 1]
  | .Binv => !![1, 0; 2, 1]

theorem generator_mul_inverse (letter : Letter) :
    letter.generator * letter.inverse.generator = 1 := by
  cases letter <;> ext row col <;> fin_cases row <;> fin_cases col <;>
    norm_num [Letter.generator, Letter.inverse, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

def wordMatrix (word : Word) : IntMatrix := (word.map Letter.generator).prod

theorem wordMatrix_append (left right : Word) :
    wordMatrix (left ++ right) = wordMatrix left * wordMatrix right := by
  simp [wordMatrix]

/-- Cyclic rotation preserves the signed trace of the stated integer lift. -/
theorem trace_rotate (word : Word) (i : Nat) :
    (wordMatrix (rotate word i)).trace = (wordMatrix word).trace := by
  calc
    _ = (wordMatrix (word.drop i) * wordMatrix (word.take i)).trace := by
      rw [rotate, wordMatrix_append]
    _ = (wordMatrix (word.take i) * wordMatrix (word.drop i)).trace :=
      Matrix.trace_mul_comm _ _
    _ = _ := by rw [← wordMatrix_append, List.take_append_drop]

/-- Entrywise state for the integer recurrence; this is exactly the Python
update, not an abstraction over an unverified trace oracle. -/
structure Entries where
  topLeft : Int
  topRight : Int
  bottomLeft : Int
  bottomRight : Int

def Entries.toMatrix (state : Entries) : IntMatrix :=
  !![state.topLeft, state.topRight; state.bottomLeft, state.bottomRight]

def initialEntries : Entries := ⟨1, 0, 0, 1⟩

def moveSecondColumn (state : Entries) (h : Int) : Entries :=
  ⟨state.topLeft, state.topRight + h * state.topLeft,
    state.bottomLeft, state.bottomRight + h * state.bottomLeft⟩

def moveFirstColumn (state : Entries) (h : Int) : Entries :=
  ⟨state.topLeft - h * state.topRight, state.topRight,
    state.bottomLeft - h * state.bottomRight, state.bottomRight⟩

def multiplyLetter (state : Entries) : Letter → Entries
  | .A => moveSecondColumn state 2
  | .B => moveFirstColumn state 2
  | .Ainv => moveSecondColumn state (-2)
  | .Binv => moveFirstColumn state (-2)

private theorem update_eq_right_mul (state : Entries) (letter : Letter) :
    (multiplyLetter state letter).toMatrix = state.toMatrix * letter.generator := by
  cases letter <;> ext row col <;> fin_cases row <;> fin_cases col <;>
    simp [Entries.toMatrix, multiplyLetter, moveFirstColumn, moveSecondColumn,
      Letter.generator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem initial_eq_one : initialEntries.toMatrix = (1 : IntMatrix) := by
  ext row col
  fin_cases row <;> fin_cases col <;> simp [Entries.toMatrix, initialEntries]

private theorem fold_eq_product (word : Word) (state : Entries) :
    (word.foldl multiplyLetter state).toMatrix = state.toMatrix * wordMatrix word := by
  induction word generalizing state with
  | nil => simp [wordMatrix]
  | cons letter rest ih =>
    simp only [List.foldl_cons, ih, update_eq_right_mul, wordMatrix, List.map_cons,
      List.prod_cons, mul_assoc]

/-- Signed trace computed using scalar integer operations. -/
def integerTrace (word : Word) : Int :=
  let state := word.foldl multiplyLetter initialEntries
  state.topLeft + state.bottomRight

theorem integerTrace_eq_matrixTrace (word : Word) :
    integerTrace word = (wordMatrix word).trace := by
  have asMatrix : (word.foldl multiplyLetter initialEntries).toMatrix = wordMatrix word := by
    rw [fold_eq_product, initial_eq_one, one_mul]
  rw [← asMatrix, Entries.toMatrix, Matrix.trace_fin_two_of]
  rfl

/-- The signed entries of the §1 table, in the order printed by the Python replay. -/
def traceTable : List (Word × Int) :=
  [([.A, .A, .B], -6), ([.A, .A, .A, .B], -10), ([.A, .A, .A, .A, .B], -14),
    ([.A, .A, .B, .A, .B], 10), ([.A, .A, .B, .A, .B, .A, .B], -14)]

/-- Reject an inverse neighbor as soon as it would be prepended. -/
def canPrepend (letter : Letter) : Word → Bool
  | [] => true
  | next :: _ => decide (next ≠ letter.inverse)

def wordsOfLength : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    let shorter := wordsOfLength n
    alphabet.flatMap fun letter => (shorter.filter (canPrepend letter)).map (letter :: ·)

private theorem followsCanPrepend {letter : Letter} {rest : Word}
    (chain : (letter :: rest).IsChain fun current next => next ≠ current.inverse) :
    canPrepend letter rest = true := by
  cases rest with
  | nil => rfl
  | cons next tail =>
    have allowed := (List.isChain_cons.mp chain).1 next (by simp)
    exact decide_eq_true allowed

private theorem mem_wordsOfLength (word : Word)
    (chain : word.IsChain fun current next => next ≠ current.inverse) :
    word ∈ wordsOfLength word.length := by
  induction word with
  | nil => simp [wordsOfLength]
  | cons letter rest ih =>
    apply List.mem_flatMap.mpr
    refine ⟨letter, ?_, List.mem_map.mpr ⟨rest, List.mem_filter.mpr
      ⟨ih chain.tail, followsCanPrepend chain⟩, rfl⟩⟩
    cases letter <;> simp [alphabet]

def eligible (word : Word) : Bool :=
  decide (CyclicallyReduced word) && decide (0 < exponentB word) &&
    decide (exponentB word < exponentA word) && decide ((integerTrace word).natAbs ≤ 14)

def resultsAt (length : Nat) : List (Word × Int) :=
  (((wordsOfLength length).filter eligible).map fun word =>
    (canonicalRotation word, integerTrace word)).eraseDups

/-- For every eligible word use its earliest cyclic rotation as the key. This
checks the signed trace for all words, not just for the chosen representatives.
The empty word also gets rejected, by the exponent condition. -/
def computedCensus : List (Word × Int) := (List.range 8).flatMap resultsAt

private theorem resultsAt_0 : resultsAt 0 = [] := by decide +kernel

private theorem resultsAt_1 : resultsAt 1 = [] := by decide +kernel

private theorem resultsAt_2 : resultsAt 2 = [] := by decide +kernel

private theorem resultsAt_3 : resultsAt 3 = [([.A, .A, .B], -6)] := by decide +kernel

private theorem resultsAt_4 : resultsAt 4 = [([.A, .A, .A, .B], -10)] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem resultsAt_5 : resultsAt 5 = [([.A, .A, .A, .A, .B], -14), ([.A, .A, .B, .A, .B], 10)] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem resultsAt_6 : resultsAt 6 = [] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem resultsAt_7 : resultsAt 7 = [([.A, .A, .B, .A, .B, .A, .B], -14)] := by decide +kernel

/-- The eight closed checks above are evaluated by kernel reduction, not native
code. Splitting by length bounds the size of each computation. -/
theorem computedCensus_eq : computedCensus = traceTable := by
  change resultsAt 0 ++ (resultsAt 1 ++ (resultsAt 2 ++ (resultsAt 3 ++
    (resultsAt 4 ++ (resultsAt 5 ++ (resultsAt 6 ++ (resultsAt 7 ++ []))))))) = traceTable
  rw [resultsAt_0, resultsAt_1, resultsAt_2, resultsAt_3, resultsAt_4,
    resultsAt_5, resultsAt_6, resultsAt_7]
  rfl

/-- Mathematical interface for §1: if the upstream reductions give length at
most seven and trace magnitude at most fourteen, every admissible word has
one of the five cyclic representatives, with the displayed signed trace. -/
theorem classifyCyclicWords (word : Word) (lengthBound : word.length ≤ 7)
    (reduced : CyclicallyReduced word) (positiveB : 0 < exponentB word)
    (largerA : exponentB word < exponentA word)
    (traceBound : (wordMatrix word).trace.natAbs ≤ 14) :
    ∃ i < word.length, (rotate word i, (wordMatrix word).trace) ∈ traceTable := by
  have nonempty : 0 < word.length := by
    cases word with
    | nil => simp [exponentB] at positiveB
    | cons => simp
  have passes : eligible word = true := by
    have integerBound := traceBound
    rw [← integerTrace_eq_matrixTrace] at integerBound
    simp [eligible, reduced, positiveB, largerA, integerBound]
  have qualifying : word ∈ (wordsOfLength word.length).filter eligible :=
    List.mem_filter.mpr ⟨mem_wordsOfLength word (List.IsChain.left_of_append reduced), passes⟩
  have row : (canonicalRotation word, integerTrace word) ∈ resultsAt word.length :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨word, qualifying, rfl⟩)
  have censusRow : (canonicalRotation word, integerTrace word) ∈ computedCensus :=
    List.mem_flatMap.mpr ⟨word.length, List.mem_range.mpr (Nat.lt_succ_of_le lengthBound), row⟩
  obtain ⟨i, hi, rotation⟩ := canonicalRotation_isRotation nonempty
  rw [computedCensus_eq, integerTrace_eq_matrixTrace, rotation] at censusRow
  exact ⟨i, hi, censusRow⟩

/-- Exponent sums of the table rows in the same order. -/
theorem traceTable_counts :
    traceTable.map (fun entry => (exponentA entry.1, exponentB entry.1)) =
      [(2, 1), (3, 1), (4, 1), (3, 2), (4, 3)] := by decide +kernel

end KiwiLean.R400
