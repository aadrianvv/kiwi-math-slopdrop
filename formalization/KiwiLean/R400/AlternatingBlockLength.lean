import KiwiLean.R400.WordTraceArithmetic
import KiwiLean.R400.AlternatingBlockGrowth
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# R400: the unequal-exponent BE length bound in actual paired block form

An alternating list of nonzero signed A-runs and B-runs with unequal
total exponents has a paired block m≠n. Rotate this block to the end.
It is a measured hyperbolic seed; each block prepended to it preserves
slack ≥2 and pays twice its length in diagonal separation. The latter
separation bounds the actual integer trace magnitude.
-/

namespace KiwiLean.R400

/-- A signed run in the original four-letter alphabet, with the
nonnegative word length given by the absolute exponent. -/
def signedARun (m : ℤ) : Word :=
  List.replicate m.natAbs (if 0 ≤ m then .A else .Ainv)

def signedBRun (n : ℤ) : Word :=
  List.replicate n.natAbs (if 0 ≤ n then .B else .Binv)

def alternatingBlockWord (block : ℤ × ℤ) : Word :=
  signedARun block.1 ++ signedBRun block.2

def wordFromAlternatingBlocks (blocks : List (ℤ × ℤ)) : Word :=
  blocks.flatMap alternatingBlockWord

/-- The actual left block matrix, with the original signs on A and B. -/
def alternatingBlockMatrix (m n : ℤ) : IntMatrix :=
  !![1 - 4 * m * n, 2 * m; -2 * n, 1]

private theorem upper_triangular_pow (h : ℤ) (k : ℕ) :
    (!![1, h; 0, 1] : IntMatrix) ^ k = !![1, h * (k : ℤ); 0, 1] := by
  induction k with
  | zero =>
    ext row col
    fin_cases row <;> fin_cases col <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ]
    ring

private theorem lower_triangular_pow (h : ℤ) (k : ℕ) :
    (!![1, 0; h, 1] : IntMatrix) ^ k = !![1, 0; h * (k : ℤ), 1] := by
  induction k with
  | zero =>
    ext row col
    fin_cases row <;> fin_cases col <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext row col
    fin_cases row <;> fin_cases col <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ]
    ring

theorem signedARun_matrix (m : ℤ) : wordMatrix (signedARun m) = !![1, 2 * m; 0, 1] := by
  by_cases nonnegative : 0 ≤ m
  · simp [wordMatrix, signedARun, nonnegative, Letter.generator, upper_triangular_pow,
      abs_of_nonneg nonnegative]
  · simp [wordMatrix, signedARun, nonnegative, Letter.generator, upper_triangular_pow,
      abs_of_neg (lt_of_not_ge nonnegative)]

theorem signedBRun_matrix (n : ℤ) : wordMatrix (signedBRun n) = !![1, 0; -2 * n, 1] := by
  by_cases nonnegative : 0 ≤ n
  · simp [wordMatrix, signedBRun, nonnegative, Letter.generator, lower_triangular_pow,
      abs_of_nonneg nonnegative]
  · simp [wordMatrix, signedBRun, nonnegative, Letter.generator, lower_triangular_pow,
      abs_of_neg (lt_of_not_ge nonnegative)]

theorem alternatingBlockWord_matrix (block : ℤ × ℤ) :
    wordMatrix (alternatingBlockWord block) = alternatingBlockMatrix block.1 block.2 := by
  rw [alternatingBlockWord, wordMatrix_append, signedARun_matrix, signedBRun_matrix]
  ext row col
  fin_cases row <;> fin_cases col <;>
    simp [alternatingBlockMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem alternatingBlockWord_countA (block : ℤ × ℤ) :
    exponentA (alternatingBlockWord block) = block.1 := by
  rw [alternatingBlockWord, exponentA_append]
  by_cases mNN : 0 ≤ block.1 <;> by_cases nNN : 0 ≤ block.2 <;>
    simp [signedARun, signedBRun, exponentA, List.count_replicate, mNN, nNN,
      abs_of_nonneg, abs_of_neg, lt_of_not_ge]

theorem alternatingBlockWord_countB (block : ℤ × ℤ) :
    exponentB (alternatingBlockWord block) = block.2 := by
  rw [alternatingBlockWord, exponentB_append]
  by_cases mNN : 0 ≤ block.1 <;> by_cases nNN : 0 ≤ block.2 <;>
    simp [signedARun, signedBRun, exponentB, List.count_replicate, mNN, nNN,
      abs_of_nonneg, abs_of_neg, lt_of_not_ge]

@[simp] theorem alternatingBlockWord_length (block : ℤ × ℤ) :
    (alternatingBlockWord block).length = block.1.natAbs + block.2.natAbs := by
  simp [alternatingBlockWord, signedARun, signedBRun]

theorem wordFromAlternatingBlocks_append (left right : List (ℤ × ℤ)) :
    wordFromAlternatingBlocks (left ++ right) =
      wordFromAlternatingBlocks left ++ wordFromAlternatingBlocks right := by
  simp [wordFromAlternatingBlocks]

theorem wordFromAlternatingBlocks_countA (blocks : List (ℤ × ℤ)) :
    exponentA (wordFromAlternatingBlocks blocks) = (blocks.map Prod.fst).sum := by
  induction blocks with
  | nil => simp [wordFromAlternatingBlocks, exponentA]
  | cons first rest ih =>
    change exponentA (alternatingBlockWord first ++ wordFromAlternatingBlocks rest) = _
    simp [exponentA_append, alternatingBlockWord_countA, ih]

theorem wordFromAlternatingBlocks_countB (blocks : List (ℤ × ℤ)) :
    exponentB (wordFromAlternatingBlocks blocks) = (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp [wordFromAlternatingBlocks, exponentB]
  | cons first rest ih =>
    change exponentB (alternatingBlockWord first ++ wordFromAlternatingBlocks rest) = _
    simp [exponentB_append, alternatingBlockWord_countB, ih]

private def BEGrowthState (X : IntMatrix) (length : ℕ) : Prop :=
  let a := X 0 0
  let b := X 0 1
  let c := X 1 0
  let d := X 1 1
  BEDecreasing a b c d ∧ X.det = 1 ∧ d % 2 = 1 ∧
    2 ≤ beDecreasingSlack a b c d ∧ (2 : ℤ) * length ≤ |a| - |d|

private theorem beSeedGrowth {m n : ℤ} (mNonzero : m ≠ 0) (nNonzero : n ≠ 0)
    (different : m ≠ n) :
    BEGrowthState (alternatingBlockMatrix m n) (m.natAbs + n.natAbs) := by
  let μ := |m|
  let ν := |n|
  let A := |1 - 4 * m * n|
  have μPositive : 1 ≤ μ := by
    have positive : 0 < μ := abs_pos.mpr mNonzero
    omega
  have νPositive : 1 ≤ ν := by
    have positive : 0 < ν := abs_pos.mpr nNonzero
    omega
  have product : |m * n| = μ * ν := abs_mul m n
  have μνGeμ : μ ≤ μ * ν := by
    nlinarith [mul_nonneg (show 0 ≤ μ by omega) (sub_nonneg.mpr νPositive)]
  have μνGeν : ν ≤ μ * ν := by
    nlinarith [mul_nonneg (sub_nonneg.mpr μPositive) (show 0 ≤ ν by omega)]
  have crossing := mul_nonneg (sub_nonneg.mpr μPositive) (sub_nonneg.mpr νPositive)
  have measures : 4 * μ * ν ≥ 2 * (μ + ν) := by nlinarith
  have seedBound : 2 * (μ + ν) ≤ A - 1 := by
    by_cases positiveProduct : 0 < m * n
    · have mn : m * n = μ * ν := (abs_of_pos positiveProduct).symm.trans product
      have Aeq : A = 4 * μ * ν - 1 := by
        unfold A
        rw [abs_of_nonpos (by nlinarith : 1 - 4 * m * n ≤ 0)]
        linarith
      have atLeastOneLong : 2 ≤ μ ∨ 2 ≤ ν := by
        by_contra! both
        have μOne : |m| = 1 := by change μ = 1; omega
        have νOne : |n| = 1 := by change ν = 1; omega
        have mBound := abs_le.mp μOne.le
        have nBound := abs_le.mp νOne.le
        have mUnit : m = -1 ∨ m = 1 := by omega
        have nUnit : n = -1 ∨ n = 1 := by omega
        rcases mUnit with rfl | rfl <;> rcases nUnit with rfl | rfl <;> norm_num at *
      rcases atLeastOneLong with longM | longN
      · have payoff := mul_nonneg (sub_nonneg.mpr νPositive) (show 0 ≤ 2 * μ - 1 by omega)
        rw [Aeq]
        nlinarith
      · have payoff := mul_nonneg (sub_nonneg.mpr μPositive) (show 0 ≤ 2 * ν - 1 by omega)
        rw [Aeq]
        nlinarith
    · have negativeProduct : m * n < 0 :=
        lt_of_le_of_ne (le_of_not_gt positiveProduct) (mul_ne_zero mNonzero nNonzero)
      have mn : -(m * n) = μ * ν := (abs_of_neg negativeProduct).symm.trans product
      have Aeq : A = 4 * μ * ν + 1 := by
        unfold A
        rw [abs_of_nonneg (by nlinarith : 0 ≤ 1 - 4 * m * n)]
        linarith
      rw [Aeq]
      linarith
  have ALower : 4 * μ * ν - 1 ≤ A := by
    have four : |4 * (m * n)| = 4 * μ * ν := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4), product]
      ring
    calc
      _ = |4 * (m * n)| - |(1 : ℤ)| := by rw [four, abs_one]
      _ ≤ |4 * (m * n) - 1| := abs_sub_abs_le_abs_sub _ _
      _ = A := by rw [abs_sub_comm]; unfold A; congr 1; ring
  have seedShape : BEDecreasing (1 - 4 * m * n) (2 * m) (-2 * n) 1 := by
    constructor
    · rw [abs_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      change 1 < 2 * μ
      omega
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      change 2 * μ < A
      nlinarith
    · rw [abs_one, abs_mul]
      norm_num
      change 1 < 2 * ν
      omega
    · rw [abs_mul]
      norm_num
      change 2 * ν < A
      nlinarith
  have seedSlack : 2 ≤ beDecreasingSlack (1 - 4 * m * n) (2 * m) (-2 * n) 1 := by
    unfold beDecreasingSlack
    rw [abs_mul, abs_mul, abs_one]
    norm_num
    change 2 ≤ A - 2 * μ - 2 * ν + 1
    linarith
  unfold BEGrowthState alternatingBlockMatrix
  rw [Matrix.det_fin_two_of]
  norm_num
  exact ⟨by simpa only [neg_mul] using seedShape, by ring,
    by simpa only [neg_mul] using seedSlack, seedBound⟩

private theorem left_matrix_entries (m n : ℤ) (X : IntMatrix) :
    (alternatingBlockMatrix m n * X) 0 0 = (1 - 4 * m * n) * X 0 0 + 2 * m * X 1 0 ∧
    (alternatingBlockMatrix m n * X) 0 1 = (1 - 4 * m * n) * X 0 1 + 2 * m * X 1 1 ∧
    (alternatingBlockMatrix m n * X) 1 0 = -2 * n * X 0 0 + X 1 0 ∧
    (alternatingBlockMatrix m n * X) 1 1 = -2 * n * X 0 1 + X 1 1 := by
  simp [alternatingBlockMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem BEGrowthState.prepend {X : IntMatrix} {length : ℕ} (state : BEGrowthState X length)
    {m n : ℤ} (mNonzero : m ≠ 0) (nNonzero : n ≠ 0) :
    BEGrowthState (alternatingBlockMatrix m n * X) (m.natAbs + n.natAbs + length) := by
  let a := X 0 0
  let b := X 0 1
  let c := X 1 0
  let d := X 1 1
  obtain ⟨shape, det, odd, slack, potential⟩ := state
  have dNonzero : d ≠ 0 := by
    change d % 2 = 1 at odd
    omega
  have actualDet : a * d - b * c = 1 := by
    simpa [Matrix.det_fin_two, a, b, c, d] using det
  obtain ⟨newShape, newSlack, newPotential⟩ := beAlternatingBlockGrowth
    (a := a) (b := b) (c := c) (d := d) shape actualDet dNonzero mNonzero nNonzero
  obtain ⟨α, β, γ, δ⟩ := left_matrix_entries m n X
  have oddNew : (-2 * n * b + d) % 2 = 1 := by
    have regroup : -2 * n * b + d = -2 * (n * b) + d := by ring
    rw [regroup]
    change d % 2 = 1 at odd
    omega
  have determinantNew : (alternatingBlockMatrix m n * X).det = 1 := by
    rw [Matrix.det_mul, det, mul_one, alternatingBlockMatrix, Matrix.det_fin_two_of]
    ring
  have absNonnegative : 0 ≤ |m| + |n| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have slackPayment := mul_le_mul_of_nonneg_left slack absNonnegative
  unfold BEGrowthState
  rw [α, β, γ, δ]
  refine ⟨newShape, determinantNew, oddNew, slack.trans newSlack, ?_⟩
  push_cast
  nlinarith [potential, newPotential, slackPayment]

private theorem beGrowth_from_block_suffix (initial : List (ℤ × ℤ)) (seed : ℤ × ℤ)
    (nonzero : ∀ b ∈ initial, b.1 ≠ 0 ∧ b.2 ≠ 0)
    (seedLeft : seed.1 ≠ 0) (seedRight : seed.2 ≠ 0) (seedDifferent : seed.1 ≠ seed.2) :
    BEGrowthState (wordMatrix (wordFromAlternatingBlocks (initial ++ [seed])))
      (wordFromAlternatingBlocks (initial ++ [seed])).length := by
  induction initial with
  | nil =>
    simpa [wordFromAlternatingBlocks, alternatingBlockWord_matrix] using
      beSeedGrowth seedLeft seedRight seedDifferent
  | cons first rest induction =>
    have tail := induction fun b mem => nonzero b (List.mem_cons.mpr (.inr mem))
    obtain ⟨leftNonzero, rightNonzero⟩ := nonzero first (by simp)
    have grown := tail.prepend leftNonzero rightNonzero
    simpa [wordFromAlternatingBlocks, wordMatrix_append, alternatingBlockWord_matrix,
      alternatingBlockWord_length] using grown

/-- The unequal-sum form of BE (3.3) for a genuine alternating paired
block representative. The trace is the exact integer word matrix,
and the exponent constraint supplies the nonparabolic seed. -/
theorem trace_length_bound_of_unequal_paired_blocks (blocks : List (ℤ × ℤ))
    (nonzero : ∀ b ∈ blocks, b.1 ≠ 0 ∧ b.2 ≠ 0)
    (different : exponentA (wordFromAlternatingBlocks blocks) ≠
      exponentB (wordFromAlternatingBlocks blocks)) :
    2 * (wordFromAlternatingBlocks blocks).length ≤
      (wordMatrix (wordFromAlternatingBlocks blocks)).trace.natAbs := by
  have someDifferent : ∃ b ∈ blocks, b.1 ≠ b.2 := by
    by_contra! allEqual
    apply different
    rw [wordFromAlternatingBlocks_countA, wordFromAlternatingBlocks_countB]
    exact congrArg List.sum (List.map_congr_left allEqual)
  obtain ⟨seed, seedMem, seedDiff⟩ := someDifferent
  obtain ⟨seedLeft, seedRight⟩ := nonzero seed seedMem
  obtain ⟨first, later, rotated⟩ := List.append_of_mem seedMem
  let earlier := first ++ [seed]
  have orig : blocks = earlier ++ later := by simpa [earlier, List.append_assoc] using rotated
  have suffixNonzero (p : ℤ × ℤ) (member : p ∈ later ++ first) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    apply nonzero
    rw [orig]
    rcases List.mem_append.mp member with right | left
    · exact List.mem_append.mpr (.inr right)
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl left)))
  have state := beGrowth_from_block_suffix (later ++ first) seed suffixNonzero
    seedLeft seedRight seedDiff
  let w := wordFromAlternatingBlocks (later ++ earlier)
  have equal : wordFromAlternatingBlocks (later ++ first ++ [seed]) = w := by
    simp [w, earlier, List.append_assoc]
  rw [equal] at state
  obtain ⟨_, _, _, _, potential⟩ := state
  let M := wordMatrix w
  have comparison : (2 : ℤ) * w.length ≤ |M.trace| := by
    have diagonal : |M 0 0| - |M 1 1| ≤ |M 0 0 + M 1 1| := by
      simpa only [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub (M 0 0) (-(M 1 1))
    rw [Matrix.trace_fin_two]
    exact potential.trans diagonal
  have former : wordFromAlternatingBlocks blocks =
      wordFromAlternatingBlocks earlier ++ wordFromAlternatingBlocks later :=
    (congrArg wordFromAlternatingBlocks orig).trans (wordFromAlternatingBlocks_append earlier later)
  have latter : w = wordFromAlternatingBlocks later ++ wordFromAlternatingBlocks earlier :=
    wordFromAlternatingBlocks_append later earlier
  have absoluteTrace : (wordMatrix w).trace = (wordMatrix (wordFromAlternatingBlocks blocks)).trace := by
    rw [former, latter, wordMatrix_append, wordMatrix_append, Matrix.trace_mul_comm]
  have length : w.length = (wordFromAlternatingBlocks blocks).length := by
    rw [former, latter, List.length_append, List.length_append, add_comm]
  change (2 : ℤ) * w.length ≤ |(wordMatrix w).trace| at comparison
  rw [length, absoluteTrace, Int.abs_eq_natAbs] at comparison
  exact_mod_cast comparison

end KiwiLean.R400
