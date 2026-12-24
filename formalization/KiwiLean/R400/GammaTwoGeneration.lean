import KiwiLean.R400.AlternatingBlockLength
import KiwiLean.R400.LambdaWordMonodromy
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The marked generators generate Γ(2) modulo its common sign

Even row shears preserve the entry residues of a level-two matrix.
Center the leading entry of the longer row modulo twice the other
leading entry. Its magnitude becomes at most the other one, and
opposite parities rule out equality. The integer first-column
measure therefore decreases to an upper triangular matrix, already
a power of A up to the common sign. Both shear words are the actual
marked A/B runs used elsewhere in R400.
-/

set_option autoImplicit false

namespace KiwiLean.R400

open scoped MatrixGroups
open LambdaWordMonodromy (generatorSL wordSL wordSL_coe wordSL_nil wordSL_cons)

private theorem sub_even_multiple_emod_two (x k y : ℤ) :
    (x - 2 * k * y) % 2 = x % 2 := by
  have multiple : (2 * k * y) % 2 = 0 := by
    rw [mul_assoc, Int.mul_emod]
    norm_num
  rw [Int.sub_emod, multiple, sub_zero, Int.emod_emod]

private theorem abs_emod_two (x : ℤ) : |x| % 2 = x % 2 := by
  by_cases nonneg : 0 ≤ x
  · rw [abs_of_nonneg nonneg]
  · rw [abs_of_neg (lt_of_not_ge nonneg)]
    omega

/-- Centering in the even lattice gives an actual shear. The bound
is strict for entries of opposite parity, in both sign orientations. -/
theorem exists_gammaTwo_even_reduction (x y : ℤ) (yNonzero : y ≠ 0)
    (oppositeParity : x % 2 ≠ y % 2) : ∃ k : ℤ, |x - 2 * k * y| < |y| := by
  let t := 2 * |y|
  let q := (x + |y|) / t
  have tPos : 0 < t := mul_pos (by norm_num) (abs_pos.mpr yNonzero)
  have rLo : 0 ≤ (x + |y|) % t := Int.emod_nonneg _ tPos.ne'
  have rHi : (x + |y|) % t < t := Int.emod_lt_of_pos _ tPos
  have eq : (x + |y|) % t + t * q = x + |y| := Int.emod_add_mul_ediv _ _
  have centered : |x - t * q| ≤ |y| := by
    apply abs_le.mpr
    have size : t = 2 * |y| := rfl
    constructor <;> linarith only [rLo, rHi, eq, size]
  let k := if 0 ≤ y then q else -q
  have factor : 2 * k * y = t * q := by
    dsimp only [k]
    unfold t
    split_ifs with sign
    · rw [abs_of_nonneg sign]
      ring
    · rw [abs_of_neg (lt_of_not_ge sign)]
      ring
  refine ⟨k, lt_of_le_of_ne (by rw [factor]; exact centered) ?_⟩
  intro sameMagnitude
  apply oppositeParity
  simpa only [abs_emod_two, sub_even_multiple_emod_two] using congrArg (fun n : ℤ => n % 2) sameMagnitude

private theorem natAbs_lt_natAbs_of_abs_lt {x y : ℤ} (smaller : |x| < |y|) :
    x.natAbs < y.natAbs := by
  have smallInt : (x.natAbs : ℤ) < (y.natAbs : ℤ) := by
    simpa only [Int.natCast_natAbs] using smaller
  exact_mod_cast smallInt

private theorem recovers_after_top_shear (a b c d k : ℤ) :
    wordMatrix (signedARun k) * !![a - 2 * k * c, b - 2 * k * d; c, d] =
      (!![a, b; c, d] : IntMatrix) := by
  rw [signedARun_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem recovers_after_bottom_shear (a b c d k : ℤ) :
    wordMatrix (signedBRun (-k)) * !![a, b; c - 2 * k * a, d - 2 * k * b] =
      (!![a, b; c, d] : IntMatrix) := by
  rw [signedBRun_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def HasMarkedWordUpToSign (M : IntMatrix) : Prop :=
  ∃ word : Word, wordMatrix word = M ∨ wordMatrix word = -M

private theorem restore_after_shear {M reduced : IntMatrix} (shear : Word)
    (restore : wordMatrix shear * reduced = M) (generated : HasMarkedWordUpToSign reduced) :
    HasMarkedWordUpToSign M := by
  obtain ⟨word, lift | lift⟩ := generated
  · exact ⟨shear ++ word, Or.inl (by rw [wordMatrix_append, lift, restore])⟩
  · exact ⟨shear ++ word, Or.inr (by rw [wordMatrix_append, lift, Matrix.mul_neg, restore])⟩

private theorem generate_triangular_case (a b d : ℤ)
    (det : a * d = 1) (evenB : b % 2 = 0) : HasMarkedWordUpToSign !![a, b; 0, d] := by
  have product : a.natAbs * d.natAbs = 1 := by
    rw [← Int.natAbs_mul, det]
    rfl
  have units : a.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨d.natAbs, product.symm⟩
  have aCases : a = 1 ∨ a = -1 := by omega
  let k := b / 2
  have twiceK : 2 * k = b := by
    have eq := Int.emod_add_mul_ediv b 2
    rw [evenB, zero_add] at eq
    exact eq
  rcases aCases with h | h
  · have dOne : d = 1 := by simpa only [h, one_mul] using det
    refine ⟨signedARun k, Or.inl ?_⟩
    rw [signedARun_matrix, twiceK, h, dOne]
  · have dNeg : d = -1 := by simpa only [h, neg_one_mul, neg_eq_iff_eq_neg] using det
    refine ⟨signedARun (-k), Or.inr ?_⟩
    rw [signedARun_matrix, h, dNeg, mul_neg, twiceK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.neg_apply]

private theorem generate_by_first_column_measure :
    ∀ n : ℕ, ∀ a b c d : ℤ, a * d - b * c = 1 →
      a % 2 = 1 → b % 2 = 0 → c % 2 = 0 →
      a.natAbs + c.natAbs = n → HasMarkedWordUpToSign !![a, b; c, d] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d det oddA evenB evenC measure
    by_cases zeroC : c = 0
    · subst c
      exact generate_triangular_case a b d (by simpa only [mul_zero, sub_zero] using det) evenB
    have nonzeroA : a ≠ 0 := by omega
    have opposite : a % 2 ≠ c % 2 := by rw [oddA, evenC]; decide
    by_cases topLarger : |c| ≤ |a|
    · obtain ⟨k, decrease⟩ := exists_gammaTwo_even_reduction a c zeroC opposite
      have smaller : (a - 2 * k * c).natAbs < a.natAbs :=
        natAbs_lt_natAbs_of_abs_lt (decrease.trans_le topLarger)
      have step : (a - 2 * k * c).natAbs + c.natAbs < n := by omega
      have det' : (a - 2 * k * c) * d - (b - 2 * k * d) * c = 1 := by
        linear_combination det
      have oddA' : (a - 2 * k * c) % 2 = 1 := by rwa [sub_even_multiple_emod_two]
      have evenB' : (b - 2 * k * d) % 2 = 0 := by rwa [sub_even_multiple_emod_two]
      exact restore_after_shear (signedARun k) (recovers_after_top_shear a b c d k)
        (ih _ step _ _ _ _ det' oddA' evenB' evenC rfl)
    · obtain ⟨k, decrease⟩ := exists_gammaTwo_even_reduction c a nonzeroA (Ne.symm opposite)
      have smaller : (c - 2 * k * a).natAbs < c.natAbs :=
        natAbs_lt_natAbs_of_abs_lt (decrease.trans (lt_of_not_ge topLarger))
      have step : a.natAbs + (c - 2 * k * a).natAbs < n := by omega
      have det' : a * (d - 2 * k * b) - b * (c - 2 * k * a) = 1 := by
        linear_combination det
      have evenC' : (c - 2 * k * a) % 2 = 0 := by rwa [sub_even_multiple_emod_two]
      exact restore_after_shear (signedBRun (-k)) (recovers_after_bottom_shear a b c d k)
        (ih _ step _ _ _ _ det' oddA evenB evenC' rfl)

/-- Integer matrix version, in which the lower-right parity is
redundant because of the determinant and other three residues. -/
theorem gammaTwo_matrix_has_word_up_to_sign (M : IntMatrix) (det : M.det = 1)
    (oddA : M 0 0 % 2 = 1) (evenB : M 0 1 % 2 = 0) (evenC : M 1 0 % 2 = 0) :
    ∃ word : Word, wordMatrix word = M ∨ wordMatrix word = -M := by
  rw [Matrix.det_fin_two] at det
  have reconstructed : (!![M 0 0, M 0 1; M 1 0, M 1 1] : IntMatrix) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have generated := generate_by_first_column_measure _ _ _ _ _ det oddA evenB evenC rfl
  rw [reconstructed] at generated
  exact generated

private theorem int_two_residue_of_cast_zero {x : ℤ} (inZMod : (x : ZMod 2) = 0) :
    x % 2 = 0 := by
  have inZMod' : (x : ZMod 2) = ((0 : ℤ) : ZMod 2) := by simpa using inZMod
  simpa using (ZMod.intCast_eq_intCast_iff' x 0 2).mp inZMod'

private theorem int_two_residue_of_cast_one {x : ℤ} (inZMod : (x : ZMod 2) = 1) :
    x % 2 = 1 := by
  have inZMod' : (x : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simpa using inZMod
  simpa using (ZMod.intCast_eq_intCast_iff' x 1 2).mp inZMod'

/-- Exact level-two statement in Mathlib's special linear group:
an actual marked word equals the given matrix up to its common sign. -/
theorem gammaTwo_has_marked_word_up_to_sign (g : SL(2, ℤ))
    (levelTwo : g ∈ CongruenceSubgroup.Gamma 2) :
    ∃ word : Word, wordSL word = g ∨ wordSL word = -g := by
  obtain ⟨oddA, evenB, evenC, _⟩ := CongruenceSubgroup.Gamma_mem.mp levelTwo
  obtain ⟨word, signed | signed⟩ := gammaTwo_matrix_has_word_up_to_sign (g : IntMatrix)
    (Matrix.SpecialLinearGroup.det_coe g) (int_two_residue_of_cast_one oddA)
    (int_two_residue_of_cast_zero evenB) (int_two_residue_of_cast_zero evenC)
  · exact ⟨word, Or.inl (Subtype.ext (by simpa only [wordSL_coe] using signed))⟩
  · exact ⟨word, Or.inr (Subtype.ext
      (by simpa only [wordSL_coe, Matrix.SpecialLinearGroup.coe_neg] using signed))⟩

/-- The four literal marked generators all reduce to the identity at level two. -/
theorem generatorSL_mem_GammaTwo (letter : Letter) :
    generatorSL letter ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  cases letter <;> decide

theorem wordSL_mem_GammaTwo (word : Word) : wordSL word ∈ CongruenceSubgroup.Gamma 2 := by
  induction word with
  | nil => rw [wordSL_nil]; exact (CongruenceSubgroup.Gamma 2).one_mem
  | cons letter rest ih =>
    rw [wordSL_cons]
    exact (CongruenceSubgroup.Gamma 2).mul_mem (generatorSL_mem_GammaTwo letter) ih

/-- Level two is precisely the actual marked matrices and their negatives.
In particular the quotient by the common sign is generated by A and B. -/
theorem gammaTwo_mem_iff_marked_word_up_to_sign (g : SL(2, ℤ)) :
    g ∈ CongruenceSubgroup.Gamma 2 ↔ ∃ word : Word, wordSL word = g ∨ wordSL word = -g := by
  refine ⟨gammaTwo_has_marked_word_up_to_sign g, ?_⟩
  rintro ⟨word, equal | negEqual⟩
  · exact equal ▸ wordSL_mem_GammaTwo word
  · have signedOne : -(1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
      rw [CongruenceSubgroup.Gamma_mem]
      decide
    have signedG : -g ∈ CongruenceSubgroup.Gamma 2 := negEqual ▸ wordSL_mem_GammaTwo word
    simpa only [neg_mul, one_mul, neg_neg] using
      (CongruenceSubgroup.Gamma 2).mul_mem signedOne signedG

/-- The sign ambiguity disappears in the actual upper-half-plane deck
action. This is a generation result only; it makes no claim that every
fibre transformation has been identified with level two. -/
theorem gammaTwo_has_marked_word_action (g : SL(2, ℤ)) (levelTwo : g ∈ CongruenceSubgroup.Gamma 2) :
    ∃ word : Word, ∀ τ : UpperHalfPlane, wordSL word • τ = g • τ := by
  obtain ⟨word, equal | negEqual⟩ := gammaTwo_has_marked_word_up_to_sign g levelTwo
  · exact ⟨word, fun τ => congrArg (fun h : SL(2, ℤ) => h • τ) equal⟩
  · refine ⟨word, fun τ => ?_⟩
    rw [negEqual, ModularGroup.SL_neg_smul]

end KiwiLean.R400
