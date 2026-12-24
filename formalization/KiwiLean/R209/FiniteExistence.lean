import KiwiLean.R209.PrimeParameters
import KiwiLean.R209.TablePrime
import KiwiLean.R209.RecurrenceBoundary
import KiwiLean.R209.ManuscriptRecurrence
import KiwiLean.R209.SmallOrderFamily
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R209 §5: finite strong induction on the alphabet size

Use a strictly smaller recursive label alphabet \(2^{30}p^2\), the
actual low-LCS template table, and an auxiliary adjacent-cap word.
Tagging has an alphabet of size \(2p^3\le k\), so after taking the
requested prefix its symbols embed into the prescribed \(k\)-letter
alphabet. This proves finite existence, not the running-time claim.
-/

set_option autoImplicit false

namespace KiwiLean.R209

/-- Injective recoding preserves the matching cap on every genuine
interval; no padding positions enter the argument. -/
theorem WeakMatchingDensityCap.relabel {α β : Type*} {n : ℕ} {density : ℝ}
    {word : Fin n → α} (cap : WeakMatchingDensityCap (observeFinite word) n density)
    (encode : α → β) (distinct : Function.Injective encode) :
    WeakMatchingDensityCap (observeFinite (encode ∘ word)) n density := by
  intro lo hi hiIn pairs ordered valid
  apply cap hiIn pairs ordered
  intro q hq
  obtain ⟨lo₁, lo₂, hi₁, hi₂, separate, equality⟩ := valid q hq
  have a := hi₁.trans_le hiIn
  have b := hi₂.trans_le hiIn
  have encoded :
      encode (word ⟨q.1, a⟩) = encode (word ⟨q.2, b⟩) := by
    simpa only [observeFinite, dite_eq_left a, dite_eq_left b, Function.comp_apply, Option.some.injEq]
      using equality
  exact ⟨lo₁, lo₂, hi₁, hi₂, separate, by
    simpa only [observeFinite, dite_eq_left a, dite_eq_left b, Option.some.injEq] using distinct encoded⟩

/-- The recursive alphabet consists of both field coordinates and an
exact group number, with no discarded label. -/
private noncomputable def recursiveCode {p t : ℕ} [Fact p.Prime] :
    (ZMod p × ZMod p × Fin t) ≃ Fin (t * p ^ 2) :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring)

set_option exponentiation.threshold 2048 in
/-- Theorem 3's finite density invariant for every positive alphabet
size and every length, using only the §3 finite auxiliary existence.
Both Bertrand choices, the table family, base case, recurrence and
prefix are supplied by the actual checked proof modules. -/
theorem exists_finite_density_word_of_auxiliary
    (auxiliary : ∀ {p N : ℕ}, 2 ≤ p →
      ∃ indices : Fin N → Fin (p ^ 32), AdjacentMatchingCap (observeFinite indices) N 1 (p ^ 2))
    {k : ℕ} (positive : 0 < k) (n : ℕ) :
    ∃ word : Fin n → Fin k, WeakMatchingDensityCap (observeFinite word) n
      ((2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ)) := by
  revert positive n
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro positive n
    by_cases base : k ≤ (2 : ℕ) ^ 1600
    · let word : Fin n → Fin k := fun _ => ⟨0, positive⟩
      exact ⟨word, small_alphabet_matching_density positive base word⟩
    have large : (2 : ℕ) ^ 1600 < k := Nat.lt_of_not_ge base
    obtain ⟨p, pPrime, _, _, pLarge, tagSize, _, scale, smaller⟩ := exists_recursive_prime_parameters large
    let pFact : Fact p.Prime := ⟨pPrime⟩
    let t : ℕ := 2 ^ 30
    let b : ℕ := p / t
    let M : ℕ := t * p ^ 2
    let L : ℕ := b * p
    let N : ℕ := n ⌈/⌉ L
    have tPositive : 0 < t := by dsimp [t]; norm_num
    have tLeP : t ≤ p :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by decide : 30 ≤ 512)).trans pLarge.le
    have lPositive : 0 < L := Nat.mul_pos (Nat.div_pos tLeP tPositive) pPrime.pos
    have enough : n ≤ N * L := (ceil_block_count_bounds (n := n) lPositive).1
    have mPositive : 0 < M := Nat.mul_pos tPositive (pow_pos pPrime.pos _)
    obtain ⟨recursiveWord, recursiveCap⟩ := ih M smaller mPositive N
    obtain ⟨indices, auxiliaryCap⟩ := auxiliary (p := p) (N := N) pPrime.two_le
    obtain ⟨r, rPrime, rLarge, enoughLetters, enoughSlots, rUpper⟩ :=
      exists_template_table_prime pLarge
    let rFact : Fact r.Prime := ⟨rPrime⟩
    obtain ⟨table, tableBound⟩ :=
      exists_lowLCS_template_table_cube_root (p := p) (r := r) (b := b) rLarge enoughLetters enoughSlots rUpper
    let scoreR := 8192 * (b : ℝ) * (p : ℝ) ^ (1 / 3 : ℝ)
    let scoreCap := ⌊scoreR⌋₊
    have scoreBound : (scoreCap : ℝ) ≤ scoreR := Nat.floor_le (by dsimp [scoreR]; positivity)
    have integralTableBound (u v : Fin (p ^ 32)) (separate : u ≠ v) :
        templateScore (table u) (table v) ≤ scoreCap :=
      Nat.le_floor (tableBound u v separate)
    let code : (ZMod p × ZMod p × Fin t) ≃ Fin M := recursiveCode
    let labels (j : Fin N) : BlockLabel p t :=
      let triple := code.symm (recursiveWord j)
      ⟨triple.1, triple.2.1, triple.2.2⟩
    have encode : blockLabelCode ∘ labels = code.symm ∘ recursiveWord := by
      funext j
      rfl
    have mCast : (M : ℝ) = (2 : ℝ) ^ (30 : ℕ) * (p : ℝ) ^ (2 : ℕ) := by
      change (((2 ^ 30 : ℕ) * p ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (30 : ℕ) * (p : ℝ) ^ (2 : ℕ)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have labelCap : WeakMatchingDensityCap (observeFinite (blockLabelCode ∘ labels)) N
        ((2 : ℝ) ^ (1600 : ℕ) * ((2 : ℝ) ^ (30 : ℕ) * (p : ℝ) ^ (2 : ℕ)) ^ (-2 / 3 : ℝ)) := by
      rw [encode, ← mCast]
      exact recursiveCap.relabel code.symm code.symm.injective
    let templates (j : Fin N) := table (indices j)
    have concatenated : WeakMatchingDensityCap (observeFinite (taggedWord labels templates)) (N * L)
        ((2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ)) :=
      literal_taggedWord_interval_recurrence labels indices table tLeP scale
        labelCap auxiliaryCap scoreCap integralTableBound scoreBound
    have prefixed : WeakMatchingDensityCap (observeFinite (taggedPrefix labels templates enough)) n
        ((2 : ℝ) ^ (1600 : ℕ) * (k : ℝ) ^ (-2 / 3 : ℝ)) :=
      taggedPrefix_density_from_full labels templates enough concatenated
    have cardinality : Fintype.card (Fin 2 × Letter (ZMod p)) ≤ Fintype.card (Fin k) := by
      simpa only [card_taggedAlphabet, Fintype.card_fin] using tagSize
    let embed : (Fin 2 × Letter (ZMod p)) ↪ Fin k :=
      Classical.choice (Function.Embedding.nonempty_of_card_le cardinality)
    exact ⟨embed ∘ taggedPrefix labels templates enough, prefixed.relabel embed embed.injective⟩

#print axioms WeakMatchingDensityCap.relabel
#print axioms exists_finite_density_word_of_auxiliary

end KiwiLean.R209
