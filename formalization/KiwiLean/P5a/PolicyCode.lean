module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary descriptions of integer policy data

The code for a single count consists of continuation and parity bits,
terminated by one stop bit. The prefix property allows concatenation
without separators. The tangent bound for the logarithm controls the
total length by either a first or a two-thirds moment of the data.
-/

@[expose] public section
namespace KiwiLean.P5a.PolicyCode

open Real

/-- A continued word encodes the parity of the predecessor and recurses
on its quotient by two. -/
def word : ℕ → List Bool
  | 0 => [false]
  | n + 1 => true :: decide (n % 2 = 1) :: word (n / 2)
termination_by n => n
decreasing_by omega

/-- The same input word can only be parsed in one way, even if different
suffixes are allowed. -/
theorem word_prefix (m n : ℕ) {u v : List Bool} (he : word m ++ u = word n ++ v) :
    m = n ∧ u = v := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases m with
    | zero =>
      cases n <;> simp [word] at he ⊢
      exact he
    | succ m =>
      cases n with
      | zero => simp [word] at he
      | succ n =>
        rw [word, word] at he
        simp only [List.cons_append, List.cons.injEq, true_and, decide_eq_decide] at he
        obtain ⟨hd, huv⟩ := ih (m / 2) (by omega) (n / 2) he.2
        exact ⟨by omega, huv⟩

/-- Concatenated encoding of a list of nonnegative counts. -/
def encode (l : List ℕ) : List Bool := l.flatMap word

@[simp] theorem encode_nil : encode [] = [] := rfl

@[simp] theorem encode_cons (n : ℕ) (l : List ℕ) :
    encode (n :: l) = word n ++ encode l := rfl

theorem encode_injective : Function.Injective encode := by
  intro l r he
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons n r => cases n <;> simp [word] at he
  | cons m l ih =>
    cases r with
    | nil => cases m <;> simp [word] at he
    | cons n r =>
      obtain ⟨hmn, htail⟩ := word_prefix m n he
      exact congrArg₂ List.cons hmn (ih htail)

private theorem log_two_lower : (1 / 2 : ℝ) ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem word_length (n : ℕ) : ((word n).length : ℝ) ≤ 1 + 4 * log (1 + (n : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [word]
    | succ n =>
      have h : 2 * (1 + (↑(n / 2 : ℕ) : ℝ)) ≤ 1 + (↑(n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * (1 + n / 2) ≤ 1 + (n + 1) by omega)
      have hl := log_le_log (by positivity) h
      rw [log_mul (by norm_num) (by positivity)] at hl
      rw [word, List.length_cons, List.length_cons, Nat.cast_succ, Nat.cast_succ]
      linarith only [hl, log_two_lower, ih (n / 2) (by omega)]

/-- Logarithmic charge of the data before grouping counts. -/
noncomputable def logSum (l : List ℕ) : ℝ := (l.map fun n : ℕ => log (1 + (n : ℝ))).sum

theorem encode_length_logSum (l : List ℕ) :
    ((encode l).length : ℝ) ≤ l.length + 4 * logSum l := by
  induction l with
  | nil => simp [logSum]
  | cons n l ih =>
    rw [encode_cons, List.length_append, Nat.cast_add, List.length_cons, Nat.cast_succ]
    rw [show logSum (n :: l) = log (1 + n) + logSum l by simp [logSum]]
    linarith only [ih, word_length n]

/-- Jensen's inequality at a prescribed bound on the mean, proved by
summing the supporting line at `1 + A`. The empty list is allowed. -/
theorem sum_log_one_add_le {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) {A : ℝ} (hA : 0 ≤ A)
    (hsum : (l.map f).sum ≤ l.length * A) :
    (l.map (fun i => log (1 + f i))).sum ≤ l.length * log (1 + A) := by
  have ht (i : α) : log (1 + f i) ≤ log (1 + A) + (f i - A) / (1 + A) := by
    have hi := hf i
    have h := log_le_sub_one_of_pos (by positivity : 0 < (1 + f i) / (1 + A))
    rw [log_div (by positivity) (by positivity),
      show (1 + f i) / (1 + A) - 1 = (f i - A) / (1 + A) by field_simp; ring] at h
    linarith only [h]
  have h (s : List α) : (s.map (fun i => log (1 + f i))).sum ≤
      s.length * log (1 + A) + ((s.map f).sum - s.length * A) / (1 + A) := by
    induction s with
    | nil => simp
    | cons i s ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      exact (add_le_add (ht i) ih).trans_eq (by ring)
  exact (h l).trans (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) (by positivity)))

theorem logSum_le (l : List ℕ) {A : ℝ} (hA : 0 ≤ A) (hsum : (l.sum : ℝ) ≤ l.length * A) :
    logSum l ≤ l.length * log (1 + A) := by
  apply sum_log_one_add_le l (fun n => (n : ℝ)) Nat.cast_nonneg hA
  simpa using hsum

theorem encode_length_of_sum_le (l : List ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hsum : (l.sum : ℝ) ≤ l.length * A) :
    ((encode l).length : ℝ) ≤ 4 * l.length * (1 + log (1 + A)) := by
  linarith only [encode_length_logSum l, logSum_le l hA hsum, Nat.cast_nonneg (α := ℝ) l.length]

/-- The code length is controlled by the mean number of skipped and
retained bins. The convention `0 / 0 = 0` handles the empty list. -/
theorem encode_length (l : List ℕ) :
    ((encode l).length : ℝ) ≤
      4 * l.length * (1 + log (1 + (l.sum : ℝ) / l.length)) := by
  apply encode_length_of_sum_le l (by positivity)
  by_cases h : l.length = 0
  · simp [List.length_eq_zero_iff.mp h]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

/-- Charge for a rounded imbalance, which need only have a bounded
two-thirds moment. -/
theorem log_one_add_two_thirds (x : ℕ) :
    log (1 + (x : ℝ)) ≤ 1 + 3 / 2 * log (1 + (x : ℝ) ^ (2 / 3 : ℝ)) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  have hp := zero_lt_one.trans_le hx'
  have h₁ := log_le_log (by positivity) (show 1 + (x : ℝ) ≤ 2 * x by linarith)
  rw [log_mul (by norm_num) hp.ne'] at h₁
  have h₂ := log_le_log (Real.rpow_pos_of_pos hp (2 / 3 : ℝ))
    (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num))
  rw [log_rpow hp] at h₂
  linarith only [h₁, h₂, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem logSum_le_of_two_thirds (l : List ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hsum : (l.map fun x : ℕ => (x : ℝ) ^ (2 / 3 : ℝ)).sum ≤ l.length * A) :
    logSum l ≤ l.length * (1 + 3 / 2 * log (1 + A)) := by
  let f (x : ℕ) := (x : ℝ) ^ (2 / 3 : ℝ)
  have h (s : List ℕ) : logSum s ≤
      s.length + 3 / 2 * (s.map fun x => log (1 + f x)).sum := by
    induction s with
    | nil => simp [logSum]
    | cons x s ih =>
      rw [show logSum (x :: s) = log (1 + x) + logSum s by simp [logSum]]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      unfold f at ih ⊢
      linarith only [ih, log_one_add_two_thirds x]
  have hj := sum_log_one_add_le l f (fun _ => by unfold f; positivity) hA hsum
  linarith only [h l, hj]

theorem encode_length_of_two_thirds (l : List ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hsum : (l.map fun x : ℕ => (x : ℝ) ^ (2 / 3 : ℝ)).sum ≤ l.length * A) :
    ((encode l).length : ℝ) ≤ 6 * l.length * (1 + log (1 + A)) := by
  linarith only [encode_length_logSum l, logSum_le_of_two_thirds l hA hsum,
    Nat.cast_nonneg (α := ℝ) l.length]

end KiwiLean.P5a.PolicyCode
