module

public import KiwiLean.P5a.PolicyCode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed density differences and pairs of policy descriptions

A single sign bit per integer suffices. To combine two binary streams,
prefix their concatenation with the length of the first stream.
-/

@[expose] public section
namespace KiwiLean.P5a.PolicyCode

open Real

/-- Signed data include both changes of rounded densities and errors in
predicting the number of retained marks. -/
def encodeSigned (l : List ℤ) : List Bool :=
  l.flatMap fun x => decide (x < 0) :: word x.natAbs

theorem encodeSigned_injective : Function.Injective encodeSigned := by
  intro l r he
  induction l generalizing r with
  | nil =>
    cases r <;> simp [encodeSigned] at he ⊢
  | cons x l ih =>
    cases r with
    | nil => simp [encodeSigned] at he
    | cons y r =>
      change decide (x < 0) :: (word x.natAbs ++ encodeSigned l) =
        decide (y < 0) :: (word y.natAbs ++ encodeSigned r) at he
      simp only [List.cons.injEq, decide_eq_decide] at he
      obtain ⟨hmag, htail⟩ := word_prefix _ _ he.2
      exact congrArg₂ List.cons (by omega) (ih htail)

theorem encodeSigned_length (l : List ℤ) :
    (encodeSigned l).length = l.length + (encode (l.map Int.natAbs)).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (decide (x < 0) :: (word x.natAbs ++ encodeSigned l)).length = _
    rw [List.length_cons, List.length_append, ih, List.length_cons, List.map_cons,
      encode_cons, List.length_append]
    omega

theorem encodeSigned_length_of_sum_le (l : List ℤ) {A : ℝ}
    (hA : 0 ≤ A) (hsum : ((l.map Int.natAbs).sum : ℝ) ≤ l.length * A) :
    ((encodeSigned l).length : ℝ) ≤ 5 * l.length * (1 + log (1 + A)) := by
  have h := encode_length_of_sum_le (l.map Int.natAbs) hA (by simpa using hsum)
  rw [List.length_map] at h
  rw [encodeSigned_length, Nat.cast_add]
  linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length)
    (Real.log_nonneg (show 1 ≤ 1 + A by linarith))]

theorem encodeSigned_length_of_two_thirds (l : List ℤ) {A : ℝ}
    (hA : 0 ≤ A) (hsum : (l.map fun x : ℤ => (x.natAbs : ℝ) ^ (2 / 3 : ℝ)).sum ≤
      l.length * A) :
    ((encodeSigned l).length : ℝ) ≤ 7 * l.length * (1 + log (1 + A)) := by
  have h := encode_length_of_two_thirds (l.map Int.natAbs) hA
    (by simpa [Function.comp_def] using hsum)
  rw [List.length_map] at h
  rw [encodeSigned_length, Nat.cast_add]
  linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length)
    (Real.log_nonneg (show 1 ≤ 1 + A by linarith))]

/-- Self-delimiting concatenation of two arbitrary binary codes. -/
def pair (p : List Bool × List Bool) : List Bool :=
  word p.1.length ++ (p.1 ++ p.2)

theorem pair_injective : Function.Injective pair := by
  intro p q h
  obtain ⟨hlen, hcat⟩ := word_prefix p.1.length q.1.length h
  obtain ⟨hl, hr⟩ := List.append_inj hcat hlen
  exact Prod.ext hl hr

theorem pair_length (p : List Bool × List Bool) :
    ((pair p).length : ℝ) ≤ 1 + 5 * p.1.length + p.2.length := by
  rw [pair, List.length_append, List.length_append]
  push_cast
  linarith only [word_length p.1.length, log_le_sub_one_of_pos
    (by positivity : 0 < 1 + (p.1.length : ℝ))]

/-- Distinct policies remain distinguishable when concatenating two
separately encoded lists. -/
theorem pair_comp_injective {α β : Type*} {f : α → List Bool} {g : β → List Bool}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fun p : α × β => pair (f p.1, g p.2)) := by
  intro p q h
  have he := pair_injective h
  exact Prod.ext (hf (congrArg Prod.fst he)) (hg (congrArg Prod.snd he))

end KiwiLean.P5a.PolicyCode
