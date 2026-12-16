import KiwiLean.R412.LPObjective
import KiwiLean.R412.RationalRecovery

/-!
# R412: polynomial-depth, fixed-denominator bisection

At depth j the closed interval has endpoints a/2^j and (a+4)/2^j.
Tests are at (a+2)/2^j. The decision routine is only required to be
correct on these small dyadic rationals. A further linear number of
interval inversions recovers the exact bounded-denominator answer.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

def dyad (a j : ℕ) := (a:ℚ)/2^j
def depth (B : ℕ) := 2*B+3

def left (test : ℚ → Bool) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let a := left test j
    if test (dyad (a+2) j) then 2*a else 2*a+4

def exactValue (test : ℚ → Bool) (B : ℕ) :=
  let j := depth B
  let a := left test j
  recover B (dyad a j) (dyad (a+4) j)

variable {j a B : ℕ} {test : ℚ → Bool} {v : ℚ}

lemma dyad_den (a j : ℕ) : (dyad a j).den ≤ 2^j := by
  apply denominator_of_int (by positivity) (z := a)
  unfold dyad
  push_cast
  field_simp

lemma left_bounds (test : ℚ → Bool) (j : ℕ) :
    2^j ≤ left test j ∧ left test j + 4 ≤ 5*2^j := by
  induction j with
  | zero => norm_num [left]
  | succ j ih =>
    rw [left,pow_succ]
    split <;> omega

lemma left_short (test : ℚ → Bool) (j : ℕ) :
    Short (j+3) (dyad (left test j + 2) j) := by
  apply Short.combine (dyad_den ..)
  rw [dyad,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have he := (left_bounds test j).2
  exact_mod_cast (show left test j + 2 ≤ 2^3 * 2^j by norm_num; omega)

lemma bracket (h : ∀ q, Short (depth B+3) q → (test q = true ↔ v ≤ q))
    (hl : 1 ≤ v) (hu : v ≤ 5) (hj : j ≤ depth B) :
    dyad (left test j) j ≤ v ∧ v ≤ dyad (left test j + 4) j := by
  induction j with
  | zero => simpa [left,dyad] using And.intro hl hu
  | succ j ih =>
    obtain ⟨hl',hu'⟩ := ih (by omega)
    rw [left]
    have hm := h _ ((left_short test j).mono (by omega))
    split
    · next ht =>
      rw [show dyad (2*left test j) (j+1) = dyad (left test j) j by
        unfold dyad; push_cast; rw [pow_succ]; field_simp,
        show dyad (2*left test j + 4) (j+1) = dyad (left test j + 2) j by
          unfold dyad; push_cast; rw [pow_succ]; field_simp; ring]
      exact ⟨hl',hm.mp ht⟩
    · next ht =>
      rw [show dyad (2*left test j + 4) (j+1) = dyad (left test j + 2) j by
        unfold dyad; push_cast; rw [pow_succ]; field_simp; ring,
        show dyad (2*left test j + 4 + 4) (j+1) = dyad (left test j + 4) j by
          unfold dyad; push_cast; rw [pow_succ]; field_simp; ring]
      exact ⟨(lt_of_not_ge (mt hm.mpr ht)).le,hu'⟩

theorem exactValue_eq (h : ∀ q, Short (depth B+3) q → (test q = true ↔ v ≤ q))
    (hl : 1 ≤ v) (hu : v ≤ 5) (hd : v.den ≤ 2^B) :
    exactValue test B = v := by
  refine recover_exact ?_ ?_ (bracket h hl hu le_rfl) hd ?_
  · rw [dyad,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (left_bounds test (depth B)).1
  · rw [dyad,div_le_iff₀ (by positivity)]
    exact_mod_cast (left_bounds test (depth B)).2
  · unfold dyad
    rw [← sub_div,Nat.cast_add,add_sub_cancel_left,depth,pow_add]
    push_cast
    field_simp
    norm_num

#print axioms exactValue_eq
end KiwiLean.R412.Adaptive.ExactLP
