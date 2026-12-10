module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Hankel remainder constants

NIST DLMF 10.17.1 defines the coefficient used below. Section 10.17(iii)
permits three even terms and two odd terms of 10.17.3 for orders two
through five. Their first omitted terms are respectively `a₆` and `a₅`.
The finite remainder estimates are the external premise in this file.
-/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset

/-- The rational Hankel coefficient from DLMF 10.17.1. -/
def hankelA (ν k : ℕ) : ℚ :=
  (∏ i ∈ range k, (4*(ν:ℚ)^2 - (2*(i:ℚ)+1)^2)) / ((k.factorial:ℚ)*8^k)

/-- The term before the alternating sign in the Hankel sums. -/
noncomputable def hankelTerm (ν k : ℕ) (z : ℝ) : ℝ :=
  (hankelA ν k : ℝ) / z^k

/-- The oscillating phase of Bessel's expansion at positive real argument. -/
noncomputable def hankelPhase (ν : ℕ) (z : ℝ) : ℝ :=
  z - (ν:ℝ)*Real.pi/2 - Real.pi/4

/-- DLMF §10.17(iii) permits the even and odd truncation lengths used here. -/
theorem hankel_split_thresholds {ν : ℕ} (hν : ν ≤ 5) :
    max ((ν:ℝ)/2 - 1/4) 1 ≤ 3 ∧ max ((ν:ℝ)/2 - 3/4) 1 ≤ 2 := by
  have hh : (ν:ℝ) ≤ 5 := by exact_mod_cast hν
  constructor <;> rw [max_le_iff] <;> constructor <;> linarith

private def ratBudget (ν : ℕ) : ℚ :=
  |hankelA ν 1|/150^1 + |hankelA ν 2|/150^2 + |hankelA ν 3|/150^3 +
    |hankelA ν 4|/150^4 + |hankelA ν 5|/150^5 + |hankelA ν 6|/150^6

private theorem ratBudget_lt {ν : ℕ} (hν : 2 ≤ ν) (hν' : ν ≤ 5) :
    ratBudget ν < 86/1000 := by
  interval_cases ν <;> decide +kernel

private theorem term_le_at_150 (ν k : ℕ) {z : ℝ} (hz : 150 ≤ z) :
    |hankelTerm ν k z| ≤ |hankelA ν k| / (150:ℝ)^k := by
  have h150 : (0:ℝ) < 150 := by norm_num
  rw [hankelTerm, abs_div, abs_of_pos (pow_pos (h150.trans_le hz) _), Rat.cast_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos h150 _) (pow_le_pow_left₀ h150.le hz _)

private theorem term_budget_lt {ν : ℕ} (hν : 2 ≤ ν) (hν' : ν ≤ 5)
    {z : ℝ} (hz : 150 ≤ z) :
    |hankelTerm ν 1 z| + |hankelTerm ν 2 z| + |hankelTerm ν 3 z| +
      |hankelTerm ν 4 z| + |hankelTerm ν 5 z| + |hankelTerm ν 6 z| < 86/1000 := by
  have hr : (ratBudget ν : ℝ) < ((86 : ℚ)/1000 : ℚ) := by
    exact_mod_cast ratBudget_lt hν hν'
  have hle : |hankelTerm ν 1 z| + |hankelTerm ν 2 z| + |hankelTerm ν 3 z| +
      |hankelTerm ν 4 z| + |hankelTerm ν 5 z| + |hankelTerm ν 6 z| ≤ (ratBudget ν : ℝ) := by
    simp only [ratBudget, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (term_le_at_150 ν 1 hz) (term_le_at_150 ν 2 hz)) (term_le_at_150 ν 3 hz))
      (term_le_at_150 ν 4 hz)) (term_le_at_150 ν 5 hz)) (term_le_at_150 ν 6 hz)
  exact hle.trans_lt (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hr)

/-- Bound for the perturbation obtained from the two DLMF remainders. -/
theorem hankel_split_error_bound {ν : ℕ} {z c s eEven eOdd : ℝ}
    (hν : 2 ≤ ν) (hν' : ν ≤ 5) (hz : 150 ≤ z) (hc : |c| ≤ 1) (hs : |s| ≤ 1)
    (he : |eEven| ≤ |hankelTerm ν 6 z|) (ho : |eOdd| ≤ |hankelTerm ν 5 z|) :
    |c*(-hankelTerm ν 2 z + hankelTerm ν 4 z + eEven) -
      s*(hankelTerm ν 1 z - hankelTerm ν 3 z + eOdd)| < 86/1000 := by
  let E := -hankelTerm ν 2 z + hankelTerm ν 4 z + eEven
  let O := hankelTerm ν 1 z - hankelTerm ν 3 z + eOdd
  have hE : |E| ≤ |hankelTerm ν 2 z| + |hankelTerm ν 4 z| + |hankelTerm ν 6 z| := by
    dsimp only [E]
    apply (abs_add_le _ _).trans
    apply add_le_add _ he
    simpa only [abs_neg] using abs_add_le (-hankelTerm ν 2 z) (hankelTerm ν 4 z)
  have hO : |O| ≤ |hankelTerm ν 1 z| + |hankelTerm ν 3 z| + |hankelTerm ν 5 z| := by
    dsimp only [O]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ho
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (hankelTerm ν 1 z) (-hankelTerm ν 3 z)
  have habs₁ : |c*E| ≤ |E| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (abs_nonneg E)
  have habs₂ : |s*O| ≤ |O| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (abs_nonneg O)
  change |c*E - s*O| < _
  calc
    |c*E - s*O| ≤ |c*E| + |s*O| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (c*E) (-(s*O))
    _ ≤ |E| + |O| := add_le_add habs₁ habs₂
    _ < 86/1000 := by linarith [term_budget_lt hν hν' hz]

/-- External real remainder estimates from DLMF §10.17(iii), in the finite
cosine and sine truncations of 10.17.3. `J` denotes the Bessel family
evaluated at natural order and positive real argument. -/
def HankelRealRemainder (J : ℕ → ℝ → ℝ) : Prop :=
  ∀ ν z, 2 ≤ ν → ν ≤ 5 → 0 < z →
    ∃ eEven eOdd : ℝ,
      |eEven| ≤ |hankelTerm ν 6 z| ∧ |eOdd| ≤ |hankelTerm ν 5 z| ∧
        J ν z = Real.sqrt (2/(Real.pi*z)) *
          (Real.cos (hankelPhase ν z) * (1-hankelTerm ν 2 z+hankelTerm ν 4 z+eEven) -
            Real.sin (hankelPhase ν z) * (hankelTerm ν 1 z-hankelTerm ν 3 z+eOdd))

/-- Leading cosine approximation with the required error strictly below (0.1). -/
theorem hankel_error_of_real_remainders {J : ℕ → ℝ → ℝ} (hJ : HankelRealRemainder J)
    {ν : ℕ} {z : ℝ} (hν : 2 ≤ ν) (hν' : ν ≤ 5) (hz : 150 ≤ z) :
    ∃ E : ℝ, |E| < 1/10 ∧
      J ν z = Real.sqrt (2/(Real.pi*z)) * (Real.cos (hankelPhase ν z) + E) := by
  obtain ⟨eEven, eOdd, he, ho, heq⟩ := hJ ν z hν hν' (by linarith)
  let c := Real.cos (hankelPhase ν z)
  let s := Real.sin (hankelPhase ν z)
  let E := c*(-hankelTerm ν 2 z+hankelTerm ν 4 z+eEven) -
    s*(hankelTerm ν 1 z-hankelTerm ν 3 z+eOdd)
  refine ⟨E, ?_, ?_⟩
  · have h := hankel_split_error_bound hν hν' hz
      (Real.abs_cos_le_one (hankelPhase ν z)) (Real.abs_sin_le_one (hankelPhase ν z)) he ho
    exact h.trans (by norm_num)
  · rw [heq]
    congr 1
    dsimp only [E, c, s]
    ring

#print axioms hankel_split_thresholds
#print axioms hankel_split_error_bound
#print axioms hankel_error_of_real_remainders

end KiwiLean.Audit1_1
