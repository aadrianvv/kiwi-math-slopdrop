import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A concrete leafless offspring law.  Index zero gives ordinary binary
branching; index `j+1` gives a rare marker.  Its exact mean is 5/2. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace KiwiLean.S0012

def markerDegree (j : ℕ) : ℕ := 2 ^ ((j+2)^2)
def weight (j : ℕ) : ℝ := (1/2 : ℝ)^(j+2)
def markerProb (j : ℕ) : ℝ := weight j / ((markerDegree j : ℝ) - 2)

theorem markerDegree_ge (j : ℕ) : 16 ≤ markerDegree j := by
  change 2^4 ≤ (2:ℕ)^((j+2)^2)
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.zero_le j, Nat.zero_le (j*j)])

theorem markerProb_pos (j : ℕ) : 0 < markerProb j := by
  have hb : (16:ℝ) ≤ markerDegree j := by exact_mod_cast markerDegree_ge j
  exact div_pos (by unfold weight; positivity) (by linarith)

theorem weight_hasSum : HasSum weight (1/2) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right ((1/2:ℝ)^2)
  convert h using 1 <;> first | funext n; simp [weight, pow_add] | norm_num

theorem markerProb_le_weight (j : ℕ) : markerProb j ≤ weight j := by
  have hb : (16:ℝ) ≤ markerDegree j := by exact_mod_cast markerDegree_ge j
  unfold markerProb
  apply div_le_self (by unfold weight; positivity)
  linarith

theorem markerProb_summable : Summable markerProb :=
  Summable.of_nonneg_of_le (fun j => (markerProb_pos j).le) markerProb_le_weight weight_hasSum.summable

theorem totalMarker_le : (∑' j, markerProb j) ≤ 1/2 :=
  (markerProb_summable.tsum_le_tsum markerProb_le_weight weight_hasSum.summable).trans_eq weight_hasSum.tsum_eq

def degree : ℕ → ℕ
  | 0 => 2
  | j+1 => markerDegree j

def prob : ℕ → ℝ
  | 0 => 1 - ∑' j, markerProb j
  | j+1 => markerProb j

theorem prob_pos (j : ℕ) : 0 < prob j := by
  cases j with
  | zero => change 0 < 1 - _; linarith [totalMarker_le]
  | succ j => exact markerProb_pos j

theorem degree_ge_two (j : ℕ) : 2 ≤ degree j := by
  cases j with
  | zero => rfl
  | succ j => exact le_trans (by decide : 2 ≤ 16) (markerDegree_ge j)

theorem prob_hasSum : HasSum prob 1 := by
  apply (hasSum_nat_add_iff' 1).mp
  convert markerProb_summable.hasSum using 1
  · funext j; rfl
  · simp [prob]

theorem marker_size_bias (j : ℕ) :
    markerProb j * (markerDegree j : ℝ) = 2 * markerProb j + weight j := by
  have hb : (16:ℝ) ≤ markerDegree j := by exact_mod_cast markerDegree_ge j
  unfold markerProb
  field_simp [show (markerDegree j : ℝ) - 2 ≠ 0 by linarith]
  ring

theorem mean_hasSum : HasSum (fun j => prob j * (degree j : ℝ)) (5/2) := by
  apply (hasSum_nat_add_iff' 1).mp
  convert (markerProb_summable.hasSum.mul_left 2).add weight_hasSum using 1
  · funext j
    exact marker_size_bias j
  · simp [prob, degree]
    ring

/-- Countable probability on types; applying `degree` gives the offspring law. -/
def typeLaw : PMF ℕ :=
  ⟨fun j => ENNReal.ofReal (prob j), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (prob_pos j).le) prob_hasSum.summable,
      prob_hasSum.tsum_eq, ENNReal.ofReal_one])⟩

def offspringLaw : PMF ℕ := typeLaw.map degree

#print axioms KiwiLean.S0012.mean_hasSum
#print axioms KiwiLean.S0012.typeLaw
end KiwiLean.S0012
