import KiwiLean.R412.WeightedBins
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R412 §7: resampling a successful grid

The probability of needing draw n+1 is the proportion of length-n words
all of whose entries are rejected. This finite-product computation gives
a geometric tail and, by the tail-sum formula, expected number of draws
at most two. It does not estimate the cost of constructing a single grid.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.PrivateGrid

variable {Ω : Type*} [Fintype Ω] (bad : Ω → Prop)

/-- Probability that another draw is required after n independent draws. -/
def rejectPrefix (n : ℕ) :=
  mass (fun v : Fin n → Ω => ∀ i, bad (v i)) / (Fintype.card Ω : ℝ)^n

theorem reject_eq (n : ℕ) :
    rejectPrefix bad n = (mass bad / Fintype.card Ω)^n := by
  have hh := Fintype.prod_sum (κ := fun _ : Fin n => Ω)
    (fun _ z => if bad z then (1:ℝ) else 0)
  rw [prod_const,card_univ,Fintype.card_fin,sum_boole] at hh
  rw [rejectPrefix,div_pow]
  congr 1
  unfold mass
  rw [hh,← sum_boole]
  refine sum_congr rfl ?_
  intro v _
  rw [Fintype.prod_ite_zero]
  split <;> simp_all only [prod_const_one]

variable [Nonempty Ω]

theorem rejection_ratio (h : 2*mass bad ≤ Fintype.card Ω) :
    0 ≤ mass bad / Fintype.card Ω ∧ mass bad / Fintype.card Ω ≤ 1/2 := by
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  exact ⟨by unfold mass; positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem reject_tail (h : 2*mass bad ≤ Fintype.card Ω) (n : ℕ) :
    rejectPrefix bad n ≤ (1/2:ℝ)^n := by
  rw [reject_eq]
  exact pow_le_pow_left₀ (rejection_ratio bad h).1 (rejection_ratio bad h).2 _

/-- Apply directly to Tuples.weighted_bins. The first draw counts even if
the rejection event is empty. -/
theorem expected_draws (h : 2*mass bad ≤ Fintype.card Ω) :
    ∃ T : ℝ, HasSum (rejectPrefix bad) T ∧ T ≤ 2 := by
  obtain ⟨hn,hh⟩ := rejection_ratio bad h
  refine ⟨(1-mass bad / Fintype.card Ω)⁻¹,?_,?_⟩
  · rw [show rejectPrefix bad = fun n => (mass bad / Fintype.card Ω)^n from funext (reject_eq bad)]
    exact hasSum_geometric_of_lt_one hn (by linarith)
  · exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

end KiwiLean.R412.PrivateGrid
