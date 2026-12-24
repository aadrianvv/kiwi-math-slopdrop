/- The weighted chord step in R549, equation (6). Graph counts and the
concrete polynomial envelope are separate; this is not the final bound. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace KiwiLean.R549

/-- Summing the pointwise chord bound uses the lower endpoint at least as often
as required by the residual-degree bound. No graph-specific hypothesis is used here. -/
theorem sum_chord_le_of_lower_mass {ι : Type*} (R : Finset ι)
    (value weight : ι → ℚ) (lo hi mass : ℚ)
    (hord : lo ≤ hi)
    (hchord : ∀ i ∈ R, value i ≤ (1 - weight i) * hi + weight i * lo)
    (hmass : mass ≤ ∑ i ∈ R, weight i) :
    (∑ i ∈ R, value i) ≤ ((R.card : ℚ) - mass) * hi + mass * lo := by
  calc
    (∑ i ∈ R, value i) ≤ ∑ i ∈ R, ((1 - weight i) * hi + weight i * lo) :=
      Finset.sum_le_sum hchord
    _ = (R.card : ℚ) * hi + (∑ i ∈ R, weight i) * (lo - hi) := by
      calc
        _ = ∑ i ∈ R, (hi + weight i * (lo - hi)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
          simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonpos_right hmass (sub_nonpos.mpr hord)
      linarith

end KiwiLean.R549

#print axioms KiwiLean.R549.sum_chord_le_of_lower_mass
