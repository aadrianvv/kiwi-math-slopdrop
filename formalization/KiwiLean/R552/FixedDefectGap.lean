import KiwiLean.R552.SubquadraticGap
import KiwiLean.R552.Occupancy

/-!
# Discrepancy at the block scale for fixed defect

On a subquadratically edited sequence, the real-activity inequalities
follow from the actual occupancy comparison.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552

theorem Profile.value_matching {V : Type*} [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    Profile.value (matchingPolynomial G) x = matchValue G x := by
  rw [matchValue,realMatchingPolynomial_eq_map,Polynomial.eval_map]
  rfl

theorem fixed_defect_gap {q s : ℕ} [NeZero q] {d : ℕ → ℕ}
    (G : ∀ n, SimpleGraph (BlockVertices q (d n))) [∀ n, DecidableRel (G n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (G n).IsRegularOfDegree (d n))
    (hw : Tendsto (fun n => (((G n).edgeSet \ (blockGraph q (d n)).edgeSet).ncard : ℝ) /
      (d n : ℝ)^2) atTop (𝓝 0))
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (G n) (q*d n-s)) :
    Tendsto (fun n => logDiscrepancy (G n) q (d n) (q * (d n : ℝ))) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => (Profile.wrong (G n) : ℝ) / (d n : ℝ)^2) atTop (𝓝 0) := by
    simpa only [Profile.wrong,Sparse.additions_card] using hw
  have he : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x →
      Profile.value (matchingPolynomial (G n)) x ≤
        Profile.value (matchingPolynomial (blockGraph q (d n))) x := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0),hreg] with n hn hr x hx
    rw [Profile.value_matching,Profile.value_matching]
    refine matchValue_le_blocks (G n) hn ?_ hr hx.le
    simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  simpa only [Profile.value_matching,logDiscrepancy] using
    Profile.subquadratic_gap G hd hreg hh he hv

#print axioms fixed_defect_gap
end KiwiLean.R552
