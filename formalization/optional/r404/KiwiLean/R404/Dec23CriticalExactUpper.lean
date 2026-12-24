import KiwiLean.R404.Dec23CriticalLocalUpper
import KiwiLean.R404.TriangularCardinalityProfiles
import KiwiLean.R398.SharpOneArm
/-! Unconditioned point probability, exact lattice normalization.
This is an upper bound only, not Stauffer's limit or a positivity claim. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_local_difference_upper (j : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(1+5/91+(j:ℝ))*|diff j (fullVolumeMass critical) n| ≤ B := by
  obtain ⟨η,c,d,hη,hc,_,_,disk,_⟩ := KiwiLean.R398.sharpOneArm
  exact critical_local_difference_upper_from_disk hc (disk.limit (lt_min hη zero_lt_one)) j

theorem critical_cluster_number_per_site_upper :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(187/91:ℝ) * (fullVolumeMass critical n / n) ≤ B := by
  obtain ⟨B,hB,H⟩ := critical_local_difference_upper 0
  refine ⟨B,hB,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with n bound hn
  rw [scaled_clusterNumber_eq critical n hn,scaledCardinalityDiff,sizeExponent_eq]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans bound

#print axioms critical_local_difference_upper
#print axioms critical_cluster_number_per_site_upper
end KiwiLean.R404.Triangular
