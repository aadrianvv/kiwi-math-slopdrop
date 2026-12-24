import KiwiLean.R400.FixedDividedDifference
import KiwiLean.R400.FixedComparisonGPositive
import KiwiLean.R400.FixedLogDerivativeEstimates
import KiwiLean.R400.FixedUnivalentMarkTrigger

/-!
# The actual locally univalent exclusion in FIXED-COUNTS.md §5

Exact residues, the C² divided-difference estimate and the true
comparison-G disk lower bound give the contradiction. For the
assembled branch, (7) and the actual active geometry are explicit;
the 0.69 trigger is obtained from those active alternatives.
Variational minimizer geometry is not derived here.
-/

namespace KiwiLean.R400.FixedUnivalentExclusion

open Set Metric
open FixedUnivalentResidues FixedDividedDifference FixedComparisonGPositive FixedLogDerivativeEstimates
open FixedUnivalentMarkTrigger
noncomputable section

private theorem residue_argument_small {L : ℂ → ℂ} {b c : ℂ}
    (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (analytic : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (firstCap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv L z‖ ≤ 13/10) :
    ‖-(halfLogDifference L b c)*Complex.I‖ ≤ 13/10 := by
  have lip : LipschitzOnWith (13/10) L (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => analytic z (by simpa only [mem_closedBall, dist_zero_right] using hz))
      (fun z hz => show ‖deriv L z‖ ≤ (13/10:ℝ) from firstCap z
        (by simpa only [mem_closedBall, dist_zero_right] using hz))
  have bBall : b ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using bUnit
  have cBall : c ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall, dist_zero_right] using cUnit
  have comp := lip.dist_le_mul b bBall c cBall
  change dist (L b) (L c) ≤ (13/10:ℝ)*dist b c at comp
  rw [dist_eq_norm, dist_eq_norm] at comp
  have chord := norm_sub_le b c
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one, halfLogDifference, norm_div]
  norm_num
  linarith

/-- The exact no-critical branch cannot satisfy the actual signed
residues together with the two sharp estimates (6). -/
theorem no_univalent_of_actual_bound6 {L : ℂ → ℂ} {a b c : ℂ} (res : Residues L a b c)
    (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (holo : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ L z)
    (second : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (deriv L) z)
    (firstCap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv L z‖ ≤ 13/10)
    (secondCap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv (deriv L) z‖/2 ≤ 7/100) :
    False := by
  have near := residue_argument_small bUnit cUnit holo firstCap
  have lower := (comparisonG_re_gt_one_fifth near).trans_le (Complex.re_le_norm _)
  have upper := G_norm_le_of_residues_and_case6 res aUnit bUnit cUnit holo second firstCap secondCap
  linarith

/-- A true (7) majorant and its actual .69 marked trigger suffice;
the derivative bounds of (6) are proved, not supplied separately. -/
theorem no_univalent_of_majorant7 {W L : ℂ → ℂ} {a b c mark : ℂ}
    (res : Residues L a b c) (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (majorant : MajorantAt23 W L (1182/100)) (markUnit : ‖mark‖ ≤ 1)
    (trigger : 69/100 ≤ (L mark).re) : False := by
  have inDisk (z : ℂ) (hz : ‖z‖ ≤ 1) : z ∈ ball (0:ℂ) 23 := by
    rw [mem_ball, dist_zero_right]
    linarith
  have holo (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ L z :=
    (majorant.holomorphicL z (inDisk z hz)).differentiableAt (isOpen_ball.mem_nhds (inDisk z hz))
  have second (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (deriv L) z :=
    ((majorant.holomorphicL.deriv isOpen_ball) z (inDisk z hz)).differentiableAt
      (isOpen_ball.mem_nhds (inDisk z hz))
  exact no_univalent_of_actual_bound6 res aUnit bUnit cUnit holo second
    (fun z hz => by simpa only [show (130:ℝ)/100=13/10 by norm_num] using
      (locally_univalent_bound6 majorant markUnit trigger hz).1.le)
    (fun z hz => (locally_univalent_bound6 majorant markUnit trigger hz).2.le)

/-- The actual §5 branch from (7) and the named active geometry.
The marked .69 trigger and both (6) bounds are proved internally.
This is not a derivation of the active alternatives from a minimizer. -/
theorem no_univalent_of_majorant7_and_active_geometry {W L : ℂ → ℂ} {a b c : ℂ}
    (res : Residues L a b c) (aUnit : ‖a‖ ≤ 1) (bUnit : ‖b‖ ≤ 1) (cUnit : ‖c‖ ≤ 1)
    (majorant : MajorantAt23 W L (1182/100)) (geometry : ActiveGeometry a b c) : False := by
  obtain ⟨mark, which, trigger⟩ := marked_trigger_of_residues res (activeGeometry_large geometry)
  have markUnit : ‖mark‖ ≤ 1 := by
    rcases which with rfl | rfl | rfl
    · exact aUnit
    · exact bUnit
    · exact cUnit
  exact no_univalent_of_majorant7 res aUnit bUnit cUnit majorant markUnit trigger.le

end
end KiwiLean.R400.FixedUnivalentExclusion
