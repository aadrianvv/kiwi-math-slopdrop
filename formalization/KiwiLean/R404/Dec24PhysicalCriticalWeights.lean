import KiwiLean.R404.Dec23FixedGPSAreaCells
import KiwiLean.R404.Dec23FixedSignedDataset

/-! Exact pathwise identification between the critical weights of the
signed occupation stencil and the two cell evaluations of the *same*
unmarked critical GPS area for each deck centre. This is not a scaling
limit and does not assume any independence of cells or thresholds. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Topology

def gpsCount {R den : ℝ} (rp : 0 < R) (dp : 0 < den) : ℝ≥0 :=
  ⟨cckCountingWeight R den, by unfold cckCountingWeight; positivity⟩

private theorem scale_weight (R den : ℝ) (rp : 0 < R) (dp : 0 < den) (w : ℝ) :
    R ^ (-volumeExponent) * w = (R^armExponent*den)*((gpsCount rp dp : ℝ)*w) := by
  have E := raw_cluster_weight_eq_cck rp dp 1
  simp only [Nat.cast_one,one_div,mul_one] at E
  rw [Real.rpow_neg rp.le,E]
  exact mul_assoc (R^armExponent*den) (cckCountingWeight R den) w

/-- Raw GPS normalization for the pair (outer-crop weight, root weight)
in `observe`. The two physical area tests use exactly the same annular
measure. The area weight is eta squared divided by the ordinary one-arm
normalizer, and the remaining multiplier is exposed. -/
theorem actual_two_cell_values (S : SignedAreaStencil)
    {R den A e : ℝ} (rp : 0 < R) (dp : 0 < den)
    (hp : 0 < S.spacing) (root : 0 ≤ S.rootScale) (outer : 0 ≤ S.outerScale)
    (A0 : 0 ≤ A) (size : A/(2*S.spacing)+1 ≤ (S.grid:ℝ))
    (he : 2*S.spacing ≤ e) (eb : e ≤ (2*S.armScale/3)/4)
    (inO : ∀z∈S.crop R, ‖scaledEquilateral R z‖ ≤ A)
    (inI : ∀z∈S.roots R, ‖scaledEquilateral R z‖ ≤ A)
    (j : S.V) (p : Icc (0:ℝ) 1) (v : ArmLabels) :
    let area := gpsPhysicalArea R (2*S.armScale/3) (S.cs j) (gpsCount rp dp) (shortcutThresholdConfig critical v)
    ((S.observe e R p v).2.1 j,(S.observe e R p v).2.2 j) =
      ((R^armExponent*den)*(area : Measure (ℝ × ℝ)).real (fixedGpsTile S.outerScale S.spacing j),
       (R^armExponent*den)*(area : Measure (ℝ × ℝ)).real (fixedGpsTile S.rootScale S.spacing j)) := by
  dsimp only
  have o := exact_old_circle_weight outer hp rp A0 size he eb inO (gpsCount rp dp) j v
  have i := exact_old_circle_weight root hp rp A0 size he eb inI (gpsCount rp dp) j v
  change (R^(-volumeExponent)*criticalCellWeight _ _ _ j, R^(-volumeExponent)*criticalCellWeight _ _ _ j) = _
  change (R^(-volumeExponent)*_,R^(-volumeExponent)*_) =
    ((R^armExponent*den)*(gpsPhysicalArea R (2*S.armScale/3) (deckCenter S.spacing j) (gpsCount rp dp)
       (shortcutThresholdConfig critical v)).toMeasure.real (fixedGpsTile S.outerScale S.spacing j),
     (R^armExponent*den)*(gpsPhysicalArea R (2*S.armScale/3) (deckCenter S.spacing j) (gpsCount rp dp)
       (shortcutThresholdConfig critical v)).toMeasure.real (fixedGpsTile S.rootScale S.spacing j))
  rw [o,i]
  exact Prod.ext (scale_weight R den rp dp _) (scale_weight R den rp dp _)

#print axioms actual_two_cell_values
end KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
end
