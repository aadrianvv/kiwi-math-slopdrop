import KiwiLean.R398.DiskNormalize

/-! Plug the equilateral critical normalization from R398 into R404 (4).
The near-critical pivotal estimate is an explicit input; there is no
claim here to have proved the pivotal geometry or the ratio estimate. -/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm

def euclideanArmProb (p : Set.Icc (0 : ℝ) 1) (r : ℝ) : ℝ :=
  (siteLaw p).real {ω | EuclideanArm r ω}

theorem criticalArmProb_eq (r : ℝ) : euclideanArmProb critical r = diskProb r := rfl

/-- R404 (4) at a centered source. The error budget supplied by Russo's formula
is stated at the level of the difference of the two literal arm probabilities. -/
theorem microscopicArm_from_disk {c η b M : ℝ}
    (disk : DiskPrefactor c η) (hb : 0 < b)
    (p : ℝ → Set.Icc (0 : ℝ) 1)
    (pivotal : ∀ᶠ R in atTop, |euclideanArmProb (p R) (b * R) - diskProb (b * R)| ≤
      M * b ^ (3 / 4 : ℝ) * (b * R) ^ (-armExponent)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop,
      |(b * R) ^ armExponent * euclideanArmProb (p R) (b * R) - c| ≤
        M * b ^ (3 / 4 : ℝ) + K * (b * R) ^ (-η) := by
  obtain ⟨K, hK, hD⟩ := disk
  refine ⟨K, hK, ?_⟩
  have ht : Tendsto (fun R : ℝ ↦ b * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  filter_upwards [ht.eventually hD, pivotal, eventually_gt_atTop (0 : ℝ)] with R hd hp hR
  change |(b * R) ^ armExponent * diskProb (b * R) - c| ≤ K * (b * R) ^ (-η) at hd
  have hr : 0 < b * R := mul_pos hb hR
  have hpow : 0 < (b * R) ^ armExponent := rpow_pos_of_pos hr _
  have split :
      (b * R) ^ armExponent * euclideanArmProb (p R) (b * R) - c =
        (b * R) ^ armExponent * (euclideanArmProb (p R) (b * R) - diskProb (b * R)) +
          ((b * R) ^ armExponent * diskProb (b * R) - c) := by ring
  rw [split]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos hpow]
  have hfirst := mul_le_mul_of_nonneg_left hp hpow.le
  have heq : (b * R) ^ armExponent * (M * b ^ (3 / 4 : ℝ) * (b * R) ^ (-armExponent)) =
      M * b ^ (3 / 4 : ℝ) := by
    calc
      _ = (M * b ^ (3 / 4 : ℝ)) * ((b * R) ^ armExponent * (b * R) ^ (-armExponent)) := by ring
      _ = _ := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [heq] at hfirst
  exact add_le_add hfirst hd

/-- The only critical input still needed by this adapter is the exact
quantitative comparison in R398; the near-critical bound remains separate. -/
theorem microscopicArm_from_ratio {η : ℝ} (he : 0 < η) (ratio : RatioPower η) :
    ∃ c : ℝ, 0 < c ∧ DiskPrefactor c (min η 1) ∧
      ∀ {b M : ℝ}, 0 < b → ∀ p : ℝ → Set.Icc (0 : ℝ) 1,
      (∀ᶠ R in atTop, |euclideanArmProb (p R) (b * R) - diskProb (b * R)| ≤
        M * b ^ (3 / 4 : ℝ) * (b * R) ^ (-armExponent)) →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop,
        |(b * R) ^ armExponent * euclideanArmProb (p R) (b * R) - c| ≤
          M * b ^ (3 / 4 : ℝ) + K * (b * R) ^ (-(min η 1)) := by
  obtain ⟨c, hc, _, disk, _⟩ := absolute_of_ratio he ratio
  exact ⟨c, hc, disk, fun hb p pivot ↦ microscopicArm_from_disk disk hb p pivot⟩

#print axioms microscopicArm_from_ratio

end KiwiLean.R404.Triangular
