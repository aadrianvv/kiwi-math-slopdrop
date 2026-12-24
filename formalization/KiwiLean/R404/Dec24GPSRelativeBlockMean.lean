import KiwiLean.R404.Dec24GPSRelativeOccupation

/-! The area analogue of the single-arm estimate: the error in the
conditional block mass is relatively small even when the mesh is fine.
A total variation estimate alone would lose the vanishing one-arm scale. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal BigOperators Classical

def occupiedMass (U : Set Site) (W : Finset Site) (f : Site → ℝ) (w : Config) : ℝ :=
  ∑ z∈W, (occupiedSites U {z}).indicator (fun _ => f z) w

theorem occupiedMass_expectation (U : Set Site) (u : U.Finite) (W : Finset Site)
    (f : Site → ℝ) (μ : Measure Config) [IsFiniteMeasure μ] :
    (∫w,occupiedMass U W f w ∂μ) = ∑ z∈W, μ.real (occupiedSites U {z}) * f z := by
  unfold occupiedMass
  rw [integral_finsetSum W (fun z _ => (integrable_const _).indicator (occupiedSites_measurable u {z}))]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_indicator (occupiedSites_measurable u {z}),setIntegral_const,smul_eq_mul]

theorem conditional_block_mean_price {U V : Set Site} {ℓ : ℝ} (pair : CircuitPair U V ℓ)
    (u : Domain U) (v : Domain V) (lp : 1 ≤ ℓ) (left : inner ℓ ⊆ U) (right : inner ℓ ⊆ V)
    (W : Finset Site) (near : ∀z∈W, z∈disk ℓ) (f : Site → ℝ) (nonneg : ∀z∈W, 0≤f z) :
    |(∫w,occupiedMass U W f w ∂reachLaw U (100*ℓ)) -
     (∫w,occupiedMass V W f w ∂reachLaw V (100*ℓ))| ≤
       pair.error * diskProb (49*ℓ) * ∑z∈W, f z := by
  let : IsProbabilityMeasure (reachLaw U (100*ℓ)) := by
    unfold reachLaw
    exact cond_isProbabilityMeasure (fun h => (reach_pos u (by linarith : 0≤100*ℓ)).ne' (by simp [measureReal_def,h]))
  let : IsProbabilityMeasure (reachLaw V (100*ℓ)) := by
    unfold reachLaw
    exact cond_isProbabilityMeasure (fun h => (reach_pos v (by linarith : 0≤100*ℓ)).ne' (by simp [measureReal_def,h]))
  rw [occupiedMass_expectation _ u.1,occupiedMass_expectation _ v.1,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z hz => ?_))
  rw [←sub_mul,abs_mul,abs_of_nonneg (nonneg z hz)]
  apply mul_le_mul_of_nonneg_right _ (nonneg z hz)
  have singleton : freshSites (49*ℓ) {z} = freshArm (49*ℓ) z := by ext w; simp [freshSites]
  have h := relative_multisite_occupation pair u v lp left right
    (Set.singleton_subset_iff.mpr (near z hz))
  rwa [singleton,freshArm_probability] at h

#print axioms conditional_block_mean_price
end KiwiLean.R404.GPSOccupation
end
