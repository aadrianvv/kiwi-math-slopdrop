import KiwiLean.R404.TriangularMultipointLimitInputs
import KiwiLean.R404.TriangularOffCenterArm

/-! Equate the actual marked one-arm test with a translated off-center
one-arm test, uniformly for an arbitrary real disk center. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

theorem dist_scaledEquilateral_translated {R : ℝ} (hR : 0 < R)
    (x y : Site) (z : PhysicalPlane) :
    dist (scaledEquilateral R (x+y)) z = ‖equilateral y-(R • z-equilateral x)‖ / R := by
  have he : R⁻¹ • (equilateral y-(R • z-equilateral x)) = R⁻¹ • equilateral (x+y)-z := by
    rw [equilateral_add,smul_sub,smul_sub,smul_add,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
    abel
  rw [dist_eq_norm,scaledEquilateral,← he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),div_eq_inv_mul]

theorem norm_locatedOffset {R : ℝ} (hR : 0 < R) (x : Site) (z : PhysicalPlane) :
    ‖R • z-equilateral x‖ = R*dist (scaledEquilateral R x) z := by
  have h := dist_scaledEquilateral_translated hR x 0 z
  have h0 : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
  rw [add_zero,h0,zero_sub,norm_neg] at h
  exact ((eq_div_iff hR.ne').mp h).symm.trans (mul_comm _ _)

theorem locatedPointArm_eq_shift_offCenterArm {R b : ℝ} (hR : 0 < R) (x : Site) (z : PhysicalPlane) :
    locatedPointArm R x z b =
      shiftConfig x ⁻¹' {ω | offCenterArm (R • z - equilateral x) (b*R) ω} := by
  ext ω
  constructor
  · rintro ⟨a,ha,y,hy,hw⟩
    have ha' : a = x := Set.mem_singleton_iff.mp ha
    subst a
    refine ⟨-x+y,mem_originCluster_iff_walk.mpr ?_,?_⟩
    · have h := hw.add_left (-x) (V := openSites (shiftConfig x ω)) (fun v hv => by
        change ω (x+(-x+v)) = true
        simpa only [← add_assoc,add_neg_cancel,zero_add] using (show ω v = true from hv))
      simpa only [neg_add_cancel] using h
    · have h := dist_scaledEquilateral_translated hR x (-x+y) z
      rw [← add_assoc,add_neg_cancel,zero_add] at h
      have hy' : b ≤ dist (scaledEquilateral R y) z := hy
      rw [h] at hy'
      exact (le_div_iff₀ hR).mp hy'
  · rintro ⟨y,hy,hyOut⟩
    refine ⟨x,Set.mem_singleton _,x+y,?_,?_⟩
    · change b ≤ dist (scaledEquilateral R (x+y)) z
      rw [dist_scaledEquilateral_translated hR]
      exact (le_div_iff₀ hR).mpr hyOut
    · simpa only [add_zero] using (mem_originCluster_iff_walk.mp hy).add_left x
        (V := openSites ω) (fun _ hv => hv)

theorem locatedPointArm_prob_eq_offCenter {R b : ℝ} (hR : 0 < R)
    (p : Set.Icc (0 : ℝ) 1) (x : Site) (z : PhysicalPlane) :
    (siteLaw p).real (locatedPointArm R x z b) = offCenterProb p (R • z-equilateral x) (b*R) := by
  rw [locatedPointArm_eq_shift_offCenterArm hR,← map_measureReal_apply
    (measurePreserving_shiftConfig p x).measurable (measurableSet_offCenterArm _ _),
    (measurePreserving_shiftConfig p x).map_eq]
  rfl

theorem locatedPointArm_prob_sandwich {R b e : ℝ} (hR : 0 < R)
    (p : Set.Icc (0 : ℝ) 1) (x : Site) (z : PhysicalPlane)
    (h : dist (scaledEquilateral R x) z ≤ e) :
    euclideanArmProb p ((b+e)*R) ≤ (siteLaw p).real (locatedPointArm R x z b) ∧
      (siteLaw p).real (locatedPointArm R x z b) ≤ euclideanArmProb p ((b-e)*R) := by
  rw [locatedPointArm_prob_eq_offCenter hR p x z,add_mul,sub_mul]
  apply offCenterProb_sandwich _ p
  rw [norm_locatedOffset hR x z,mul_comm e R]
  exact mul_le_mul_of_nonneg_left h hR.le

#print axioms locatedPointArm_eq_shift_offCenterArm
#print axioms locatedPointArm_prob_sandwich

end KiwiLean.R404.Triangular
