import KiwiLean.R398.SharpOneArm
import KiwiLean.R404.TriangularEuclideanArmRusso

/-!
# The critical normalization in the microscopic arm estimate of R404

The R398 disk counts an open path including its starting site, under
the unconditioned fair site law. Its radius is Euclidean, in the unit
triangular embedding. Reading the finite first-exit test changes
neither this probability nor its microscopic constant. Conditioning
on the origin being open, by contrast, doubles the probability.
-/

namespace KiwiLean.R404.Triangular

open KiwiLean.R398.Arm Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology
noncomputable section

def CriticalDiskPurity : Prop :=
  ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η ≤ 1 ∧ DiskPrefactor c η

theorem criticalDiskPurity : CriticalDiskPurity := by
  obtain ⟨η,c,_,hη,hc,_,_,disk,_⟩ := KiwiLean.R398.sharpOneArm
  exact ⟨c,min η 1,hc,lt_min hη zero_lt_one,min_le_right _ _,disk⟩

theorem criticalRusso_read {r : ℝ} (hr : 0 < r) :
    (colorsOnLaw (euclideanRussoDisk r) critical).real (euclideanRussoEvent r) = diskProb r :=
  (euclideanArmProb_eq_finite hr critical).symm.trans (criticalArmProb_eq r)

/-- Normalization check: the origin itself is one of the tested sites. -/
theorem criticalArm_given_open (r : ℝ) :
    ((siteLaw critical)[|{ω : Config | ω 0 = true}]).real {ω | EuclideanArm r ω} =
      2 * diskProb r := by
  let A := {ω : Config | ω 0 = true}
  let H := {ω : Config | EuclideanArm r ω}
  have same : A ∩ H = H := by
    refine inter_eq_right.mpr ?_
    rintro ω ⟨x,hx,_⟩
    exact (mem_originCluster_iff_walk.mp hx).1
  have hm : MeasurableSet A := (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have he := cond_mul_eq_inter hm H (siteLaw critical)
  rw [same] at he
  have mass : (siteLaw critical).real A = 1/2 := open_site_mass critical 0
  have ident : ((siteLaw critical)[|A]).real H * (siteLaw critical).real A = diskProb r := by
    unfold diskProb
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul,he]
  rw [mass] at ident
  change ((siteLaw critical)[|A]).real H = _
  linarith only [ident]

/-- One positive constant works for the finite Russo test and every
bounded displacement of the center by at most two lattice units. -/
theorem criticalDiskTests :
    ∃ c η C : ℝ, 0 < c ∧ 0 < η ∧ 0 < C ∧ DiskPrefactor c η ∧
      (∀ᶠ r : ℝ in atTop,
        |r^armExponent * (colorsOnLaw (euclideanRussoDisk r) critical).real
          (euclideanRussoEvent r) - c| ≤ C * r^(-η) ∧
        ∀ z : ArmPlane, ‖z‖ ≤ 2 →
          |r^armExponent * offCenterProb critical z r - c| ≤ C * r^(-η)) ∧
      Tendsto (fun r : ℝ => r^armExponent * euclideanArmProb critical r) atTop (𝓝 c) := by
  obtain ⟨c,η,hc,hη,hη₁,disk⟩ := criticalDiskPurity
  obtain ⟨D,hD,shift⟩ := diskPrefactor_offCenter hc hη disk
  rw [min_eq_left hη₁] at shift
  have lim := disk.limit hη
  obtain ⟨K,hK,center⟩ := disk
  refine ⟨c,η,K+D,hc,hη,by positivity,⟨K,hK,center⟩,?_,lim⟩
  filter_upwards [center,shift,eventually_gt_atTop (0 : ℝ)] with r h s hr
  rw [criticalRusso_read hr]
  have nn := Real.rpow_nonneg hr.le (-η)
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (by linarith only [hD]) nn),
    fun z hz => (s z hz).trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) nn)⟩

end
end KiwiLean.R404.Triangular
