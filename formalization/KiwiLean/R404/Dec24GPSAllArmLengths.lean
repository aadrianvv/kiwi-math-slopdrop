import KiwiLean.R404.Dec24GPSAreaRatio
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularArmProbabilityBounds
import Mathlib.Topology.Order.LiminfLimsup

/-! The very same GPS square normalization supplied by the rank-16
result controls every site and every positive integer arm scale. This is
a real envelope, rather than a separate near-diagonal percolation input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_axial_le_original {n : ℕ} (np : 0<n) (z : Site) :
    (siteLaw critical).real (fullPlaneArm z n) ≤ gpsAreaBox ((n:ℝ)/4) := by
  rw [fullPlaneArm_measureReal_eq_origin critical z]
  have first : (siteLaw critical).real (fullPlaneArm 0 n) ≤ diskProb ((n:ℝ)/2) := by
    apply measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨y,far,path⟩
    refine ⟨y,mem_originCluster_iff_walk.mpr path,?_⟩
    rw [latticeDist,sub_zero] at far
    have d : (n:ℝ) ≤ (siteRadius y:ℝ) := by exact_mod_cast far
    linarith only [d,latticeRadius_le_twice_euclidean y]
  refine first.trans ?_
  rw [show (n:ℝ)/4=(n:ℝ)/2/2 by ring]
  exact disk_le_half_square (by positivity)

theorem critical_axial_majorant_from_gps {c : ℝ}
    (box : Tendsto (fun r : ℝ => r^armExponent*gpsAreaBox r) atTop (𝓝 c)) :
    ∃ K : ℝ, 0≤K ∧ ∀ z : Site, ∀ n : ℕ, 0<n →
      (siteLaw critical).real (fullPlaneArm z n) ≤ K * (n:ℝ)^(-armExponent) := by
  have grow : Tendsto (fun n : ℕ => (n:ℝ)/4) atTop atTop := by
    simpa [div_eq_mul_inv,mul_comm] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : 0<(4:ℝ)⁻¹)
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)/4)^armExponent*gpsAreaBox ((n:ℝ)/4))
      atTop (𝓝 c) := box.comp grow
  obtain ⟨M,hM⟩ := lim.bddAbove_range
  let K := (4:ℝ)^armExponent*(max 0 M)
  refine ⟨K,mul_nonneg (by positivity) (le_max_left _ _),?_⟩
  intro z n np
  have pos : 0<(n:ℝ)^armExponent := Real.rpow_pos_of_pos (by exact_mod_cast np) _
  have split : (4:ℝ)^armExponent*((n:ℝ)/4)^armExponent=(n:ℝ)^armExponent := by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity)];congr 1;ring
  have all : (n:ℝ)^armExponent * gpsAreaBox ((n:ℝ)/4) ≤ K := by
    rw [←split,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hM (mem_range_self n)).trans (le_max_right 0 M)) (by positivity)
  have step := (mul_le_mul_of_nonneg_left (critical_axial_le_original np z) pos.le).trans all
  rw [Real.rpow_neg (Nat.cast_nonneg _),←div_eq_mul_inv]
  exact (le_div_iff₀ pos).mpr ((mul_comm _ _).le.trans step)

#print axioms critical_axial_majorant_from_gps
end KiwiLean.R404.Triangular.AreaAmplitude
end
