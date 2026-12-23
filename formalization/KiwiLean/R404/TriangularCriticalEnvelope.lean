import KiwiLean.R404.TriangularArmGluing
import KiwiLean.R404.Dec23CriticalWiredTrial

/-!
# Critical bounds needed to run the radial induction

The upper bound extends to all positive radii by the trivial estimate
below a fixed radius. For the lower bound we ask for an arm to one
large fixed multiple of the annulus scale. This costs a fixed factor
even at the first scale.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology
noncomputable section

structure CriticalEnvelope (M D : ℝ) : Prop where
  big : (65536:ℝ)^armExponent ≤ M
  pos : 0 < D
  prior : ∀ u : ℝ, 0 < u → u^armExponent * euclideanArmProb critical u ≤ M
  cost : ∀ s : ℕ, 2 ≤ s →
    D*(s:ℝ)^(-armExponent) ≤ (siteLaw critical).real (fullPlaneArm 0 (20*s+1)) *
      (siteLaw critical).real (openCircuit (9*s) (20*s))

theorem criticalEnvelope_of_disk {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (disk : DiskPrefactor c η) :
    ∃ M D : ℝ, CriticalEnvelope M D := by
  obtain ⟨q,qp,circ⟩ := RecordCross.critical_wired_annular_circuits
  have lim := disk.limit hη
  obtain ⟨x,hx⟩ := eventually_atTop.mp
    ((lim.eventually (eventually_gt_nhds (half_lt_self hc))).and
      (lim.eventually (eventually_lt_nhds (show c < c + 1 by linarith))))
  let d := max x 65536
  have d0 : 65536 ≤ d := le_max_right _ _
  have dp : 0 < d := by linarith
  have a : 0 ≤ armExponent := by norm_num [armExponent]
  refine ⟨max (d^armExponent) (c+1),c/2*d^(-armExponent)*q,?_,?_,?_,?_⟩
  · exact (Real.rpow_le_rpow (by norm_num) d0 a).trans (le_max_left _ _)
  · exact mul_pos (mul_pos (half_pos hc) (Real.rpow_pos_of_pos dp _)) qp
  · intro u hu
    by_cases small : u ≤ d
    · have le : euclideanArmProb critical u ≤ 1 := measureReal_le_one
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) le).trans
        ((Real.rpow_le_rpow hu.le small a).trans (le_max_left _ _))
    exact (hx u ((le_max_left x 65536).trans (not_le.mp small).le)).2.le.trans (le_max_right _ _)
  intro s hs
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have sp : 0 < (s:ℝ) := zero_lt_one.trans_le s1
  have sd := mul_pos dp sp
  have low := (hx (d*s) ((le_max_left x 65536).trans (le_mul_of_one_le_right dp.le s1))).1.le
  have contain : {ω | EuclideanArm (d*s) ω} ⊆ fullPlaneArm 0 (20*s+1) := by
    rintro ω ⟨z,hz,far⟩
    refine ⟨z,?_,mem_originCluster_iff_walk.mp hz⟩
    have le : 20*(s:ℝ) + 1 ≤ (latticeDist 0 z:ℝ) := by
      linarith only [s1,mul_le_mul_of_nonneg_right d0 sp.le,far,
        euclideanRadius_le_two_latticeDist_zero z]
    exact_mod_cast le
  have point : c/2*d^(-armExponent)*(s:ℝ)^(-armExponent) ≤
      (siteLaw critical).real (fullPlaneArm 0 (20*s+1)) := by
    refine le_trans ?_ (measureReal_mono (μ := siteLaw critical) contain)
    rw [mul_assoc,← Real.mul_rpow dp.le sp.le,Real.rpow_neg sd.le,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos sd _)).2 (by rw [mul_comm];exact low)
  rw [mul_right_comm _ (q)]
  exact mul_le_mul point (circ s (by omega)) (by positivity) measureReal_nonneg

theorem CriticalEnvelope.Mpos {M D : ℝ} (h : CriticalEnvelope M D) : 0 < M :=
  (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<65536) _).trans_le h.big

end
end KiwiLean.R404.Triangular.Pivotal
