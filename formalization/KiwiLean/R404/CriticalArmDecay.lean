import KiwiLean.R398.HalfRingBoxArm
import KiwiLean.R404.TriangularPaths

/-! Transfer critical annulus separation to the origin-cluster event
used in revealment estimates. No critical exponent is needed. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal

theorem critical_arm_decay (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ (siteLaw critical).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} < ε := by
  obtain ⟨K,_,H⟩ := critical_boxArm_small (ε/2) (half_pos hε)
  refine ⟨K*20+1, Nat.succ_pos _, ?_⟩
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans (H 0 20 (K*20) le_rfl le_rfl))
    (half_lt_self hε)
  intro ω hω
  obtain ⟨x,hx,w⟩ := (le_clusterRadius_iff_hitsLayer (Nat.succ_pos (K*20))).mp hω
  refine ⟨0,?_,x,?_,w.mono inter_subset_left⟩
  · simp [boxAround,latticeDist,siteRadius]
  · simp [boxAround,latticeDist,hx]

#print axioms critical_arm_decay
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
