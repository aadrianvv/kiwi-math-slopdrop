import KiwiLean.R033.SymmetricReverseWall
import KiwiLean.R033.DyadicStationarity

/-! The symmetric two-end test on the original physical realization
meets the local window hypotheses for the limiting one-end wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

theorem symmetric_history_windows (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ → ℕ} (big : Tendsto K atTop atTop)
    (h2 : ∀ n, 2 ≤ h n) (dy : ∀ n, (h n:ℝ)+2 = actualStart (K n))
    (sg : Bool) {s L η : ℝ} (lp : 0 ≤ L) (ep : 0 ≤ η)
    {P : ℕ → ProbabilityMeasure ReverseHistory}
    (law : ∀ n, MeasurePreserving (reversePhysicalHistory F (h n) (K n) sg s)
      (ProbabilityTheory.cond W (dyadicWallEvent F (h n) (K n) s
        (symmetricReverseWall s L η (K n)))) (P n : Measure _)) :
    LocalReverseWindows F P s (reverseEndWall s L η) := by
  apply symmetricReverseWall_local lp ep big
  intro j w _
  filter_upwards [big.eventually_ge_atTop j,(dyadicDepth_large big j).eventually_ge_atTop w]
    with n jn wn
  exact dyadic_observation F W ind noise (h2 n) (dy n) sg (symmetricReverseWall_cont ..)
    (fun t _ => symmetricReverseWall_nonneg lp t) (law n) jn wn

#print axioms symmetric_history_windows
end KiwiLean.R033
