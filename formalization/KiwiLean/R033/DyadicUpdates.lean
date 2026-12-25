import KiwiLean.R033.DyadicStationarity

/-! No stationarity assumption on weak limits of the physical histories.
The two moving walls need agree only on each fixed terminal interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

theorem dyadic_updates (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ → ℕ} (big : Tendsto K atTop atTop)
    (h2 : ∀ n, 2 ≤ h n) (dy : ∀ n, (h n:ℝ)+2 = actualStart (K n))
    (sg : Bool) {s : ℝ} {g : ℕ → ℝ → ℝ} (cg : ∀ n, Continuous (g n))
    (gp : ∀ n, ∀ t ∈ Iic s, 0 ≤ g n t)
    {P : ℕ → ProbabilityMeasure ReverseHistory}
    (law : ∀ n, MeasurePreserving (reversePhysicalHistory F (h n) (K n) sg s)
      (ProbabilityTheory.cond W (dyadicWallEvent F (h n) (K n) s (g n))) (P n : Measure _)) :
    FiniteReverseUpdates F P (reverseProposals F s) s s g := by
  intro m hm
  refine ⟨StandardReversePrefix.remote F (reverseProposals_standard F s) le_rfl hm,
    (fun n => dyadicDepth (K n) m),dyadicDepth_large big m,?_⟩
  filter_upwards [big.eventually_ge_atTop m] with n mn
  exact ⟨dyadic_observation F W ind noise (h2 n) (dy n) sg (cg n) (gp n) (law n) mn le_rfl,
    dyadic_stationarity F W ind noise (dy n) sg s (g n) (law n) mn⟩

#print axioms dyadic_updates
end KiwiLean.R033
