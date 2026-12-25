import KiwiLean.R033.SymmetricHistoryWindows
import KiwiLean.R033.ReverseLocalConvergence
import KiwiLean.R033.DyadicUpdates

/-! Conditional convergence of the reversed Gaussian history at dyadic
upper endpoints for the two-sided exponential wall. The two sign channels
have a common limiting law, determined by the one-ended boundary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

theorem dyadic_symmetric_invariant (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ → ℕ} (big : Tendsto K atTop atTop)
    (h2 : ∀ n, 2 ≤ h n) (dy : ∀ n, (h n:ℝ)+2 = actualStart (K n))
    (sg : Bool) {s L η : ℝ} (lp : 0 ≤ L)
    {P : ℕ → ProbabilityMeasure ReverseHistory}
    (law : ∀ n, MeasurePreserving (reversePhysicalHistory F (h n) (K n) sg s)
      (ProbabilityTheory.cond W (dyadicWallEvent F (h n) (K n) s
        (symmetricReverseWall s L η (K n)))) (P n : Measure _)) :
    ReverseLimitInvariant P (reverseProposals F s) s (reverseEndWall s L η) := by
  have inv := dyadic_updates F W ind noise big h2 dy sg (s:=s)
    (fun n => symmetricReverseWall_cont s L η (K n))
    (fun _ t _ => symmetricReverseWall_nonneg lp t) law
  exact inv.invariant (reverseProposals_standard F s) le_rfl
    (reverseEndWall_cont s L η) (symmetricReverseWall_eventually s L η big)

theorem dyadic_symmetric_convergence (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ → ℕ} (big : Tendsto K atTop atTop)
    (h2 : ∀ n, 2 ≤ h n) (dy : ∀ n, (h n:ℝ)+2 = actualStart (K n))
    {s L η : ℝ} (lp : 0 ≤ L) (ep : 0 ≤ η) :
    ∃ (P : Bool → ℕ → ProbabilityMeasure ReverseHistory) (μ : ProbabilityMeasure ReverseHistory),
      ReverseInvariant μ (reverseProposals F s) s (reverseEndWall s L η) ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) ∧
      ∀ sg, (∀ n, MeasurePreserving (reversePhysicalHistory F (h n) (K n) sg s)
        (ProbabilityTheory.cond W (dyadicWallEvent F (h n) (K n) s
          (symmetricReverseWall s L η (K n)))) (P sg n : Measure _)) ∧
        Tendsto (P sg) atTop (𝓝 μ) ∧
        Tendsto (fun n => (P sg n).map reverseRows) atTop (𝓝 (μ.map reverseRows)) := by
  choose P law using fun (sg : Bool) (n : ℕ) => dyadic_history_law F W ind noise
    (h2 n) (dy n) sg (s:=s) (symmetricReverseWall_cont s L η (K n))
    (fun t _ => symmetricReverseWall_nonneg lp t)
  have obs (sg : Bool) := symmetric_history_windows F W ind noise big h2 dy sg lp ep (law sg)
  have inv (sg : Bool) := dyadic_symmetric_invariant F W ind noise big h2 dy sg lp (law sg)
  have std := reverseProposals_standard F s
  have cf := reverseEndWall_cont s L η
  have pos : ∀ t ∈ Iic s, 0 ≤ reverseEndWall s L η t := fun t _ => reverseEndWall_nonneg lp t
  obtain ⟨μ,u,i,small,_⟩ := reverse_local_convergence std le_rfl cf pos (obs false) (inv false)
  refine ⟨P,μ,i,small,?_⟩
  intro sg
  have v := reverse_local_tendsto std le_rfl cf pos (obs false) (obs sg) u i (inv sg)
  exact ⟨law sg,v,ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (P sg) μ v reverseRows_continuous⟩

#print axioms dyadic_symmetric_convergence
end KiwiLean.R033
