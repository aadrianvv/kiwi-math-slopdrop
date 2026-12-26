import KiwiLean.R033.NegativeLimitInitial

/-! A common hypothesis for convergence of small-coefficient tests
and convergence of Gaussian tests in any finite collection of initial rows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def InitialMarkLimits (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    (d : ℕ → ℕ) (L η : ℝ) : Prop :=
  ∀ k : ℕ, ∀ S : Set (DyadicWorld F), InitialMark F k S →
    let A n := symmetricPhysicalEvent F (terminalCut (d n)) L η
    ∃ p : ℝ, Tendsto (fun n => W.real (A n ∩ S) / W.real (A n)) atTop (𝓝 p)

theorem InitialMarkLimits.cylinders {F : FBM.{0} (1/2)} {W : Measure (DyadicWorld F)}
    {d : ℕ → ℕ} {L η : ℝ} (initial : InitialMarkLimits F W d L η) :
    InitialCylinderLimits F W d L η :=
  fun _ _ _ ms => initial _ _ (initial_prefix_mark F ms)

#print axioms InitialMarkLimits.cylinders
end KiwiLean.R033
