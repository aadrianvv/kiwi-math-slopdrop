import KiwiLean.R033.FlipRawLaw
import KiwiLean.R033.PhysicalShiftedCompactDecision
import KiwiLean.R033.PhysicalShiftedOriginDecision

/-! The same finite prefix cylinder detects drifted negativity after a deterministic translation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def driftOrdered (F : FBM (1/2)) (n : ℕ) (μ : ℝ) (rev : Bool)
    (z : Fin 3 → DyadicWorld F) (i : ℕ) := orderedDegree F n rev z i - μ

def driftCylinder (μ : ℝ) (m : ℕ) (J : Set ℝ) :=
  (fun v : Fin (m+1) → ℝ => fun i => v i - μ) ⁻¹' smallCylinder m J

theorem driftCylinder_meas (μ : ℝ) (m : ℕ) {J : Set ℝ} (jc : IsCompact J) :
    MeasurableSet (driftCylinder μ m J) :=
  (Measurable.of_eval fun i => (measurable_pi_apply i).sub measurable_const)
    (smallCylinder_open m jc).measurableSet

theorem driftCylinder_read {n m : ℕ} (h : m+1 ≤ terminalCut n)
    (μ : ℝ) (J : Set ℝ) (rev : Bool) (z : Fin 3 → DyadicWorld F) :
    let u := driftOrdered F n μ rev z
    let X := seqPrefix (m+1) ∘ ordinaryPhysicalStream F
    X (orderedReplica F rev z) ∈ driftCylinder μ m J ↔
      u 0 < 0 ∧ u ∈ smallNegative (m+1) J := by
  intro u X
  have eq : seqPrefix (m+1) (orderedDegree F n rev z) = X (orderedReplica F rev z) :=
    orderedDegree_prefix z h rev
  rw [←eq]
  change seqPrefix (m+1) u ∈ smallCylinder m J ↔ _
  have e (x) : finiteKac (m+1) (seqPrefix (m+1) u) x = (kac (m+1) u).eval x :=
    finite_kac_at_prefix u _ x
  simp only [smallCylinder,mem_ofPred_eq,e,smallNegative]
  rfl

theorem flipRaw_eval (n m : ℕ) (μ : ℝ) (v : Bool) (z : Fin 3 → DyadicWorld F) (x : ℝ) :
    (kac m (fun i => μ + orderedDegree F n v (flipRaw F ∘ z) i)).eval x =
      -(kac m (driftOrdered F n μ v z)).eval x := by
  simp only [kac_eval,flipRaw_ordered,driftOrdered,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem second_finite (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (L η : ℝ) (n : ℕ) : IsFiniteMeasure (secondConditional F W L η n) := by
  unfold secondConditional
  infer_instance

#print axioms flipRaw_eval
end KiwiLean.R033
