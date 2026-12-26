import KiwiLean.R033.SecondMarkLimits

/-! Two independent single-sign experiments give a four-channel Gaussian experiment, also after conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

abbrev TwinEnd (F : FBM.{0} (1/2)) := (Fin 3 → DyadicWorld F) × (Fin 3 → DyadicWorld F)

def twinLift (F : FBM.{0} (1/2)) (z : TwinEnd F) (i : Fin 3) : DyadicWorld (secondBrown F) :=
  secondLift F (z.1 i,z.2 i)

theorem twinLift_preserving (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W] :
    let V := Measure.pi fun _ : Fin 3 => W
    MeasurePreserving (twinLift F) (V.prod V) (Measure.pi fun _ : Fin 3 => secondLaw F W) := by
  intro V
  let : IsProbabilityMeasure ((W.prod W).map (secondLift F)) := secondLaw_prob W
  have law : MeasurePreserving (fun z : Fin 3 → DyadicWorld F × DyadicWorld F => secondLift F ∘ z)
      (Measure.pi (fun _ : Fin 3 => W.prod W)) (Measure.pi fun _ : Fin 3 => secondLaw F W) :=
    ⟨Measurable.of_eval (fun _ => (secondLift_meas _).comp (measurable_pi_apply _)),
      Measure.pi_map_pi (f:=fun _ => secondLift F) (fun _ => (secondLift_meas _).aemeasurable)⟩
  exact law.comp (measurePreserving_arrowProdEquivProdArrow _ _ (Fin 3)
    (fun _ => W) (fun _ => W)).symm

theorem twinLift_cond (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (L η : ℝ) (n : ℕ) :
    let V := secondConditional F W L η n
    MeasurePreserving (twinLift F) (V.prod V)
      (terminalConditional (secondBrown F) (secondLaw F W) L η n) := by
  intro V
  let G := secondBrown F
  let h := terminalCut n
  let A := secondPhysicalEvent F h L η
  let B := symmetricPhysicalEvent G h L η
  have eq : twinLift F ⁻¹' symmetricFourEvent G h L η =
      symmetricSecondEvent F h L η ×ˢ symmetricSecondEvent F h L η := by
    rw [symmetricFourEvent,physical_wall_ends]
    change twinLift F ⁻¹' endsEvent B B = endsEvent A A ×ˢ endsEvent A A
    ext z
    change ((z.1 0 ∈ A ∧ z.2 0 ∈ A) ∧ (z.1 1 ∈ A ∧ z.2 1 ∈ A)) ↔
      (z.1 0 ∈ A ∧ z.1 1 ∈ A) ∧ (z.2 0 ∈ A ∧ z.2 1 ∈ A)
    tauto
  have p := conditioned_preserving (twinLift_preserving W) (symmetricFour_meas G h L η)
  rw [eq,conditioned_square] at p
  exact p

theorem twinLift_joined (F : FBM.{0} (1/2)) (h : ℕ) (z : TwinEnd F) (j : ℝ)
    (rev sg : Bool) :
    terminalJoined j rev sg (signedTerminalFour (secondBrown F) h (twinLift F z)) =
      terminalJoined j rev true (signedTerminalFour F h (if sg then z.2 else z.1)) := by
  cases sg <;> rfl

#print axioms twinLift_cond
#print axioms twinLift_joined
end KiwiLean.R033
