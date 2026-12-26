import KiwiLean.R033.PhysicalInteriorBound
import KiwiLean.R033.CenteredLowerInterior
import KiwiLean.R033.NegativeLimitInitial

/-! The centered lower comparison and reduction to a single
orientation of the small-end law under the coupled block hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_reference_lower (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {η : ℝ} (hp : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      b * (Measure.pi (fun _ : Fin 3 => W)).real (symmetricFourEvent F (terminalCut (d n)) 0 η)
        ≤ (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (d n)) := by
  apply centered_lower_of_interior F ν H m0 m2 W raw ind noise good
    (lt_trans (by norm_num : (0:ℝ) < 3) hg) bp I big even d4 η
  exact fun ep => physical_interior_bound F ν H W raw ind noise good hg bp I le_rfl hp ep

theorem centered_conditional_limit (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {L η : ℝ} (lp : 0 ≤ L) (hp : 0 < η)
    (initial : InitialCylinderLimits F W d L η) :
    ∃ p : ℝ, Tendsto (fun n => (terminalConditional F W L η (d n)).real
      (physicalTerminalWord F (d n) ⁻¹' negativeDegree (d n))) atTop (𝓝 p) := by
  refine negative_limit_of_initial F ν H m0 m2 W raw ind noise good
    (lt_trans (by norm_num : (0:ℝ) < 3) hg) bp I big even d4 lp η ?_ initial
  exact fun ep => physical_interior_bound F ν H W raw ind noise good hg bp I lp hp ep

#print axioms centered_reference_lower
#print axioms centered_conditional_limit
end KiwiLean.R033
