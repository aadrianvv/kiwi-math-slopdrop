import KiwiLean.R007.ReflectedGram
import KiwiLean.R007.JointGramLaw
/-! Velocity-reflected time reversal of the entire repeated-pole Gaussian path, evaluated on arbitrary countable threshold tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

theorem reflected_grid_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {ι : Type} [Countable ι]
    (c : ℝ) (i : ι → Fin 2) (t a b : ι → ℝ) :
    P {w | ∀ k, J (a k • (hidden (i k)).load (t k)) w ≤ b k} =
      P {w | ∀ k, J (a k • (parity (i k) • (hidden (i k)).load (c-t k))) w ≤ b k} := by
  let x := fun k => a k • (hidden (i k)).load (t k)
  let y := fun k => a k • (parity (i k) • (hidden (i k)).load (c-t k))
  have H := joint_gram_law law law x y (fun j k => by
    simp only [x,y,real_inner_smul_left,real_inner_smul_right]
    rw [reflected_gram c (t k) (t j) (i j) (i k)]
    simp only [real_inner_smul_left,real_inner_smul_right]
    ring)
  let A : Set (ι → ℝ) := {y | ∀ k, y k≤b k}
  have ma : MeasurableSet A := by
    simp only [A,ofPred_forall];exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k) measurable_const
  exact H.measure_mem_eq ma
#print axioms reflected_grid_law
end KiwiLean.R007.Gaussian
