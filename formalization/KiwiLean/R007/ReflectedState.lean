import KiwiLean.R007.CausalRealization
import KiwiLean.P4a.CountableBarrier
/-! Time reversal fixes position and negates the standardized velocity.
Although the repeated-pole propagator is not symmetric, its transpose is
its velocity-reflection conjugate. Consequently a right-end soft barrier
can use the same one-sided block estimates as the left-end barrier. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

def parity (i : Fin 2) : ℝ := if i=0 then 1 else -1

theorem propagator_flip (t : ℝ) (i j : Fin 2) :
    propagator t i j = parity i * parity j * propagator t j i := by
  fin_cases i <;> fin_cases j <;> simp [parity,propagator] <;> ring

theorem reflected_gram (c s t : ℝ) (i j : Fin 2) :
    ⟪(hidden i).load t,(hidden j).load s⟫ =
      ⟪parity i • (hidden i).load (c-t), parity j • (hidden j).load (c-s)⟫ := by
  wlog h : s ≤ t generalizing i j s t
  · rw [←real_inner_comm ((hidden i).load t), ←real_inner_comm (parity i • (hidden i).load (c-t))]
    exact this t s j i (le_of_not_ge h)
  have he : ⟪(hidden i).load t,(hidden j).load s⟫ = propagator (t-s) i j := by
    simpa only [show s+(t-s)=t by ring] using hidden_corr s (sub_nonneg.mpr h) i j
  have hr : ⟪(hidden j).load (c-s),(hidden i).load (c-t)⟫ = propagator (t-s) j i := by
    simpa only [show c-t+(t-s)=c-s by ring] using hidden_corr (c-t) (sub_nonneg.mpr h) j i
  rw [he,real_inner_smul_left,real_inner_smul_right,←real_inner_comm ((hidden i).load (c-t)),hr,← mul_assoc]
  exact propagator_flip _ _ _

theorem reflected_grid_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {ι : Type} [Countable ι]
    (c : ℝ) (i : ι → Fin 2) (t a b : ι → ℝ) :
    P {w | ∀ k, J (a k • (hidden (i k)).load (t k)) w ≤ b k} =
      P {w | ∀ k, J (a k • (parity (i k) • (hidden (i k)).load (c-t k))) w ≤ b k} := by
  let x := fun k => a k • (hidden (i k)).load (t k)
  let y := fun k => a k • (parity (i k) • (hidden (i k)).load (c-t k))
  apply countable_barrier_eq (eval_process law x) (eval_process law y)
    (fun _ => eval_meas J _) (fun _ => eval_meas J _) (fun _ => eval_mean law _) (fun _ => eval_mean law _)
  intro j k
  rw [eval_cov law,eval_cov law]
  simpa only [x,y,real_inner_smul_left,real_inner_smul_right] using
    congrArg (fun z : ℝ => a j*(a k*z)) (reflected_gram c (t k) (t j) (i j) (i k))

#print axioms reflected_grid_law
end KiwiLean.R007.Gaussian
