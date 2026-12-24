import KiwiLean.R007.CausalRealization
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

private theorem reflected_ordered (c : ℝ) {s t : ℝ} (h : s≤t) (i j : Fin 2) :
    ⟪(hidden i).load t,(hidden j).load s⟫ =
      ⟪parity i • (hidden i).load (c-t), parity j • (hidden j).load (c-s)⟫ := by
  have he : ⟪(hidden i).load t,(hidden j).load s⟫ = propagator (t-s) i j := by
    simpa only [show s+(t-s)=t by ring] using hidden_corr s (sub_nonneg.mpr h) i j
  have hr : ⟪(hidden j).load (c-s),(hidden i).load (c-t)⟫ = propagator (t-s) j i := by
    simpa only [show c-t+(t-s)=c-s by ring] using hidden_corr (c-t) (sub_nonneg.mpr h) j i
  have H : ⟪(hidden i).load (c-t),(hidden j).load (c-s)⟫ = propagator (t-s) j i :=
    (real_inner_comm _ _).trans hr
  rw [he,real_inner_smul_left,real_inner_smul_right,H,←mul_assoc]
  exact propagator_flip _ _ _

theorem reflected_gram (c s t : ℝ) (i j : Fin 2) :
    ⟪(hidden i).load t,(hidden j).load s⟫ =
      ⟪parity i • (hidden i).load (c-t), parity j • (hidden j).load (c-s)⟫ := by
  rcases le_total s t with h|h
  · exact reflected_ordered c h i j
  · exact (real_inner_comm _ _).trans ((reflected_ordered c h j i).trans (real_inner_comm _ _))
#print axioms reflected_gram
end KiwiLean.R007.Gaussian
