import KiwiLean.R398.PeelPlanPower

/-! One compensated characteristic factor for the signed
motion of the exploration tip. Its second-order term depends
only on the two moments priced by the Cardy tests. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def phase (a w d : ℝ) : ℂ := Complex.I * a * w + 3*(a:ℂ)^2*d
def factor (a w d : ℝ) := Complex.exp (phase a w d)
def drift (a w d : ℝ) : ℂ :=
  Complex.I * a * w - (a:ℂ)^2/2*((w:ℂ)^2-6*d)

theorem factor_norm (a w d : ℝ) : ‖factor a w d‖ = Real.exp (3*a^2*d) := by
  rw [factor,Complex.norm_exp]
  congr 1
  simp [phase,pow_two]

theorem cubic {x : ℂ} (h : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1+x+x^2/2)‖ ≤ ‖x‖^3 := by
  have b := Complex.exp_bound h (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  linarith only [b,show 0 ≤ ‖x‖^3 by positivity]

theorem remainder (a w d : ℝ) :
    (1+phase a w d+(phase a w d)^2/2) - (1+drift a w d) =
      (3*(a:ℂ)^2*d) * (phase a w d + Complex.I * a * w)/2 := by
  unfold phase drift
  linear_combination (a:ℂ)^2*(w:ℂ)^2/2 * Complex.I_sq

#print axioms factor_norm
#print axioms remainder

end
end KiwiLean.R404.Triangular.Drive
