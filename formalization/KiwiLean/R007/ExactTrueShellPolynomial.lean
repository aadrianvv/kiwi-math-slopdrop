import KiwiLean.R007.ExactPhysicalToleranceShells
/-! An upper envelope on the single actual low slope law is paid
twice, with at most a polynomial loss in the disparity of the sides. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
theorem true_two_shell_polynomial (q:Tilt){L:ℕ}(lp:0<L){M D:ℝ}(dn:0≤D)
    (A:ℝ≥0∞)(k:ℕ)(single:∀R:ℝ,0≤R→earlyLaw q lp (lowAt M R)≤A*ENNReal.ofReal ((1+R)^k))
    (j:ℕ):
    ((pairLaw q L).prod (pairLaw q L)) {w|genuineShell lp M D w≤j}≤
       (A*ENNReal.ofReal ((3:ℝ)^k))^2*ENNReal.ofReal ((1+D+(j:ℝ))^(k*2)):=by
  let R:=D+2*((j:ℝ)+1)
  have rn:0≤R:=by dsimp only[R];positivity
  have E:1+R≤3*(1+D+(j:ℝ)):=by dsimp only[R];linarith
  have T:earlyLaw q lp (lowAt M R)≤(A*ENNReal.ofReal ((3:ℝ)^k))*ENNReal.ofReal ((1+D+(j:ℝ))^k):=by
    apply (single R rn).trans
    rw [mul_assoc,←ENNReal.ofReal_mul (by positivity),←mul_pow]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) E k))
  apply (genuine_two_shell_mass q lp M D j).trans
  apply (pow_le_pow_left' T 2).trans_eq
  rw [mul_pow,←ENNReal.ofReal_pow (by positivity),←pow_mul]
#print axioms true_two_shell_polynomial
end KiwiLean.R007.BlockFourier.MacroBridge
