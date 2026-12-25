import KiwiLean.R007.ExactRareToleranceShells
/-! Global side summability of the genuine two-area cost.
The dangerous negative-tolerance region can move as far as the
unequal-side drift D: exponential decay past D costs only a polynomial
in D, not exp(D). No finiteness of the unsliced early rare law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory Filter Set
open scoped ENNReal Topology
def expShellConstant (k:ℕ)(c:ℝ):ℝ≥0∞:=∑'j:ℕ,ENNReal.ofReal ((1+(j:ℝ))^k*Real.exp (-c*j))
theorem exp_shell_finite (k:ℕ){c:ℝ}(p:0<c):expShellConstant k c≠∞:=by
  have H:=((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k p)).mul_right (Real.exp c)
  apply Summable.tsum_ofReal_ne_top
  apply H.congr
  intro j
  push_cast
  rw [mul_assoc,←Real.exp_add]
  congr 2 <;> ring
theorem shifted_shell_polynomial {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(stage:Ω→ℕ)
    (F:Ω→ℝ≥0∞)(A C:ℝ≥0∞)(k:ℕ){D c:ℝ}(dp:0≤D)
    (point:∀x,F x≤C*ENNReal.ofReal (Real.exp (-c*(stage x:ℝ))))
    (cap:∀j:ℕ,μ {x|stage x≤j}≤A*ENNReal.ofReal ((1+D+(j:ℝ))^k)):
    (∫⁻x,F x ∂μ)≤(C*A*ENNReal.ofReal ((1+D)^k))*expShellConstant k c:=by
  let fee:=fun j:ℕ=>C*ENNReal.ofReal (Real.exp (-c*j))
  let mass:=fun j:ℕ=>A*ENNReal.ofReal ((1+D+j)^k)
  have E:=true_price_tail_shells μ stage F fee mass point cap 0
  simp only [Nat.zero_le,ofPred_true,Measure.restrict_univ,Nat.add_zero] at E
  apply E.trans
  rw [expShellConstant,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro j
  have jn:(0:ℝ)≤j:=Nat.cast_nonneg _
  have K:(1+D+(j:ℝ))^k≤(1+D)^k*(1+(j:ℝ))^k:=by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only[mul_nonneg dp jn]
  have O:ENNReal.ofReal ((1+D+j)^k)≤ENNReal.ofReal ((1+D)^k)*ENNReal.ofReal ((1+(j:ℝ))^k):=by
    rw [←ENNReal.ofReal_mul (by positivity)];exact ENNReal.ofReal_le_ofReal K
  dsimp only[fee,mass]
  calc _≤(C*ENNReal.ofReal (Real.exp (-c*j)))*(A*(ENNReal.ofReal ((1+D)^k)*ENNReal.ofReal ((1+(j:ℝ))^k))):=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl O)
       _=_:=by rw[ENNReal.ofReal_mul (by positivity:0≤(1+(j:ℝ))^k)];ac_rfl
#print axioms shifted_shell_polynomial
#print axioms exp_shell_finite
end KiwiLean.R007.BlockFourier.MacroBridge

