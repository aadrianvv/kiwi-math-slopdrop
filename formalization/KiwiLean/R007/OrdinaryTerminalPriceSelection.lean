import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! Explicit selection of one height, one integer allowance, and one
endpoint displacement: all independent of the horizon and temperature. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Filter
open scoped Topology
theorem choose_terminal_height {K q ε:ℝ}(q0:0≤q)(q1:q<1)(eps:0<ε):
    ∃j:ℕ,K*q^j<ε/3:=by
  have h:Tendsto (fun j:ℕ=>K*q^j) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul K
  exact (h.eventually (gt_mem_nhds (by linarith only [eps]:0<ε/3))).exists
theorem choose_terminal_thresholds {a b ε:ℝ}{p:ℕ}(_a0:0≤a)(b0:0≤b)(eps:0<ε)(hp:1≤p):
    ∃w x:ℝ,0<w ∧ a/w^p≤ε/3 ∧ exp (1/2-x)*b≤ε/3:=by
  let w:=max 1 (3*a/ε)
  have w1:1≤w:=le_max_left _ _
  have wp:0<w:=zero_lt_one.trans_le w1
  have ww:w≤w^p:=by simpa only [pow_one] using (pow_le_pow_right₀ w1 hp)
  have r:3*a≤w*ε:=(div_le_iff₀ eps).mp (le_max_right _ _)
  let s:=ε/(3*(b+1))
  have sp:0<s:=by dsimp only [s];positivity
  refine ⟨w,1/2-log s,wp,?_,?_⟩
  · apply (div_le_iff₀ (pow_pos wp p)).mpr
    have rr:=mul_le_mul_of_nonneg_right ww eps.le
    linarith only [rr,r]
  · rw [show (1/2:ℝ)-(1/2-log s)=log s by ring,exp_log sp]
    have h:s*(3*(b+1))=ε:=div_mul_cancel₀ _ (by positivity)
    nlinarith only [h,sp.le]

#print axioms choose_terminal_thresholds
end KiwiLean.R007.Gaussian
