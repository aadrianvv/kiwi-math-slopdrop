import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic
/-! An actual common exterior sphere for both translates of a compact test. -/
set_option autoImplicit false
namespace KiwiLean.S0003
open Metric Set Bornology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem compact_two_horizon (F:H→ℝ) (compact:HasCompactSupport F) (z:H) :
    ∃T:ℝ,50≤T ∧ (∀θ:H,‖θ‖=1→F (T • θ)=0) ∧ (∀θ:H,‖θ‖=1→F (z+T • θ)=0) := by
  obtain ⟨R,hr⟩:=compact.isBounded.exists_norm_le
  let T:=max 50 (R+‖z‖+1)
  have t50:50≤T:=le_max_left .. 
  have tr:R+‖z‖+1≤T:=le_max_right .. 
  have zero (x:H) (hx:R<‖x‖): F x=0:=by
    by_contra v
    exact hx.not_ge (hr _ (subset_tsupport F v))
  have normT (θ:H) (one:‖θ‖=1):‖T • θ‖=T:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤T),one,mul_one]
  refine ⟨T,t50,?_,?_⟩
  · intro θ one
    exact zero _ (by rw [normT θ one];linarith only [tr,norm_nonneg z])
  · intro θ one
    have low:‖T • θ‖ ≤ ‖z+T • θ‖+‖z‖:=by simpa only [add_sub_cancel_left] using norm_sub_le (z+T • θ) z
    rw [normT θ one] at low
    exact zero _ (by linarith)

#print axioms compact_two_horizon
end KiwiLean.S0003
