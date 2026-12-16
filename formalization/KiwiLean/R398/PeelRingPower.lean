import KiwiLean.R398.PeelDecay

/-!
# A power for a short arc from a single-ring estimate

For the scales 4ε and √ε the exponent is explicit. No convergence
at varying aspect ratio is necessary, only a gap below one for
the fixed-size bridge event on each ring.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

def ringExponent (p : ℝ) := -log p / (2 * log 32)

theorem ringExponent_pos {p : ℝ} (pos : 0 < p) (gap : p < 1) : 0 < ringExponent p :=
  div_pos (neg_pos.mpr (log_neg pos gap))
    (mul_pos (by norm_num) (log_pos (by norm_num)))

theorem ringExponent_eq {p : ℝ} (pos : 0 < p) : (32:ℝ)^(-(2*ringExponent p)) = p := by
  rw [rpow_def_of_pos (by norm_num)]
  have l := log_pos (by norm_num : (1:ℝ) < 32)
  rw [show log 32 * -(2*ringExponent p) = log p by unfold ringExponent;field_simp]
  exact exp_log pos

theorem short_scale {ε : ℝ} (ep : 0 < ε) (small : ε ≤ 1/100) : 4*ε ≤ √ε := by
  apply le_sqrt_of_sq_le
  nlinarith only [ep,mul_le_mul_of_nonneg_right small ep.le]

theorem ring_count {p ε : ℝ} (pos : 0 < p) (gap : p < 1) (ep : 0 < ε) (small : ε ≤ 1/100) :
    ∃ n : ℕ, 32^n*(4*ε) ≤ √ε ∧ p^n ≤ 128^(2*ringExponent p)*ε^(ringExponent p) := by
  have fit : 1 ≤ √ε/(4*ε) := (one_le_div (by positivity)).mpr (short_scale ep small)
  obtain ⟨n,l,r⟩ := exists_nat_pow_near fit (by norm_num : (1:ℝ) < 32)
  refine ⟨n,(le_div_iff₀ (by positivity)).mp l,?_⟩
  rw [div_lt_iff₀ (by positivity),pow_succ] at r
  have small_inv : ((32:ℝ)^n)⁻¹ ≤ 128*√ε := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos ep)
    rw [one_mul]
    linarith only [r,congrArg (fun x : ℝ => (32:ℝ)^n * x) (sq_sqrt ep.le)]
  let b := ringExponent p
  have bp := ringExponent_pos pos gap
  calc
    p^n = (((32:ℝ)^n)⁻¹)^(2*b) := by
      rw [inv_rpow (by positivity),← rpow_neg (by positivity),
        ← rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),
        rpow_mul_natCast (by norm_num),ringExponent_eq pos]
    _ ≤ (128*√ε)^(2*b) := rpow_le_rpow (by positivity) small_inv (by unfold b;positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),sqrt_eq_rpow,← rpow_mul ep.le,
        show (1:ℝ)/2*(2*b)=b by ring]

theorem arm_power {V : Set Site} {ρ : Site → ℝ} {ε p : ℝ}
    (fin : V.Finite) (lip : MeshBound V ρ (2*ε))
    (ep : 0 < ε) (small : ε ≤ 1/100) (pos : 0 < p) (gap : p < 1)
    (block : Blocked V ρ (4*ε) (√ε) p) :
    (siteLaw critical).real (arm V ρ (2*ε) (√ε)) ≤
      128^(2*ringExponent p)*ε^(ringExponent p) := by
  obtain ⟨n,fits,decay⟩ := ring_count pos gap ep small
  exact (arm_geometric fin lip (by positivity) (by linarith) (by linarith)
    pos.le block n fits).trans decay

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
