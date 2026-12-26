import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Uniqueness of a single Laplace row on bounded Borel probes. There is
no need to realize the penalized *path* map as an operator, to start at
stationarity, or to assume reversibility of the killed paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Filter
open scoped Topology
theorem inspection_scalar_row_unique {F:Type*} (size:F→ℝ) (step:F→F) (A B base:F→ℝ)
    (n rate C:ℝ) (nn:0≤n) (lp:0<rate) (cn:0≤C)
    (contract:∀f,size (step f)≤(rate+n)⁻¹*size f)
    (bounded:∀f,|A f-B f|≤C*size f)
    (ra:∀f,A f=base f+n*A (step f)) (rb:∀f,B f=base f+n*B (step f)) :
    A=B := by
  let r:=n*(rate+n)⁻¹
  have den:0<rate+n:=add_pos_of_pos_of_nonneg lp nn
  have rn:0≤r:=mul_nonneg nn (inv_nonneg.mpr den.le)
  have rl:r<1:=by dsimp only [r];rw [←div_eq_mul_inv,div_lt_one den];linarith
  have recur (f:F):|A f-B f|=n*|A (step f)-B (step f)|:=by
    rw [ra f,rb f,show base f+n*A (step f)-(base f+n*B (step f))=n*(A (step f)-B (step f)) by ring,
      abs_mul,abs_of_nonneg nn]
  have estimate (j:ℕ) (f:F):|A f-B f|≤r^j*(C*size f) := by
    induction j generalizing f with
    | zero =>simpa only [pow_zero,one_mul] using bounded f
    | succ j ih =>
      rw [recur f]
      calc
        _ ≤ n*(r^j*(C*size (step f))) := mul_le_mul_of_nonneg_left (ih (step f)) nn
        _ ≤ n*(r^j*(C*((rate+n)⁻¹*size f))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (contract f) cn) (pow_nonneg rn _)) nn
        _ = _ := by dsimp only [r];rw [pow_succ];ring
  funext f
  have lim:Tendsto (fun j:ℕ=>r^j*(C*size f)) atTop (𝓝 0):=by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one rn rl).mul_const (C*size f)
  have z:=ge_of_tendsto' lim (fun j=>estimate j f)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm z (abs_nonneg _)))

#print axioms inspection_scalar_row_unique
end KiwiLean.S0003
