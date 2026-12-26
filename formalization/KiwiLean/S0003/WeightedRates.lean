import KiwiLean.S0003.RelativeCost
import KiwiLean.S0003.DurationScales

/-! Rates for a relative survival error. Multiplication by the
prescribed logarithmic weight is allowed throughout. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh
open Filter Real
open scoped Topology

variable {ι : Type*} {l : Filter ι} {w x : ι → ℝ}

lemma weighted_exp (small : Tendsto x l (𝓝 0))
    (rate : Tendsto (fun i => w i * x i) l (𝓝 0)) :
    Tendsto (fun i => w i * (exp (x i)-1)) l (𝓝 0) := by
  have B := rate.abs.const_mul 2
  rw [abs_zero,mul_zero] at B
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ B
  filter_upwards [small.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < 1 by norm_num))] with i hi
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_exp_sub_one_le hi.le) (abs_nonneg _)).trans
    (le_of_eq (by ring))

lemma weighted_sqrt (nn : ∀ᶠ i in l, 0 ≤ w i)
    (rate : Tendsto (fun i => w i ^ 2 * x i) l (𝓝 0)) :
    Tendsto (fun i => w i * √(x i)) l (𝓝 0) := by
  have B := rate.sqrt
  rw [sqrt_zero] at B
  refine B.congr' ?_
  filter_upwards [nn] with i hi
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hi]

end KiwiLean.S0003.Rayleigh
