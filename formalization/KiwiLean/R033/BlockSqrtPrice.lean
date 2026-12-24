import KiwiLean.R033.DyadicGroupScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! The exact algebra needed when stitching the l-by-m iid blocks.
In particular the within-block fourth costs are exponentially small
in the dyadic index even when only a logarithmic original second
moment is given. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

theorem dyadic_sqrt_price {m l B k:ℝ} (m1:1≤m)(l0:0≤l)(B0:0≤B)(kp:0<k)(km:k^4≤m):
    √((m+1)*(B*l^2)) ≤ (B+1)*l*m/k^2:=by
  have m0:0≤m:=by linarith
  have sk:k^2≤√m:=Real.le_sqrt_of_sq_le (by nlinarith only [km])
  have sq:√m*k^2≤m:=by
    calc _ ≤ √m*√m:=mul_le_mul_of_nonneg_left sk (sqrt_nonneg m)
         _ = _ :=Real.mul_self_sqrt m0
  have a:(m+1)*(B*l^2)≤((B+1)*l*√m)^2:=by
    calc _ ≤ (2*m)*(B*l^2):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
         _ = (2*B)*(m*l^2):=by ring
         _ ≤ (B+1)^2*(m*l^2):=mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg B]) (by positivity)
         _ = _ :=by rw [mul_pow,mul_pow,Real.sq_sqrt m0];ring
  have b:√((m+1)*(B*l^2))≤(B+1)*l*√m:=(Real.sqrt_le_iff).mpr ⟨by positivity,a⟩
  apply b.trans
  apply (le_div_iff₀ (sq_pos_of_pos kp)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left sq (by positivity)

theorem eventually_mesh_log (γ:ℝ):
    ∀ᶠ i:ℕ in atTop,((i:ℝ)+1)^γ ≤ (meshSize i:ℝ)^2:=by
  let c:=⌈γ⌉₊
  have h:=mesh_exponential_little c
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi
  have hk:0<(meshSize i:ℝ):=by exact_mod_cast (dyadic_group_geometry i).2.1
  have a:((i:ℝ)+1)^γ≤((i:ℝ)+1)^c:=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α:=ℝ) i]) (Nat.le_ceil _)
  have b:=((div_lt_iff₀ (sq_pos_of_pos hk)).mp hi).le
  simpa only [one_mul] using a.trans b
#print axioms dyadic_sqrt_price
#print axioms eventually_mesh_log
end KiwiLean.R033
