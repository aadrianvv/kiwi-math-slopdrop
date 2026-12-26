import Mathlib.Tactic
noncomputable section
namespace KiwiLean.R033
theorem signed_numeric_rate {x u z s n C A:ℝ}(np:0<n)(U:u≤C*n/s)(Z:z≤A*(n/s))(X:x≤8*u+128*z):
   x/(2*n)≤((8*C+128*A)/2)/s:=by
  apply (div_le_iff₀ (mul_pos (by norm_num) np)).mpr
  exact X.trans ((add_le_add (mul_le_mul_of_nonneg_left U (by norm_num)) (mul_le_mul_of_nonneg_left Z (by norm_num))).trans_eq (by ring))
#print axioms signed_numeric_rate
end KiwiLean.R033
