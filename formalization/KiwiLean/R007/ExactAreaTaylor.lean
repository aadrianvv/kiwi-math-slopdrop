import KiwiLean.R007.ExactAreaCumulant
/-! An exact mean-value formula for the real, centered two-wing
geometric-area MGF. It evaluates a genuine variance at an intermediate
inverse temperature, so no uniform exponential-moment envelope or
third derivative bound has to be presumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

def invTilt {x:ℝ}(p:x<0):Tilt:=⟨exp x,exp_pos _,exp_lt_one_iff.mpr p⟩
def typicalArea (d:ℕ)(x:ℝ):ℝ:=(d:ℝ)^2+2*first d x

theorem finite_charge_mean_value {x y:ℝ}(xn:x<0)(yn:y<0)(d:ℕ):
    ∃ z∈uIcc x y,
     (∫v,exp ((y-x)*((sizeOfArrays d v:ℝ)-typicalArea d x)) ∂pairLaw (invTilt xn) d)
       =exp (second d z*(y-x)^2):=by
  by_cases same:x=y
  · subst y;exact ⟨x,left_mem_uIcc,by simp⟩
  have inside (z:ℝ)(h:z∈uIcc x y):z<0:=h.2.trans_lt (max_lt xn yn)
  have smooth {z:ℝ}(zn:z<0):ContDiffAt ℝ 2 (cumulant d) z:=by
    apply ContDiffAt.sum;intro i _
    have P:1-exp (((i:ℝ)+1)*z)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) zn))).ne'
    unfold ell
    fun_prop (disch:=assumption)
  obtain ⟨z,hz,T⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) same
    (show ContDiffOn ℝ 2 (cumulant d) (uIcc x y) from fun w hw=>(smooth (inside w hw)).contDiffWithinAt)
  have Z:=uIoo_subset_uIcc_self hz
  have dx:iteratedDerivWithin 1 (cumulant d) (uIcc x y) x=first d x:=by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc same) ((smooth xn).of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one,(cumulant_deriv d xn).deriv]
  rw [taylorWithinEval_succ (cumulant d) 0,taylor_within_zero_eval,dx,second_near d (inside _ Z)] at T
  norm_num [Nat.factorial,smul_eq_mul] at T
  have hr:(invTilt yn:ℝ)=(invTilt xn:ℝ)*exp (y-x):=by change exp y=exp x * exp (y-x);rw[←exp_add];congr 1;ring
  have eq:=Switch.Thermal.charged_event hr d (typicalArea d x) univ
  simp only [Measure.restrict_univ,probReal_univ,mul_one] at eq
  refine ⟨z,Z,eq.trans ?_⟩
  dsimp only[Switch.Thermal.norm]
  have A : sideFactor (invTilt xn) d = exp (-(cumulant d x)) := (log_partition_factor xn d).symm
  have B : sideFactor (invTilt yn) d = exp (-(cumulant d y)) := (log_partition_factor yn d).symm
  rw [A,B,←exp_sub,←exp_nat_mul,←exp_add]
  norm_num only [Nat.cast_ofNat]
  congr 1
  unfold typicalArea
  nlinarith only[T]
#print axioms finite_charge_mean_value
end KiwiLean.R007.BlockFourier.Temperature
