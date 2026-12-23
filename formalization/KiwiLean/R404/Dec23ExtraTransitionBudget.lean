import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic
/-! At most d additional bad dyadic annuli after the first do not
cost a logarithm when the six-arm exponent strictly beats the
four-arm exponent. The bound is uniform in the number of scales. -/
noncomputable section
namespace KiwiLean.R404.ArmScaleCost
open Finset
open scoped BigOperators

theorem ways_of_at_most (n d:ℕ):(∑i∈range (d+1),n.choose i)≤(n+d).choose d:=by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_le_sum (fun i _hi=>?_ )
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega:d-i≤d))

theorem finitely_many_transitions {r b:ℝ}(b0:0≤b)(gap:b<r)(J d:ℕ):
    (∑j∈range (J+1),((j+d).choose d:ℝ)*r^(J-j)*b^j)≤r^J/(1-b/r)^(d+1):=by
  have rp:=b0.trans_lt gap
  let z:=b/r
  have z0:0≤z:=div_nonneg b0 rp.le
  have z1:z<1:=(div_lt_one rp).mpr gap
  have geom:=hasSum_choose_mul_geometric_of_norm_lt_one d (show ‖z‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg z0])
  have trunc:(∑j∈range (J+1),((j+d).choose d:ℝ)*z^j)≤1/(1-z)^(d+1):=
    geom.sum_le (range (J+1)) (fun j _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg z0 _))
  have split(j:ℕ)(hj:j≤J):r^J*z^j=r^(J-j)*b^j:=by
    calc _=(r^(J-j)*r^j)*(b^j/r^j):=by rw [←pow_add,Nat.sub_add_cancel hj,div_pow];rfl
         _=_:=by field_simp
  calc _=r^J*(∑j∈range (J+1),((j+d).choose d:ℝ)*z^j):=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hi
          rw [show r^J*(((j+d).choose d:ℝ)*z^j)=((j+d).choose d:ℝ)*(r^J*z^j) by ring,split j (by have h:=Finset.mem_range.mp hi;omega)]
          ring
       _≤r^J*(1/(1-z)^(d+1)):=mul_le_mul_of_nonneg_left trunc (pow_nonneg rp.le _)
       _=_:=by dsimp only [z];ring

#print axioms ways_of_at_most
#print axioms finitely_many_transitions
end KiwiLean.R404.ArmScaleCost