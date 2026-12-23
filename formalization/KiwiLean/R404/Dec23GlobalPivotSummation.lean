import KiwiLean.R404.Dec23AnchoredBulkSummation
import KiwiLean.R404.Dec23TwoWallGeometrySum
/-! Genuine finite homogeneous Russo site sums. The variable-start four-arm
power can be strictly smaller than the fixed one: its apparent factor
(T/d)^g in the middle region disappears after the two-dimensional sum.
This is the reason no exact variable-start quasi-multiplicativity prior
is needed here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Finset Real ArmScaleCost
open scoped BigOperators Classical

theorem rebase_gates {r d T e f:ℝ}(rp:0<r) (dp:0<d) (tp:0<T):
    (r/d)^e*d^(-(5/4:ℝ))*(d/T)^f=(r^e*T^(-f))*d^(-(5/4+e-f)):=by
  rw [Real.div_rpow rp.le dp.le,Real.div_rpow dp.le tp.le,div_eq_mul_inv (r^e) (d^e),div_eq_mul_inv (d^f) (T^f),←Real.rpow_neg dp.le,←Real.rpow_neg tp.le]
  calc _=(r^e*T^(-f))*((d^(-e)*d^(-(5/4:ℝ)))*d^f):=by ring
       _=_:=by rw [←Real.rpow_add dp,←Real.rpow_add dp];congr 2;ring

theorem after_radial_sum {r T e f:ℝ}(rp:0<r) (tp:0<T):
    (r^e*T^(-f))*T^(2-(5/4+e-f))=T^(3/4:ℝ)*(r/T)^e:=by
  rw [Real.div_rpow rp.le tp.le,div_eq_mul_inv (r^e) (T^e),←Real.rpow_neg tp.le]
  calc _=r^e*(T^(-f)*T^(2-(5/4+e-f))):=by ring
       _=r^e*(T^(3/4:ℝ)*T^(-e)):=by rw [←Real.rpow_add tp,←Real.rpow_add tp];congr 2;ring
       _=_:=by ring

theorem middle_gate_sum (A:Finset Site) (c:Site){T r:ℕ}(r0:0<r) (rT:r≤T) (incl:(A:Set Site)⊆boxAround c T)
    {e o C:ℝ}(gap:0≤e-o) (small:e-o<3/4) (C0:0≤C) (f:Site→ℝ)
    (bound:∀x∈A,f x≤C*(((r:ℝ)/shellDistance c x)^e*(shellDistance c x)^(-(5/4:ℝ))*(shellDistance c x/(T:ℝ))^o)):
    (∑x∈A,f x)≤(C*radialBudget (5/4+e-o))*((T:ℝ)^(3/4:ℝ)*((r:ℝ)/T)^e):=by
  have rp:0<(r:ℝ):=by exact_mod_cast r0
  have tp:0<(T:ℝ):=by exact_mod_cast r0.trans_le rT
  let V:ℝ:=(r:ℝ)^e*(T:ℝ)^(-o)
  have V0:0≤V:=mul_nonneg (Real.rpow_nonneg rp.le _) (Real.rpow_nonneg tp.le _)
  have R:=radial_weight_sum A c (r0.trans_le rT) incl (e:=5/4+e-o) (by linarith only [gap]) (by linarith only [small])
  calc _≤∑x∈A,(C*V)*shellDistance c x^(-(5/4+e-o)):=by
         apply sum_le_sum
         intro x hx
         have dp:0<shellDistance c x:=by unfold shellDistance;positivity
         simpa only [rebase_gates rp dp tp,mul_assoc,V] using bound x hx
       _=(C*V)*∑x∈A,shellDistance c x^(-(5/4+e-o)):=(Finset.mul_sum _ _ _).symm
       _≤_:=mul_le_mul_of_nonneg_left R (mul_nonneg C0 V0)
       _=_:=by
         calc _=(C*radialBudget (5/4+e-o))*(V*(T:ℝ)^(2-(5/4+e-o))):=by ring
              _=_:=by rw [show V*(T:ℝ)^(2-(5/4+e-o))=(T:ℝ)^(3/4:ℝ)*((r:ℝ)/T)^e from after_radial_sum rp tp]

theorem inner_gain {r T e o:ℝ}(rp:0<r) (tp:0<T) (order:r≤T) (gap:e-o≤3/4):
    (r/T)^o*r^(3/4:ℝ)≤T^(3/4:ℝ)*(r/T)^e:=by
  have xp:=div_pos rp tp
  have x1:r/T≤1:=(div_le_one tp).mpr order
  have small:(r/T)^(o+3/4)≤(r/T)^e:=Real.rpow_le_rpow_of_exponent_ge xp x1 (by linarith only [gap])
  have eq:r=T*(r/T):=by field_simp
  calc _=T^(3/4:ℝ)*((r/T)^o*(r/T)^(3/4:ℝ)):=by
         conv_lhs=>rhs;rw [eq,Real.mul_rpow tp.le xp.le]
         ring
       _≤_:=mul_le_mul_of_nonneg_left ((Real.rpow_add xp _ _).symm.trans_le small) (Real.rpow_nonneg tp.le _)

/-- Both exponents of the true axial wall price add to 5/4, yet each
is strictly below 1. This includes the actual inner square corners. -/
def wallBudget:ℝ:=cornerBudget (31/32) (9/32)*(2:ℝ)^(3/4:ℝ)

theorem true_local_wall_sum (A:Finset Site) (c:Site){R:ℕ}(R1:0<R)
    (inside:∀x∈A,latticeDist c x≤2*R){C:ℝ}(C0:0≤C) (f:Site→ℝ)
    (point:∀x∈A,f x≤C*(axialWallDepth c x R^(-(31/32:ℝ))*axialCornerDepth c x R^(-(9/32:ℝ)))):
    (∑x∈A,f x)≤C*wallBudget*(R:ℝ)^(3/4:ℝ):=by
  have p:=true_two_wall_sum A c R inside (a:=31/32) (b:=9/32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C0 f point
  have rp:(1:ℝ)≤R:=by exact_mod_cast R1
  have b0:0≤cornerBudget (31/32) (9/32):=by
    unfold cornerBudget;exact mul_nonneg (mul_nonneg (by norm_num) (dyadicCountConstant_pos (by norm_num:(31/32:ℝ)<1)).le) (dyadicCountConstant_pos (by norm_num:(9/32:ℝ)<1)).le
  rw [show (2-31/32-9/32:ℝ)=3/4 by norm_num] at p
  apply p.trans
  calc _≤(C*cornerBudget (31/32) (9/32))*(2*(R:ℝ))^(3/4:ℝ):=by
         exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith only [rp]) (by norm_num)) (mul_nonneg C0 b0)
       _=_:=by rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) (Nat.cast_nonneg R),wallBudget];ring

#print axioms middle_gate_sum
#print axioms inner_gain
#print axioms true_local_wall_sum
end KiwiLean.R404.Triangular.ArmMenger