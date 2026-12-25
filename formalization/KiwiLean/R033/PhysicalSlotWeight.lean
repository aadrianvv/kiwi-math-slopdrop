import KiwiLean.R033.MarkedLevels
/-! Collapsing the real coefficients' dyadic configuration estimate into
one summable weight per exceptional slot, without losing the subquadratic
13/8 endpoint price to the factor three in the raw coupling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def physicalSlotWeight (K C a r v L:ℝ):Option ℕ→ℝ
  | none=>1
  | some k=>K*(1+3*(2:ℝ)^(k+1)*v)^a*(C*(L/((2:ℝ)^k*v)^2)^r)
def transferSlotBudget (K C a r v L:ℝ):ℝ:=
  K*C*(3:ℝ)^a*(1+2*v)^a*(L/v^2)^r

theorem physical_slot_weight_le {K C a r v L:ℝ}(kp:0≤K)(cp:0≤C)(ap:0≤a)(vp:0<v)(lp:0≤L)
    {s:ℝ}(powid:∀k:ℕ,((2:ℝ)^k)^(a-2*r)=(s^2)^k){M:ℕ}(c:Option (Fin M)):
    physicalSlotWeight K C a r v L (c.map Fin.val)≤
      levelWeight (transferSlotBudget K C a r v L) (s^2) c:=by
  cases c with
  | none=>exact le_rfl
  | some k=>
    let y:ℝ:=(2:ℝ)^k.val
    have yf:1≤y:=one_le_pow₀ (by norm_num)
    have yp:0<y:=zero_lt_one.trans_le yf
    have eq:1+3*(2:ℝ)^(k.val+1)*v=1+6*y*v:=by rw [pow_succ];dsimp only [y];ring
    have A:0≤1+6*y*v:=by positivity
    have V:0≤1+2*y*v:=by positivity
    have H:=Real.rpow_le_rpow A (show 1+6*y*v≤3*(1+2*y*v) by linarith) ap
    rw [Real.mul_rpow (by norm_num:0≤(3:ℝ)) V] at H
    have no:0≤(L/(y*v)^2)^r:=Real.rpow_nonneg (div_nonneg lp (sq_nonneg _)) _
    have P:=marked_level_factor (v:=v) (y:=y) (L:=L) (a:=a) (r:=r) vp yf lp ap
    change K*(1+3*(2:ℝ)^(k.val+1)*v)^a*(C*(L/(y*v)^2)^r)≤_
    rw [eq]
    calc
      _ ≤ K*(3^a*(1+2*y*v)^a)*(C*(L/(y*v)^2)^r):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H kp) (mul_nonneg cp no)
      _ = (K*C*3^a)*((1+2*y*v)^a*(L/(y*v)^2)^r):=by ring
      _ ≤ (K*C*3^a)*((1+2*v)^a*(L/v^2)^r*y^(a-2*r)):=
        mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg kp cp) (Real.rpow_nonneg (by norm_num) _))
      _ = _:=by dsimp only [y,levelWeight,transferSlotBudget];rw [powid];ring

theorem probability_moment_price {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (S:Set Ω){L t r:ℝ}(r0:0≤r)(r1:r≤1)(M:P.real S≤L/t^2):
    P.real S≤(L/t^2)^r:=
  (Real.self_le_rpow_of_le_one measureReal_nonneg (measureReal_le_one (μ:=P)) r1).trans
    (Real.rpow_le_rpow measureReal_nonneg M r0)

theorem product_erased_none {ι:Type*}[Fintype ι](v:ι→Option ℕ)(f:ι→ℝ):
    (∏j:{i//¬v i=none},f j.val)=∏i,if v i=none then 1 else f i:=by
  classical
  rw [←Finset.prod_subtype (univ.filter fun i=>¬v i=none) (fun _=>by simp) f,Finset.prod_filter]
  simp only [ite_not]
#print axioms physical_slot_weight_le
#print axioms probability_moment_price
#print axioms product_erased_none
end KiwiLean.R033
