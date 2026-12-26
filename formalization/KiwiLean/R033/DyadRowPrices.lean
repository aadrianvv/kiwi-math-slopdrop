import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! Prefix and suffix prices for true original-word row maxima, which
require only their conditional means squared. Both estimates hold with
arbitrary dependence between rows, including zero survival probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real Finset

theorem sqrt_two_pow_sq (k:ℕ):(sqrt 2^k)^2=(2:ℝ)^k:=by
  rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

theorem dyad_cond_mean {a C:ℝ}(cp:0≤C)(i:ℕ)(v:a^2≤C*(2*(2:ℝ)^i)):
    a≤(sqrt C*sqrt 2)*sqrt 2^i:=by
  have z:0≤(sqrt C*sqrt 2)*sqrt 2^i:=by positivity
  have sq:((sqrt C*sqrt 2)*sqrt 2^i)^2=C*(2*(2:ℝ)^i):=by
    rw [mul_pow,mul_pow,Real.sq_sqrt cp,Real.sq_sqrt (by norm_num),sqrt_two_pow_sq];ring
  have h:=Real.le_sqrt_of_sq_le v
  rwa [←sq,Real.sqrt_sq z] at h

theorem before_row_price {Y:Type*}[MeasurableSpace Y](W:Measure Y)(A:Set Y)
    (f:ℕ→Y→ℝ){C:ℝ}(cp:0≤C)(k:ℕ)(I:∀i,i<k→Integrable (f i) W)
    (P:∀i,i<k→((∫y in A,f i y ∂W)/W.real A)^2≤C*(2*(2:ℝ)^i)):
    (∫y in A,∑i∈range k,f i y ∂W)/W.real A≤
         (sqrt C*sqrt 2/(sqrt 2-1))*sqrt 2^k:=by
  rw [integral_finsetSum _ (fun i hi=>(I i (mem_range.mp hi)).integrableOn),Finset.sum_div]
  have z:=Real.one_lt_sqrt_two
  calc _ ≤ ∑i∈range k,(sqrt C*sqrt 2)*sqrt 2^i:=
             Finset.sum_le_sum (fun i hi=>dyad_cond_mean cp i (P i (mem_range.mp hi)))
       _ = (sqrt C*sqrt 2)*((sqrt 2^k-1)/(sqrt 2-1)):=by
             rw [←Finset.mul_sum,geom_sum_eq (ne_of_gt z)]
       _ ≤ _ :=by
             have d:=div_nonneg (mul_nonneg (sqrt_nonneg C) (sqrt_nonneg 2)) (sub_nonneg.mpr z.le)
             calc _ = (sqrt C*sqrt 2/(sqrt 2-1))*sqrt 2^k-(sqrt C*sqrt 2/(sqrt 2-1)):=by ring
                  _ ≤ _ :=sub_le_self _ d

theorem after_row_price {Y:Type*}[MeasurableSpace Y](W:Measure Y)(A:Set Y)
    (f:ℕ→Y→ℝ){C:ℝ}(cp:0≤C)(k N:ℕ)(I:∀i∈Finset.Ico k N,Integrable (f i) W)
    (P:∀i∈Finset.Ico k N,((∫y in A,f i y ∂W)/W.real A)^2≤C*(2*(2:ℝ)^i)):
    (∫y in A,∑i∈Finset.Ico k N,f i y/(2:ℝ)^i ∂W)/W.real A≤
        (sqrt C*sqrt 2/(1-(sqrt 2)⁻¹))*((sqrt 2)⁻¹)^k:=by
  rw [integral_finsetSum _ (fun i hi=>(I i hi).integrableOn.div_const _),Finset.sum_div]
  simp_rw [integral_div]
  have c0:=mul_nonneg (sqrt_nonneg C) (sqrt_nonneg 2)
  calc _ ≤ ∑i∈Finset.Ico k N,(sqrt C*sqrt 2)*((sqrt 2)⁻¹)^i:=by
             apply Finset.sum_le_sum
             intro i hi
             have p:=div_le_div_of_nonneg_right (dyad_cond_mean cp i (P i hi)) (by positivity:(0:ℝ)≤2^i)
             have si:((sqrt 2)^i:ℝ)≠0:=by positivity
             calc _ = ((∫y in A,f i y ∂W)/W.real A)/(2:ℝ)^i:=by ring
                  _ ≤ _ :=p
                  _ = _ :=by rw [←sqrt_two_pow_sq i,inv_pow];field_simp
       _ = (sqrt C*sqrt 2)*(∑i∈Finset.Ico k N,((sqrt 2)⁻¹)^i):=(Finset.mul_sum ..).symm
       _ ≤ _ :=(mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one
             (inv_nonneg.mpr (sqrt_nonneg 2)) (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)) c0).trans_eq (by ring)
#print axioms before_row_price
#print axioms after_row_price
end KiwiLean.R033
