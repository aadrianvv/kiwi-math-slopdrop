import KiwiLean.R033.PositiveDrift
import KiwiLean.R033.PositiveWord
/-! The fixed prefix cylinder dominates every bounded partial-sum block
away from the large-scale end. The true finite length enters as its
starting distance j, not through an absolute sum of coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem finite_abel_cap (v:ℕ→ℝ)(k:ℕ){B x:ℝ}(bp:0≤B)(x0:0≤x)(x1:x≤1)
    (bounds:∀m,m≤k→|pref v m|≤B):|(kac k v).eval x|≤B:=by
  cases k with
  | zero=>simpa only [kac,range_zero,sum_empty,Polynomial.eval_zero,abs_zero] using bp
  | succ k=>
    rw [positive_abel]
    have abs:(∑i∈range k,|x^i*pref v (i+1)|)≤∑i∈range k,x^i*B:=by
      apply sum_le_sum;intro i hi
      rw [abs_mul,abs_of_nonneg (pow_nonneg x0 _)]
      exact mul_le_mul_of_nonneg_left (bounds _ (by have a:=mem_range.mp hi;omega)) (pow_nonneg x0 _)
    have S:= (Finset.abs_sum_le_sum_abs ..).trans abs
    have H:=add_le_add (mul_le_mul_of_nonneg_left (bounds _ le_rfl) (pow_nonneg x0 k))
       (mul_le_mul_of_nonneg_left S (sub_nonneg.mpr x1))
    have Z:=geom_sum_mul_neg x k
    rw [←Finset.sum_mul] at H
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg x0 _),abs_mul,abs_of_nonneg (sub_nonneg.mpr x1)]
    calc _ ≤ x^k*B+(1-x)*((∑i∈range k,x^i)*B):=H
         _ = (x^k+(∑i∈range k,x^i)*(1-x))*B:=by ring
         _ = B:=by rw [Z];ring

theorem geometric_location_price {x:ℝ}(x0:0≤x)(x1:x≤1)(j:ℕ):
    (1-x)*x^j≤1/((j:ℝ)+1):=by
  have H:(∑_i∈range (j+1),x^j)≤∑i∈range (j+1),x^i:=
    sum_le_sum (fun i hi=>pow_le_pow_of_le_one x0 x1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
  have M:=mul_le_mul_of_nonneg_right H (sub_nonneg.mpr x1)
  rw [geom_sum_mul_neg] at M
  apply (le_div_iff₀ (by positivity)).2
  linarith only [show ((j:ℝ)+1)*x^j*(1-x)≤1 from M.trans (by linarith only [pow_nonneg x0 (j+1)]),
                 show (1-x)*x^j*((j:ℝ)+1)=((j:ℝ)+1)*x^j*(1-x) by ring]

theorem even_mass_cutoff {x:ℝ}{L:ℕ}(_x0:0≤x)(x1:x≤1)(cut:x^(2*L)≤1/2):
    (1/4:ℝ)≤(1-x)*evenMass L x:=by
  have e0:0≤evenMass L x:=sum_nonneg fun _ _=>pow_nonneg (sq_nonneg _) _
  have ge:evenMass L x*(1-x^2)=1-x^(2*L):=by
    rw [pow_mul];exact geom_sum_mul_neg _ _
  have le:=mul_le_mul_of_nonneg_right (show 1+x≤2 by linarith only [x1]) (mul_nonneg (sub_nonneg.mpr x1) e0)
  nlinarith only [ge,le,cut]

theorem exp_implies_half_cut {x:ℝ}{N:ℕ}(n0:0<N)(x0:0≤x)(hr:x≤exp (-1/(N:ℝ))):
    x^N≤1/2:=by
  have n':0<(N:ℝ):=by exact_mod_cast n0
  have p:=pow_le_pow_left₀ x0 hr N
  rw [←Real.exp_nat_mul,show (N:ℝ)*(-1/(N:ℝ))= -1 by field_simp] at p
  apply p.trans
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])

theorem shifted_block_word_price (v:ℕ→ℝ)(j k L:ℕ){x B:ℝ}(bp:0≤B)(x0:0≤x)(x1:x≤1)
    (cut:x^(2*L)≤1/2)(bounds:∀m,m≤k→|pref v m|≤B):
    |x^j*(kac k v).eval x|≤4*B*evenMass L x/((j:ℝ)+1):=by
  rw [abs_mul,abs_of_nonneg (pow_nonneg x0 _)]
  apply (mul_le_mul_of_nonneg_left (finite_abel_cap v k bp x0 x1 bounds) (pow_nonneg x0 _)).trans
  have c:=even_mass_cutoff x0 x1 cut
  have p:=geometric_location_price x0 x1 j
  have c':=mul_le_mul_of_nonneg_right (show 1≤4*((1-x)*evenMass L x) by linarith only [c]) (pow_nonneg x0 j)
  have e0:0≤evenMass L x:=sum_nonneg fun _ _=>pow_nonneg (sq_nonneg _) _
  have pp:=mul_le_mul_of_nonneg_right p (mul_nonneg (by norm_num:0≤(4:ℝ)) e0)
  calc x^j*B ≤ (4*evenMass L x*(1/((j:ℝ)+1)))*B:=
         mul_le_mul_of_nonneg_right (by nlinarith only [c',pp]) bp
       _ = _ :=by ring
#print axioms finite_abel_cap
#print axioms shifted_block_word_price
end KiwiLean.R033
