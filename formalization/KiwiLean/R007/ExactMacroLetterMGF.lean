import KiwiLean.R007.ExactAreaCumulant
/-! An actual centered geometric letter has a uniform quadratic
log-MGF throughout a fixed strip of temperatures away from zero.
This small-tilt bound applies to positive and negative charges alike. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

theorem single_centered_geom_mgf {x t:ℝ}(xn:x<0)(yn:x+t<0)(p:unitInterval)
    (spec:(p:ℝ)=1-exp x):
    (∫n:ℕ,exp (t*((n:ℝ)-ell₁ 1 x)) ∂geometricMeasure p)=
        exp (ell 1 (x+t)-ell 1 x-t*ell₁ 1 x):=by
  have hp:(0:ℝ)<p:=by rw [spec];exact sub_pos.mpr (exp_lt_one_iff.mpr xn)
  have pn:p≠0:=by intro he;rw[he] at hp;exact (lt_irrefl (0:ℝ)) hp
  have P:1-(p:ℝ)=exp x:=by rw[spec];ring
  let m:=ell₁ 1 x
  have E(n:ℕ):((1-(p:ℝ))^n*(p:ℝ)) • exp (t*((n:ℝ)-m))=
      ((p:ℝ)*exp (-(t*m)))*(exp (x+t))^n:=by
    simp only [smul_eq_mul,P,exp_add,mul_pow]
    rw [mul_sub,exp_sub,exp_neg]
    rw [show t*(n:ℝ)=(n:ℝ)*t by ring,exp_nat_mul]
    ring
  change (∫n:ℕ,exp (t*((n:ℝ)-m)) ∂geometricMeasure p)=_
  rw [integral_geometricMeasure pn]
  simp_rw [E]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr yn)]
  have F {u:ℝ}(h:u<0):exp (ell 1 u)=(1-exp u)⁻¹:=by
    simp only [ell,one_mul,exp_neg,exp_log (sub_pos.mpr (exp_lt_one_iff.mpr h))]
  rw [exp_sub,exp_sub,F yn,F xn,exp_neg,spec]
  simp only [div_eq_mul_inv,inv_inv,m]
  ring

theorem single_cumulant_remainder {x y:ℝ}(xn:x<0)(yn:y<0):
    ∃z∈uIcc x y,ell 1 y-ell 1 x-(y-x)*ell₁ 1 x=ell₂ 1 z*(y-x)^2/2:=by
  by_cases same:x=y
  · subst y;exact ⟨x,left_mem_uIcc,by ring⟩
  have inside (z:ℝ)(h:z∈uIcc x y):z<0:=h.2.trans_lt (max_lt xn yn)
  have smooth {z:ℝ}(zn:z<0):ContDiffAt ℝ 2 (cumulant 1) z:=by
    apply ContDiffAt.sum;intro i _
    have P:1-exp (((i:ℝ)+1)*z)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by positivity) zn))).ne'
    unfold ell
    fun_prop (disch:=assumption)
  obtain ⟨z,hz,T⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) same
    (show ContDiffOn ℝ 2 (cumulant 1) (uIcc x y) from fun w hw=>(smooth (inside w hw)).contDiffWithinAt)
  have Z:=uIoo_subset_uIcc_self hz
  have dx:iteratedDerivWithin 1 (cumulant 1) (uIcc x y) x=first 1 x:=by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc same) ((smooth xn).of_le (by norm_num)) left_mem_uIcc,
      iteratedDeriv_one,(cumulant_deriv 1 xn).deriv]
  rw [taylorWithinEval_succ (cumulant 1) 0,taylor_within_zero_eval,dx,second_near 1 (inside _ Z)] at T
  norm_num [cumulant,first,second,Nat.factorial,smul_eq_mul] at T
  exact ⟨z,Z,by linarith only[T]⟩

def macroVarianceCap(a:ℝ):ℝ:=1/(1-exp (-a/2))^2

theorem macro_letter_mgf {a x t:ℝ}(ap:0<a)(X:x≤ -a)(T:|t|≤a/2)
    (p:unitInterval)(spec:(p:ℝ)=1-exp x):
    (∫n:ℕ,exp (t*((n:ℝ)-ell₁ 1 x)) ∂geometricMeasure p) ≤
        exp (macroVarianceCap a*t^2/2):=by
  have A: -a/2<0:=by linarith
  have B:x+t≤ -a/2:=by linarith [(abs_le.mp T).2]
  have C:x<0:=by linarith
  rw [single_centered_geom_mgf C (B.trans_lt A) p spec]
  apply exp_le_exp.mpr
  obtain ⟨z,hz,G⟩:=single_cumulant_remainder C (B.trans_lt A)
  rw [show x+t-x=t by ring] at G
  rw [G]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have Z:z≤ -a/2:=hz.2.trans (max_le (by linarith) B)
  have U:0<1-exp (-a/2):=sub_pos.mpr (exp_lt_one_iff.mpr A)
  have V:1-exp (-a/2)≤1-exp z:=sub_le_sub_left (exp_le_exp.mpr Z) 1
  unfold ell₂ macroVarianceCap
  simp only [one_pow,one_mul]
  exact div_le_div₀ (by norm_num) ((exp_lt_one_iff.mpr (Z.trans_lt A)).le)
    (sq_pos_of_pos U) (pow_le_pow_left₀ U.le V 2)

#print axioms single_centered_geom_mgf
#print axioms macro_letter_mgf
end KiwiLean.R007.BlockFourier.Temperature
