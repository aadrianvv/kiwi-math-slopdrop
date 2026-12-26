import KiwiLean.R007.ActualRosenthalRows
import KiwiLean.R007.AllGeometricMoments
import KiwiLean.R007.GeometricReplacement
/-! Genuine high moments of every prefix of a Boltzmann group after
one common normalization by the square root of the group length.
No lower success cutoff, identical-distribution assumption, or
data-dependent auxiliary budget is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments KiwiLean.R033

theorem actual_letter_budget {h s:ℝ}(hp:0<h)(sp:0<s)(k:ℕ):
    let ν:=letterLaw (expSuccess h hp) (h/s)
    Integrable (fun x:ℝ=>|x|^k) ν ∧ moment ν k≤((k.factorial:ℝ)+1)/s^k:=by
  intro ν
  let p:=expSuccess h hp
  let X:=fun z:ℕ=>(h/s)*centeredGeo p z
  let A:=geometricMeasure p
  have K:=true_scaled_moments h hp k
  have F(z:ℕ):|X z|^k=(1/s^k)*|h*centeredGeo p z|^k:=by
    dsimp [X];simp only [abs_mul,abs_div,abs_of_pos hp,abs_of_pos sp,mul_pow,div_pow];ring
  have K1:Integrable (fun z=>|h*centeredGeo p z|^k) A:=K.1
  have X1:Integrable (fun z=>|X z|^k) A:=by simp_rw [F];exact K1.const_mul _
  have mx:Measurable X:=measurable_of_countable _
  constructor
  · exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>|x|^k) ν) mx.aemeasurable).mpr X1
  · change (∫x,|x|^k ∂A.map X)≤_
    rw [integral_map mx.aemeasurable (by fun_prop)]
    simp_rw [F];rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left K.2 (by positivity : 0≤1/s^k)).trans_eq (by ring)

def prefixMomentConstant (k:ℕ):ℝ:=exp (2^k*(3+((k.factorial:ℝ)+1)))

theorem true_geometric_prefix_moment (h:ℕ→ℝ) (hp:∀i,0<h i) {d:ℕ} (dp:0<d)
    (k:ℕ)(kp:2≤k)(ke:Even k) {t:ℕ} (td:t≤d):
    let p:=fun i=>expSuccess (h i) (hp i)
    let s:=sqrt (d:ℝ)
    let ν:=fun i=>letterLaw (p i) (h i/s)
    Integrable (fun x:ℝ=>|x|^k) (arraySumLaw ν t) ∧
       1+moment (arraySumLaw ν t) k≤prefixMomentConstant k:=by
  intro p s ν
  have D:0<(d:ℝ):=by exact_mod_cast dp
  have sp:0<s:=Real.sqrt_pos.mpr D
  have s1:1≤s:=by
    apply (Real.le_sqrt (by norm_num) D.le).mpr
    simpa only [one_pow] using (show (1:ℝ)≤d by exact_mod_cast dp)
  have ss:s^2=d:=Real.sq_sqrt D.le
  have sk:(d:ℝ)≤s^k:=ss.symm.le.trans (pow_le_pow_right₀ s1 kp)
  have B(i r:ℕ):Integrable (fun x:ℝ=>|x|^r) (ν i) ∧ moment (ν i) r≤((r.factorial:ℝ)+1)/s^r:=
    actual_letter_budget (hp i) sp r
  have mean(i:ℕ):(∫x,x ∂ν i)=0:=(letter_moments (p i) (expSuccess_ne _ _) _).2.2.2.1
  refine ⟨row_abs_int ν k (fun i=>(B i k).1) t,(row_moment_bound ν k kp ke (fun i=>(B i k).1) mean t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have II(i:ℕ):moment (ν i) 2+moment (ν i) k≤(3+((k.factorial:ℝ)+1))/(d:ℝ):=by
    have H:=add_le_add (B i 2).2 ((B i k).2.trans (div_le_div_of_nonneg_left (by positivity) D sk))
    rw [ss] at H
    simpa only [Nat.factorial_two,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num,add_div] using H
  have J:=sum_le_sum (s:=range t) (fun i _=>II i)
  simp only [sum_const,card_range,nsmul_eq_mul] at J
  have dt:(t:ℝ)≤(d:ℝ):=by exact_mod_cast td
  exact J.trans ((mul_le_mul_of_nonneg_right dt (show 0≤(3+((k.factorial:ℝ)+1))/(d:ℝ) by positivity)).trans_eq
    (by field_simp [D.ne']))
#print axioms true_geometric_prefix_moment
end KiwiLean.R007.BlockFourier
