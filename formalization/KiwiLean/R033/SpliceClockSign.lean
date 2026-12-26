import KiwiLean.R033.PrefixClockCylinders
import KiwiLean.R033.SpliceNegativeCharts
/-! Reduction from every nonzero point of the real annulus, including both
bounded and reciprocal arguments, to one of the two literal sign reads. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem real_signed_radius (x:ℝ):∃s:ℝ,s^2=1 ∧ s*|x|=x:=by
  by_cases xp:0≤x
  · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg xp]⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_neg (not_le.mp xp)];ring⟩

theorem large_clock_radius {R b r:ℝ}(r₀:0<R)(_bp:0<b)(lb:exp (-1/b)≤r)(ub:r≤1):
    ∃w∈Icc 0 (R/b),exp (-(w/R))=r:=by
  have rp:0<r:=(exp_pos _).trans_le lb
  have lu:log r≤0:=log_nonpos rp.le ub
  have ll: -1/b≤log r:=(le_log_iff_exp_le rp).mpr lb
  refine ⟨-(R*log r),⟨neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos r₀.le lu),?_⟩,?_⟩
  · calc -(R*log r)=R*(-log r):=by ring
         _ ≤ R*(1/b):=mul_le_mul_of_nonneg_left (by rw [show (-1:ℝ)/b=-(1/b) by ring] at ll; linarith only [ll]) r₀.le
         _ = _:=by ring
  · rw [show -(-(R*log r)/R)=log r by field_simp,exp_log rp]

theorem reciprocal_clock_bounds {H:ℕ}(H0:0<H){x:ℝ}(lo:exp (-1/(H:ℝ))≤|x|)(hi:|x|≤1):
    exp (-1/(H:ℝ))≤|x⁻¹| ∧ |x⁻¹|≤exp (1/(H:ℝ)) ∧ |x|≤exp (1/(H:ℝ)):=by
  have hp:0<(H:ℝ):=by exact_mod_cast H0
  have rp:0 < |x| :=(exp_pos _).trans_le lo
  have gap:0≤1/(H:ℝ):=div_nonneg zero_le_one hp.le
  have E:exp (-1/(H:ℝ))≤1:=exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)
  have Q:1≤exp (1/(H:ℝ)):=one_le_exp_iff.mpr gap
  rw [abs_inv]
  refine ⟨E.trans ((one_le_inv₀ rp).mpr hi),?_,hi.trans Q⟩
  have b:=inv_anti₀ (exp_pos _) lo
  rwa [show (-1:ℝ)/(H:ℝ)= -(1/(H:ℝ)) by ring,Real.exp_neg,inv_inv] at b

theorem chart_word_reversed {n H:ℕ}(hn:H≤n)(v:ℕ→ℝ)(r:Bool)(x:ℝ):
    (kac H (fun j=>oldChart n v r (n-j))).eval x=(kac H (oldChart n v (!r))).eval x:=by
  cases r
  · rfl
  · simp only [kac_eval]
    apply sum_congr rfl
    intro j hj
    have jn:j≤n:=(mem_range.mp hj).le.trans hn
    simp only [oldChart,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,Nat.sub_sub_self jn]

theorem fresh_clock_advance {L:ℕ}(lp:0<L)(old fresh:ℕ→ℝ){κ δ x:ℝ}(kp:0≤κ)
    (lo:exp (-1/((2*L:ℕ):ℝ))≤|x|)(hi:|x|≤exp (1/((2*L:ℕ):ℝ)))(far:exp (1/((2*L:ℕ):ℝ))≤1+δ)
    (word:∀u:ℝ,|u|≤1+δ→(kac (2*L) fresh).eval u≤ -(κ*evenMass L u))
    (oldCap:∀s:ℝ,s^2=1→2*exp 1*runAbs (fun j=>s^j*old j) (2*L)≤κ*((L:ℝ)*exp (-1))):
    (kac (2*L) fresh).eval x≤(kac (2*L) old).eval x:=by
  obtain ⟨s,sg,se⟩:=real_signed_radius x
  have b:=small_prefix_clock_advance lp old fresh sg lo hi kp
      (by rw [se];exact word _ (hi.trans far)) (oldCap s sg)
  rwa [se] at b

#print axioms large_clock_radius
#print axioms fresh_clock_advance
end KiwiLean.R033
