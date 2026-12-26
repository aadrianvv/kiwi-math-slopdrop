import KiwiLean.R007.ExponentialRounding
import Mathlib.Probability.HasLaw

/-! A common-temperature perturbation of a genuine geometric wing is
much smaller than a new, independent rounding error. The bounded
rounding residual has a second moment of order min(1, |a-1|/h).
The same exponential seed gives the two correct marginal laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real

def mean (h : ℝ) : ℝ := 1/(exp h-1)
def res (a h x : ℝ) : ℝ := (rounded (h/a) x:ℝ)-a*(rounded h x:ℝ)
@[fun_prop] theorem measurable_res (a h : ℝ) : Measurable (res a h) := by
  unfold res;fun_prop

theorem exp_diff {x y b : ℝ} (xb : x ≤ b) (yb : y ≤ b) :
    |exp x-exp y| ≤ exp b * |x-y| := by
  have H (s t : ℝ) (hst : s ≤ t) (ht : t ≤ b) :
      exp t-exp s ≤ exp b*(t-s) := by
    have e := Real.add_one_le_exp (s-t)
    have E := mul_le_mul_of_nonneg_left e (exp_pos t).le
    rw [←exp_add,show t+(s-t)=s by ring] at E
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (sub_nonneg.mpr hst))
    linarith only [E]
  rcases le_total x y with q|q
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr q)),abs_of_nonpos (sub_nonpos.mpr q),neg_sub,neg_sub]
    exact H x y q yb
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr q)),abs_of_nonneg (sub_nonneg.mpr q)]
    exact H y x q xb

theorem mean_le {h : ℝ} (hh : 0 < h) : mean h ≤ 1/h :=
  one_div_le_one_div_of_le hh (by linarith only [Real.add_one_le_exp h])

theorem mean_diff {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hb : h ≤ b) (hab : h/a ≤ b) :
    |mean (h/a)-mean h| ≤ exp b*|a-1|/h := by
  let x := h/a
  have hx : 0 < x := div_pos hh ha
  have ax : x ≤ exp x-1 := by linarith only [Real.add_one_le_exp x]
  have ah : h ≤ exp h-1 := by linarith only [Real.add_one_le_exp h]
  have d : 0 < (exp x-1)*(exp h-1) := mul_pos (hx.trans_le ax) (hh.trans_le ah)
  have e : mean (h/a)-mean h = (exp h-exp x)/((exp x-1)*(exp h-1)) := by
    change 1/(exp x-1)-1/(exp h-1)=_;field_simp [(hx.trans_le ax).ne',(hh.trans_le ah).ne'];ring
  rw [e,abs_div,abs_of_pos d]
  apply le_trans (div_le_div_of_nonneg_right (exp_diff hb hab) d.le)
  apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (exp_pos b).le (abs_nonneg _))
    (mul_pos hx hh) (mul_le_mul ax ah hh.le (hx.trans_le ax).le))
  have D : h-x = x*(a-1) := by unfold x;field_simp
  rw [D,abs_mul,abs_of_pos hx];field_simp;exact le_rfl

theorem rounded_mean {h : ℝ} (hh : 0 < h) :
    Integrable (fun x=>(rounded h x:ℝ)) unitExp ∧
    (∫x,(rounded h x:ℝ) ∂unitExp)=mean h := by
  let p:=expSuccess h hh
  have H : HasLaw (rounded h) (geometricMeasure p) unitExp :=
    ⟨(measurable_rounded h).aemeasurable,rounded_unitExp_law h hh⟩
  have I : Integrable (fun n:ℕ=>(n:ℝ)) (geometricMeasure p) := by simpa using geom_integrable_pow p (expSuccess_ne _ _) 1
  refine ⟨H.integrable_comp I,(H.integral_comp (f:=fun n:ℕ=>(n:ℝ)) (measurable_of_countable _).aestronglyMeasurable).trans ?_⟩
  rw [geom_mean p (expSuccess_ne _ _)]
  change (1-(1-exp (-h)))/(1-exp (-h))=1/(exp h-1)
  have E : 1 < exp h := Real.one_lt_exp_iff.mpr hh
  rw [sub_sub_cancel,exp_neg]
  field_simp

theorem monotone_cost {x y : ℝ} (px : 0 < x) (py : 0 < y) :
    (∫z,|(rounded x z:ℝ)-rounded y z| ∂unitExp)=|mean x-mean y| := by
  have H (a b : ℝ) (pa : 0 < a) (pb : 0 < b) (ab : a ≤ b) :
      (∫z,|(rounded a z:ℝ)-rounded b z| ∂unitExp)=mean a-mean b ∧ mean b≤mean a := by
    have hap := rounded_mean pa
    have hbp := rounded_mean pb
    have mono : ∀ᵐz ∂unitExp,(rounded b z:ℝ)≤rounded a z := by
      filter_upwards [unitExp_nonnegative] with z pz
      exact_mod_cast Nat.floor_le_floor (div_le_div_of_nonneg_left pz pa ab)
    have W := integral_congr_ae (mono.mono fun z ez=>abs_of_nonneg (sub_nonneg.mpr ez))
    rw [integral_sub hap.1 hbp.1,hap.2,hbp.2] at W
    exact ⟨W,by simpa only [hap.2,hbp.2] using integral_mono_ae hbp.1 hap.1 mono⟩
  rcases le_total x y with h|h
  · obtain ⟨A,B⟩ := H x y px py h
    simpa only [abs_of_nonneg (sub_nonneg.mpr B)] using A
  · obtain ⟨A,B⟩ := H y x py px h
    simpa only [abs_sub_comm (mean x) (mean y),abs_of_nonneg (sub_nonneg.mpr B),
      abs_sub_comm (↑(rounded x _):ℝ) (↑(rounded y _):ℝ)] using A

theorem res_bound {x h a : ℝ} (px : 0 ≤ x) (ph : 0 < h) (pa : 0 < a) (a2 : a ≤ 2) :
    |res a h x| ≤ 2 := by
  have pos := div_pos ph pa
  have A := Nat.floor_le (div_nonneg px ph.le)
  have B := (Nat.lt_floor_add_one (x/h)).le
  have C := Nat.floor_le (div_nonneg px pos.le)
  have D := (Nat.lt_floor_add_one (x/(h/a))).le
  rw [show x/(h/a)=a*(x/h) by field_simp] at C D
  unfold res rounded
  rw [show x/(h/a)=a*(x/h) by field_simp]
  apply abs_le.mpr
  constructor <;> linarith only [C,D,mul_le_mul_of_nonneg_left A pa.le,mul_le_mul_of_nonneg_left B pa.le,a2]

theorem res_mean_square {h a b : ℝ} (ph : 0 < h) (pa : 0 < a) (a2 : a ≤ 2)
    (hb : h ≤ b) (hab : h/a ≤ b) :
    (∫z,(res a h z)^2 ∂unitExp) ≤ min 4 ((2*(exp b+1))*|a-1|/h) := by
  have A := rounded_mean (div_pos ph pa)
  have B := rounded_mean ph
  have I : Integrable (res a h) unitExp := A.1.sub (B.1.const_mul _)
  have Ie : Integrable (fun z=>|(rounded (h/a) z:ℝ)-rounded h z|+ (abs (a-1)) *(rounded h z:ℝ)) unitExp :=
    (A.1.sub B.1).abs.add (B.1.const_mul _)
  have L : (∫z,|res a h z| ∂unitExp) ≤ (exp b+1)*|a-1|/h := by
    have hs (z:ℝ) : |res a h z|≤|(rounded (h/a) z:ℝ)-rounded h z|+ (abs (a-1)) *(rounded h z:ℝ) := by
      unfold res
      rw [show (rounded (h/a) z:ℝ)-a*rounded h z=((rounded (h/a) z:ℝ)-rounded h z) -(a-1)*(rounded h z:ℝ) by ring]
      simpa only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (rounded h z))] using
        abs_sub_le ((rounded (h/a) z:ℝ)-rounded h z) 0 ((a-1)*(rounded h z:ℝ))
    have Iu : Integrable (fun z=>|(rounded (h/a) z:ℝ)-rounded h z|) unitExp := (A.1.sub B.1).abs
    have Iv : Integrable (fun z=>abs (a-1)*(rounded h z:ℝ)) unitExp := B.1.const_mul _
    have H := integral_mono I.abs Ie hs
    rw [integral_add Iu Iv,integral_const_mul,monotone_cost (div_pos ph pa) ph,B.2] at H
    apply H.trans
    have u:=mean_diff ph pa hb hab
    have v:=mul_le_mul_of_nonneg_left (mean_le ph) (abs_nonneg (a-1))
    exact (add_le_add u v).trans_eq (by ring)
  have bounds : ∀ᵐz ∂unitExp, |res a h z|≤2 := unitExp_nonnegative.mono (fun _ hz=>res_bound hz ph pa a2)
  have M := memLp_of_bounded (bounds.mono (fun z hz=>abs_le.mp hz)) (measurable_res _ _).aestronglyMeasurable 2
  have Is : Integrable (fun z=>(res a h z)^2) unitExp := M.integrable_sq
  apply le_min
  · have H := integral_mono_ae Is (integrable_const 4) (bounds.mono fun z hz=>by nlinarith only [sq_abs (res a h z),sq_nonneg (2-|res a h z|),mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2+|res a h z| by positivity)])
    simpa using H
  · have H := integral_mono_ae Is (I.abs.const_mul 2) (bounds.mono (fun z hz=>by
        nlinarith only [mul_le_mul_of_nonneg_right hz (abs_nonneg (res a h z)),sq_abs (res a h z)]))
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

#print axioms monotone_cost
#print axioms res_mean_square
end KiwiLean.R007.BlockFourier.Temperature
