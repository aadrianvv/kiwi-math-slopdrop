import KiwiLean.R007.ExactTemperatureBernstein
import KiwiLean.R007.RoundingMSE
/-! Genuine finite-array control of all the coupled temperature
discrepancies, on one common product of paired mean-one exponential
seeds. The individual marginal count at each temperature has the exact
geometric law; signed residuals are centered by wing exchange only. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Classical

def rvar (a h b : ℝ) := min 4 ((2*(exp b+1))*|a-1|/h)
theorem rvar_nn {a h b:ℝ} (hh:0<h):0≤rvar a h b := le_min (by norm_num) (by positivity)
def letter (a h w : ℝ) (z : ℝ×ℝ) := w*(res a h z.2-res a h z.1)
@[fun_prop] theorem measurable_letter (a h w:ℝ):Measurable (letter a h w) :=by unfold letter;fun_prop

theorem pair_bounds {a h w b:ℝ} (ph:0<h) (pa:0<a) (a2:a≤2) (hb:h≤b) (hab:h/a≤b) (ww:|w|≤1) :
    let μ:=unitExp.prod unitExp
    (∀ᵐz ∂μ,|letter a h w z|≤4) ∧ (∫z,letter a h w z ∂μ)=0 ∧
    (∫z,(letter a h w z)^2 ∂μ)≤4*rvar a h b :=by
  intro μ
  let f:=res a h
  have B : ∀ᵐz ∂unitExp, |f z|≤2 := unitExp_nonnegative.mono fun _ hx=>res_bound hx ph pa a2
  have P := (measurePreserving_fst (μ:=unitExp) (ν:=unitExp)).quasiMeasurePreserving.ae B
  have Q := (measurePreserving_snd (μ:=unitExp) (ν:=unitExp)).quasiMeasurePreserving.ae B
  have L := memLp_of_bounded (B.mono fun _ hz=>abs_le.mp hz) (measurable_res _ _).aestronglyMeasurable 2
  have I := L.integrable (by norm_num)
  have S := L.integrable_sq
  have W : ∀ᵐz ∂μ,|letter a h w z|≤4 :=by
    filter_upwards [P,Q] with z h1 h2
    rw [letter,abs_mul]
    have d:|f z.2-f z.1|≤4 :=by
      calc _ ≤ |f z.2| + |f z.1| :=by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (f z.2) 0 (f z.1)
           _ ≤ 4 :=by linarith only [h1,h2]
    exact (mul_le_mul ww d (abs_nonneg _) zero_le_one).trans_eq (by ring)
  refine ⟨W,?_,?_⟩
  · change (∫z:ℝ×ℝ,w*(f z.2-f z.1) ∂unitExp.prod unitExp)=0
    rw [integral_const_mul,integral_sub (I.comp_snd _) (I.comp_fst _),
      integral_fun_snd,integral_fun_fst,sub_self,mul_zero]
  · have L' := memLp_of_bounded (W.mono fun _ hz=>abs_le.mp hz) (measurable_letter _ _ _).aestronglyMeasurable 2
    have d (z:ℝ×ℝ) : (letter a h w z)^2 ≤ 2*(f z.2)^2+2*(f z.1)^2 :=by
      have W':w^2≤1:=by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg w) ww 2
      unfold letter
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right W' (sq_nonneg _)).trans (by change 1*(f z.2-f z.1)^2≤_;nlinarith only [sq_nonneg (f z.2+f z.1)])
    have F:Integrable (fun z:ℝ×ℝ=>2*(f z.2)^2) μ := (S.comp_snd _).const_mul _
    have G:Integrable (fun z:ℝ×ℝ=>2*(f z.1)^2) μ := (S.comp_fst _).const_mul _
    have C : (∫z,(letter a h w z)^2 ∂μ)≤ ∫z, (2*(f z.2)^2)+(2*(f z.1)^2) ∂μ :=
      by
      have N : Integrable (fun z:ℝ×ℝ => (2*(f z.2)^2)+(2*(f z.1)^2)) μ := F.add G
      exact integral_mono (f:=(fun z:ℝ×ℝ=>(letter a h w z)^2)) (g:=(fun z:ℝ×ℝ=>(2*(f z.2)^2)+(2*(f z.1)^2))) L'.integrable_sq N d
    rw [integral_add F G,integral_const_mul,integral_const_mul] at C
    dsimp only [μ] at C
    rw [integral_fun_snd (fun x:ℝ=>f x^2),integral_fun_fst (fun x:ℝ=>f x^2)] at C
    simp only [probReal_univ,one_smul] at C
    have V : (∫z,(f z)^2 ∂unitExp)≤rvar a h b :=res_mean_square ph pa a2 hb hab
    linarith only [C,V]

def pairedRow (d:ℕ) : Measure (Fin d→ℝ×ℝ) := Measure.pi fun _=>unitExp.prod unitExp
instance (d:ℕ) : IsProbabilityMeasure (pairedRow d) := by unfold pairedRow;infer_instance

theorem actual_upper {d:ℕ} (a b : ℝ) (h w : Fin d→ℝ) (pa:0<a) (a2:a≤2) (ph:∀i,0<h i)
    (hb:∀i,h i≤b) (hab:∀i,h i/a≤b) (ww:∀i, |w i|≤1) {t:ℝ} (pt:0≤t) (bound:t≤1/4) (u:ℝ) :
    (pairedRow d).real {z|u≤∑i,letter a (h i) (w i) (z i)} ≤
      exp (-t*u+t^2*∑i,4*rvar a (h i) b) :=by
  let X (i:Fin d) (z:Fin d→ℝ×ℝ):=letter a (h i) (w i) (z i)
  have A (i:Fin d) := pair_bounds (ph i) pa a2 (hb i) (hab i) (ww i)
  have P (i:Fin d) : MeasurePreserving (Function.eval i) (pairedRow d) (unitExp.prod unitExp) := measurePreserving_eval _ i
  have ind : iIndepFun X (pairedRow d) := iIndepFun_pi (X:=fun i=>letter a (h i) (w i)) (by fun_prop)
  apply finite_upper_price X (fun i=>4*rvar a (h i) b) (fun i=>(measurable_letter ..).comp (measurable_pi_apply i))
    ind (fun i=>(P i).quasiMeasurePreserving.ae (A i).1) _ _ pt bound u
  · exact fun i=>(P i).hasLaw.integral_comp (measurable_letter ..).aestronglyMeasurable |>.trans (A i).2.1
  · exact fun i=>(P i).hasLaw.integral_comp ((measurable_letter ..).pow_const 2).aestronglyMeasurable |>.trans_le (A i).2.2

#print axioms actual_upper
end KiwiLean.R007.BlockFourier.Temperature
