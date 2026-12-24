import KiwiLean.R007.RoundingMSE
import Mathlib.Probability.Moments.SubGaussian
/-! An actual nonasymptotic, two-sided exponential tail for all
uncentered (paired) rounding errors; it continues to be useful after
conditioning on polynomially small events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter Set

def pairExp : Measure (ℝ×ℝ) := unitExp.prod unitExp
instance : IsProbabilityMeasure pairExp := by unfold pairExp;infer_instance

def pairLoss (h w:ℝ) (z:ℝ×ℝ) : ℝ := w*roundingLoss h z.1 - w*roundingLoss h z.2
@[fun_prop] theorem measurable_pairLoss (h w:ℝ) : Measurable (pairLoss h w) := by
  unfold pairLoss; fun_prop

theorem pairLoss_subGaussian {h w:ℝ} (hh:0<h) (hw:0≤w) :
    HasSubgaussianMGF (pairLoss h w) ((‖w*h-(-(w*h))‖₊/2)^2) pairExp := by
  have B : ∀ᵐx ∂unitExp, w*roundingLoss h x ∈ Icc 0 (w*h) := unitExp_nonnegative.mono
    fun _ hx=>⟨mul_nonneg hw (roundingLoss_bounds hh hx).1,
      mul_le_mul_of_nonneg_left (roundingLoss_bounds hh hx).2 hw⟩
  have W : Integrable (fun x=>w*roundingLoss h x) unitExp := Integrable.of_mem_Icc _ _ (by fun_prop) B
  apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (measurable_pairLoss _ _).aemeasurable
  · have L:= (measurePreserving_fst (μ:=unitExp) (ν:=unitExp)).quasiMeasurePreserving.ae B
    have R:= (measurePreserving_snd (μ:=unitExp) (ν:=unitExp)).quasiMeasurePreserving.ae B
    filter_upwards [L,R] with z h1 h2
    exact ⟨by dsimp [pairLoss];linarith [h1.1,h2.2],
      by dsimp [pairLoss];linarith [h1.2,h2.1]⟩
  · unfold pairExp pairLoss
    rw [integral_sub (W.comp_fst _) (W.comp_snd _)]
    exact sub_eq_zero.mpr ((integral_fun_fst (μ:=unitExp) (ν:=unitExp) (fun x=>w*roundingLoss h x)).trans (integral_fun_snd (μ:=unitExp) (ν:=unitExp) (fun x=>w*roundingLoss h x)).symm)

theorem signed_row_subGaussian {d:ℕ} (h w:Fin d→ℝ) (hh:∀i,0<h i) (hw:∀i,0≤w i) :
    HasSubgaussianMGF
      (fun z:(Fin d→ℝ)×(Fin d→ℝ)=>rowLoss h w z.1-rowLoss h w z.2)
      (∑i,(‖w i*h i-(-(w i*h i))‖₊/2)^2) ((expNoise d).prod (expNoise d)) := by
  let m:Measure (Fin d→ℝ×ℝ):=Measure.pi fun _=>pairExp
  let f(i:Fin d)(z:Fin d→ℝ×ℝ):=pairLoss (h i) (w i) (z i)
  have I : iIndepFun f m := iIndepFun_pi (X:=fun i=>pairLoss (h i) (w i)) (by fun_prop)
  have C (i:Fin d) : HasSubgaussianMGF (f i) ((‖w i*h i-(-(w i*h i))‖₊/2)^2) m := by
    have P : MeasurePreserving (Function.eval i) m pairExp := measurePreserving_eval (fun _:Fin d=>pairExp) i
    have H:=pairLoss_subGaussian (hh i) (hw i)
    rw [←P.map_eq] at H
    exact HasSubgaussianMGF.of_map P.measurable.aemeasurable H
  have S:=HasSubgaussianMGF.sum_of_iIndepFun I (s:=univ) (fun i _=>C i)
  let e:=MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have A:MeasurePreserving e m ((expNoise d).prod (expNoise d)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _=>unitExp) (fun _=>unitExp)
  have A' := A.symm
  have T:=HasSubgaussianMGF.of_map (Y:=e.symm) e.symm.measurable.aemeasurable (by
    rw [A'.map_eq];exact S)
  apply T.congr
  exact ae_of_all _ fun z=>by
    change (∑i,pairLoss (h i) (w i) (z.1 i,z.2 i))=_
    simp only [pairLoss,rowLoss,sum_sub_distrib]

/-- Gives exponential rather than Chebyshev loss at a fixed
persistence cut under the same actual coupling. -/
theorem signed_row_two_sided {d:ℕ} (h w:Fin d→ℝ) (hh:∀i,0<h i) (hw:∀i,0≤w i) (u:ℝ) (hu:0≤u) :
    ((expNoise d).prod (expNoise d)).real
       {z | u ≤ |rowLoss h w z.1-rowLoss h w z.2|} ≤
      2*Real.exp (-(u^2)/(2*∑i,(w i*h i)^2)) := by
  let μ:Measure ((Fin d→ℝ)×(Fin d→ℝ)):=(expNoise d).prod (expNoise d)
  let f(z:(Fin d→ℝ)×(Fin d→ℝ)):=rowLoss h w z.1-rowLoss h w z.2
  have H:=signed_row_subGaussian h w hh hw
  have C : ((∑i,(‖w i*h i-(-(w i*h i))‖₊/2)^2 : NNReal):ℝ)=∑i,(w i*h i)^2 := by
    push_cast
    apply sum_congr rfl;intro i _
    change (‖w i*h i-(-(w i*h i))‖/2)^2=(w i*h i)^2
    rw [Real.norm_eq_abs,sub_neg_eq_add,abs_of_nonneg (by positivity [hw i,hh i])]
    ring
  have A:=H.measure_ge_le hu
  have B:=H.neg.measure_ge_le hu
  rw [C] at A B
  have U : {z | u≤|f z|}= {z | u≤f z}∪{z | u≤-f z} := by
    ext z; change u≤|f z| ↔ u≤f z ∨ u≤-f z; rw [le_abs]
  change μ.real {z | u≤|f z|} ≤ _
  rw [U]
  change μ.real {z | u≤f z}≤_ at A
  change μ.real {z | u≤-f z}≤_ at B
  exact (measureReal_union_le _ _).trans ((add_le_add A B).trans_eq (by ring))

#print axioms signed_row_two_sided
end KiwiLean.R007.BlockFourier
