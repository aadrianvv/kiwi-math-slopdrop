import KiwiLean.P4a.BarrierShift
import KiwiLean.R007.OrdinaryTerminalTiltGeometry
/-! A rank-one backwards Cameron--Martin tilt bounds a negative true
terminal Gaussian fluctuation on an arbitrary countable retained
barrier. The probability is NOT divided by a presumed ordinary cap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal RealInnerProductSpace

theorem terminal_tilt_price {Ω E ι:Type}[MeasurableSpace Ω]{P:Measure Ω}[Countable ι]
    [NormedAddCommGroup E][InnerProductSpace ℝ E][IsProbabilityMeasure P]
    {J:E→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (v:E)(vp:0<‖v‖)(u:ι→E)(h:ι→ℝ)(x:ℝ):
    exp (x-‖v‖^2/2)*P.real ({ω|∀i,J (u i) ω≤h i}∩{ω|J v ω≤-x})≤
        P.real {ω|∀i,J (u i) ω≤h i+⟪u i,v⟫}:=by
  let b:=‖v‖⁻¹ • v
  have bn:‖b‖=1:=by dsimp only [b];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  let c:=-‖v‖
  let A:={ω|∀i,J (u i) ω≤h i}
  let B:=A∩{ω|J v ω≤-x}
  let S:Set (ι→ℝ):={t|∀i,t i≤h i}
  let W:=fun ω i=>J (u i) ω
  let H:=fun ω i=>W ω i+c*⟪u i,b⟫
  let d:=fun ω=>ENNReal.ofReal (tilt c (J b ω))
  have mW:Measurable W:=Measurable.of_eval (fun _=>eval_meas J _)
  have mH:Measurable H:=Measurable.of_eval (fun i=>(eval_meas J (u i)).add_const _)
  have mS:MeasurableSet S:=by
    simp only [S,ofPred_forall];exact MeasurableSet.iInter (fun i=>measurableSet_le (measurable_pi_apply i) measurable_const)
  have mA:MeasurableSet A:=barrier_meas J u h
  have mB:MeasurableSet B:=mA.inter (measurableSet_le (eval_meas J v) measurable_const)
  have eq:=congrArg (fun μ:Measure (ι→ℝ)=>μ S) (tilt_field law bn u c)
  change P.map H S=(P.withDensity d).map W S at eq
  rw [Measure.map_apply mH mS,Measure.map_apply mW mS,withDensity_apply _ (mW mS)] at eq
  have eqH:H ⁻¹' S={ω|∀i,J (u i) ω≤h i+⟪u i,v⟫}:=by
    ext z;apply forall_congr';intro i
    have c0:c*⟪u i,b⟫= -⟪u i,v⟫:=by
      dsimp only [c,b];rw [real_inner_smul_right];field_simp [vp.ne']
    change J (u i) z+c*⟪u i,b⟫≤h i ↔ _
    rw [c0];constructor <;> intro H' <;> linarith only [H']
  rw [eqH] at eq
  have val:∀ᵐω ∂P.restrict B, c*J b ω= -J v ω:=by
    have e:⇑(J b)=ᵐ[P] fun ω=>‖v‖⁻¹*J v ω:=by
      dsimp only [b];rw [map_smul];exact Lp.coeFn_smul _ _
    filter_upwards [ae_restrict_of_ae e] with ω eq'
    rw [eq'];dsimp only [c];field_simp [vp.ne']
  let a:=exp (x-‖v‖^2/2)
  have low:∀ᵐω ∂P.restrict B,ENNReal.ofReal a≤d ω:=by
    filter_upwards [ae_restrict_mem mB,val] with ω hb hq
    have q:J v ω≤-x:=hb.2
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    change x-‖v‖^2/2≤c*J b ω-c^2/2
    rw [hq];dsimp only [c];linarith only [q,neg_sq ‖v‖]
  have en:ENNReal.ofReal a*P B≤P {ω|∀i,J (u i) ω≤h i+⟪u i,v⟫}:=by
    rw [eq]
    calc _=(∫⁻_:Ω in B,ENNReal.ofReal a ∂P):=by simp
         _≤∫⁻ω in B,d ω ∂P:=lintegral_mono_ae low
         _≤_:=lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl 
  have fin:ENNReal.ofReal a*P B≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have re:= (ENNReal.toReal_le_toReal fin (measure_ne_top _ _)).mpr en
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,measureReal_def,a,B,A] using re
#print axioms terminal_tilt_price
end KiwiLean.R007.Gaussian
