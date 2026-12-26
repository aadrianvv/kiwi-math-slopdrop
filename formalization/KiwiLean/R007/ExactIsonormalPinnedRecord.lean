import KiwiLean.R007.ExactPinnedRecordSignature
/-! Full finite-dimensional probability bridge from the actual
lattice area to a prescribed-charge four-wing isonormal profile.
This uses arbitrary simultaneous continuous wing probes, including
count, area and every finite mesh of row or column cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}
theorem concrete_isonormal_law (x:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ]
    (J:FourWing x.a x.b→ₗᵢ[ℝ]Lp ℝ 2 μ)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) μ)
    {j:ℕ}(s:Bool)(z:Bool→ℝ)(xz:z s= -x.ξ)(F:Fin j→WingProfile):
    TendstoInDistribution (x.physicalRecord (cmVec fun i=>(F i).1) (cmVec fun i=>(F i).2)) atTop
      (affineRecord J (fun i=>physicalResidual x.ap x.ab.le s (F i)) (fun i=>physicalShift x.ap x.ab.le s z (F i)))
      x.originalConditional μ:=by
  let V:=physicalResidual x.ap x.ab.le s;let D:=physicalShift x.ap x.ab.le s z
  let Y:=affineRecord J (fun i=>V (F i)) (fun i=>D (F i))
  have ym:Measurable Y:=affineRecord_measurable .. 
  apply TendstoInDistribution.of_tendsto_charFun (fun k=>(measurable_of_countable _).aemeasurable) ym.aemeasurable
  intro t
  let K:=weightedProfile F t
  have q:=x.exact_conditional_characteristic large K.1 K.2 K.1.continuous K.2.continuous
  rw [charFun_apply,integral_map ym.aemeasurable (by fun_prop)]
  have eta:=affine_record_signature x.ap x.ab J law s z F t
  rw [xz,neg_neg] at eta
  change Tendsto _ _ (𝓝 (∫w,phase ⟪Y w,t⟫ ∂μ))
  rw [show (∫w,phase ⟪Y w,t⟫ ∂μ)=_ from eta]
  apply q.congr'
  filter_upwards [x.eventually_feasible large] with k hk
  rw [charFun_apply,integral_map (measurable_of_countable _).aemeasurable (by fun_prop),originalConditional,ite_eq_right hk]
  apply integral_congr_ae;apply ae_of_all;intro v
  have E:=x.physicalRecord_char (cmVec fun i=>(F i).1) (cmVec fun i=>(F i).2) k v t
  have E1:(fun y=>⟪cmVec (fun i=>(F i).1) y,t⟫)=K.1:=funext fun y=>(weightedProfile_eval F t y).1.symm
  have E2:(fun y=>⟪cmVec (fun i=>(F i).2) y,t⟫)=K.2:=funext fun y=>(weightedProfile_eval F t y).2.symm
  rw [E1,E2] at E
  exact E.symm

#print axioms concrete_isonormal_law
end AreaMarkSequence
end KiwiLean.R007.BlockFourier.MacroBridge
