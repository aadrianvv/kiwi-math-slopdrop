import KiwiLean.R007.WhiteSheetProduct
import KiwiLean.R007.WholeRetainedPacket
import KiwiLean.R007.EndpointReserveStrip
import KiwiLean.R007.LogCell
/-! Genuine one-dimensional reserve, independent of all sampled cells
outside the chosen packet even after the original (different) sheet
has been retained. Replacing the complete packet by its Gaussian area
creates just one scalar shift for all macroscopic acceptance cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem exported_reserve_standard {Ω I:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (u:I→Driving)(v:Driving)(vp:0<‖v‖)(orth:∀i,⟪u i,v⟫=(0:ℝ)):
    let w:Driving:=(‖v‖⁻¹:ℝ) • v
    MeasurePreserving (fun z=>(sheetRead J u z,J w z)) P
      ((P.map (sheetRead J u)).prod (gaussianReal 0 1)) ∧
    ∀ᵐz ∂P,J v z=‖v‖*J w z:=by
  intro w
  have sm:Measurable (sheetRead J u):=Measurable.of_eval (fun i=>eval_meas J _)
  have ws:(fun i:I=>⟪u i,w⟫)=fun _:I=>(0:ℝ):=by
    funext i;change ⟪u i,‖v‖⁻¹ • v⟫=0
    rw [real_inner_smul_right,orth,mul_zero]
  have ind:IndepFun (sheetRead J u) (fun z=>J w z) P:=
    (eval_indep law u (fun _:Unit=>w) (fun i _=>congrFun ws i)).comp
      measurable_id (measurable_pi_apply (X:=fun _:Unit=>ℝ) ())
  have wn:‖w‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  have wn':‖w‖₊=(1:NNReal):=NNReal.coe_injective wn
  have mp:P.map ⇑(J w)=gaussianReal 0 1:=by simpa only [wn',one_pow] using (law w).map_eq
  refine ⟨⟨sm.prodMk (eval_meas J w),?_⟩,?_⟩
  · rw [ind.map_prod_eq_prod_map_map sm.aemeasurable (eval_meas J w).aemeasurable,mp]
  · have E:‖v‖ • w=v:=by change ‖v‖ • (‖v‖⁻¹ • v)=v;rw [smul_smul,mul_inv_cancel₀ vp.ne',one_smul]
    have X:=Lp.coeFn_smul ‖v‖ (J w)
    rw [←J.map_smul,E] at X
    exact X

theorem reserve_packet_export_orthogonal {L n:ℕ}(a:Fin n→ℝ) {j:ℕ}(out:∀i:Fin n,j≠L+i.val):
    ⟪logCell j,∑i,a i • logCell (L+i.val)⟫=(0:ℝ):=by
  rw [inner_sum];apply sum_eq_zero
  intro i _;rw [real_inner_smul_right,logCell_inner,ite_eq_right (out i),mul_zero]

theorem genuine_independent_macro_strip {Ω I E:Type}[MeasurableSpace Ω][MeasurableSpace E]
    {P:Measure Ω}[IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ:Measure E)[IsFiniteMeasure μ](u:I→Driving)(v:Driving)(vp:0<‖v‖)
    (orth:∀i,⟪u i,v⟫=(0:ℝ))(f:E×(I→ℝ)→ℝ)(fm:Measurable f){δ:ℝ}(dp:0≤δ):
    (μ.prod P).real {z:E×Ω|abs (f (z.1,sheetRead J u z.2)+J v z.2)≤δ}≤
       (2*δ/‖v‖)*μ.real univ:=by
  let w:Driving:=(‖v‖⁻¹:ℝ) • v
  obtain ⟨B,aeV⟩:=exported_reserve_standard J law u v vp orth
  let M:=P.map (sheetRead J u)
  have um:Measurable (sheetRead J u):=Measurable.of_eval (fun _=>eval_meas J _)
  let _ :IsProbabilityMeasure M:=(Measure.isProbabilityMeasure_map_iff um.aemeasurable).2 inferInstance
  let Φ:=fun z:E×Ω=>((z.1,sheetRead J u z.2),J w z.2)
  have C:MeasurePreserving Φ (μ.prod P) ((μ.prod M).prod (gaussianReal 0 1)):=
    (measurePreserving_prodAssoc μ M (gaussianReal 0 1)).symm.comp
      ((MeasurePreserving.id μ).prod B)
  let S: Set ((E×(I→ℝ))×ℝ) := {y|abs (f y.1+‖v‖*y.2)≤δ}
  have sm:MeasurableSet S:=measurableSet_le (continuous_abs.measurable.comp
    ((fm.comp measurable_fst).add (measurable_const.mul measurable_snd))) measurable_const
  have eq:{z:E×Ω|abs (f (z.1,sheetRead J u z.2)+J v z.2)≤δ}=ᵐ[μ.prod P] Φ ⁻¹' S:=by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=P)).ae aeV] with z h
    apply propext;change abs (_+J v z.2)≤δ ↔ abs (_+‖v‖*J w z.2)≤δ
    rw [h]
  rw [measureReal_congr eq,KiwiLean.R007.BlockApprox.global_packet_event C S sm]
  have mass:(μ.prod M).real univ=μ.real univ:=by
    rw [←Set.univ_prod_univ,measureReal_prod_prod,show M.real univ=1 from probReal_univ,mul_one]
  exact (fresh_reserve_strip (μ.prod M) fm vp dp).trans_eq (by rw [mass])

#print axioms genuine_independent_macro_strip
end KiwiLean.R007.Gaussian
