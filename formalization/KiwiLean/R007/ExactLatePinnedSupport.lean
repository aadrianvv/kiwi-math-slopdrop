import KiwiLean.R007.ExactLateWingHilbert
/-! Genuine two-charge Gaussian regression on the four independent
physical wings.  Projecting onto the complement of both area loads
does not change the direction improving every row and column cut.
Thus even on a prescribed pair of charge hyperplanes, any finite
minimum of the original shifted inequalities has no atoms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal RealInnerProductSpace
def removeCharges {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (g:Bool→E)(x:E):E:=Macro.residual (Macro.residual x (g false)) (g true)
def pinShift {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (g:Bool→E)(t:Bool→ℝ)(x:E):ℝ:=
  Macro.coefficient x (g false)*t false+Macro.coefficient x (g true)*t true

theorem residual_perp {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E](u v:E):
    ⟪Macro.residual v u,u⟫=0:=by
  by_cases h:u=0
  · rw[h];exact inner_zero_right _
  · exact Macro.residual_orthogonal h v

theorem removed_perp {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (g:Bool→E)(hg:⟪g false,g true⟫=0)(v:E)(b:Bool):⟪removeCharges g v,g b⟫=0:=by
  have hs:⟪g true,g false⟫=0:=calc
    _=⟪g false,g true⟫:=real_inner_comm _ _
    _=0:=hg
  cases b
  · unfold removeCharges;rw [Macro.residual,inner_sub_left,real_inner_smul_left,
      hs,mul_zero,sub_zero,residual_perp]
  · exact residual_perp ..

theorem intact_coefficient {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (g:Bool→E)(x u:E)(perp:∀b,⟪g b,u⟫=0):
    Macro.coefficient (removeCharges g x) u=Macro.coefficient x u:=by
  unfold removeCharges Macro.residual Macro.coefficient
  simp only [inner_sub_left,real_inner_smul_left,perp,mul_zero,sub_zero]

def truePin {a b:ℝ}(p:0<a)(h:a≤b):Bool→FourWing a b:=wingPin (wing p h id continuous_id)
theorem truePins_orthogonal {a b:ℝ}(p:0<a)(h:a≤b):
    ⟪truePin p h false,truePin p h true⟫=0:=by
  rw [PiLp.inner_apply];simp [truePin,wingPin,Fin.sum_univ_succ]

def criterion {a b:ℝ}(p:0<a)(h:a≤b)(side:Bool)(f:ℝ→ℝ)(fc:Continuous f):FourWing a b:=
  if side then wingCol (wing p h f fc) else wingRow (wing p h f fc)

def pinnedTest {Ω I:Type} [MeasurableSpace Ω]{P:Measure Ω}{a b:ℝ}
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(g:Bool→FourWing a b)(f:I→FourWing a b)
    (t:Bool→ℝ)(offset:I→ℝ)(w:Ω)(i:I):ℝ:=
  J (removeCharges g (f i)) w+(offset i+pinShift g t (f i))

theorem genuine_bridge_indep {Ω I:Type}[MeasurableSpace Ω]{P:Measure Ω}{a b:ℝ}
    (ap:0<a)(ab:a≤b) (J:FourWing a b→ₗᵢ[ℝ] Lp ℝ 2 P)
    (law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (f:I→FourWing a b)(t:Bool→ℝ)(offset:I→ℝ):
    IndepFun (pinnedTest J (truePin ap ab) f t offset)
       (fun w i=>(J (truePin ap ab i)) w) P:=by
  let g:=truePin ap ab
  have K:=KiwiLean.P4a.Isonormal.eval_indep law (fun i=>removeCharges g (f i)) g
    (fun i p=>removed_perp g (truePins_orthogonal ap ab) (f i) p)
  apply K.comp (show Measurable (fun z:I→ℝ=>fun i=>z i+(offset i+pinShift g t (f i))) from
     Measurable.of_eval (fun i=>(measurable_pi_apply i).add_const _)) measurable_id

theorem actual_pinned_finite_minimum {Ω I:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [Fintype I][Nonempty I]{a b:ℝ}(ap:0<a)(ab:a<b)
    (J:FourWing a b→ₗᵢ[ℝ] Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (side:I→Bool)(F:I→ℝ→ℝ)(fc:∀i,Continuous (F i)){α:ℝ}(pos:0<α)
    (low:∀i y,y∈Icc a b→α≤F i y)(t:Bool→ℝ)(offset:I→ℝ)(level:ℝ):
    let f:=fun i=>criterion ap ab.le (side i) (F i) (fc i)
    P {w|(⨅i,pinnedTest J (truePin ap ab.le) f t offset w i)=level}=0:=by
  intro f;let g:=truePin ap ab.le
  let u:=freeWing (wing ap ab.le (fun _=>1) continuous_const)
  obtain ⟨un,perp,lower⟩:=late_uniform_direction ap ab
  let p:=fun i=>removeCharges g (f i)
  let d:=fun i=>offset i+pinShift g t (f i)
  have k(i):α/2≤Macro.coefficient (p i) u:=by
    rw [show Macro.coefficient (p i) u=Macro.coefficient (f i) u from intact_coefficient g (f i) u perp]
    have h:=lower (F i) (fc i) α (low i)
    cases v:side i;simpa [f,criterion,v] using h.1;simpa [f,criterion,v] using h.2
  apply Macro.actual_minimum_no_atom (J:=J) law p g u un perp (fun _ i=>d i) (α/2) (half_pos pos) k
  · exact ae_of_all _ fun z s=>Set.Finite.bddBelow (Set.finite_range _)
  · apply Measurable.iInf;intro i
    change Measurable (fun z:((I⊕Bool)→ℝ)×ℝ=>z.1 (Sum.inl i)+d i+z.2*Macro.coefficient (p i) u)
    fun_prop

#print axioms genuine_bridge_indep
#print axioms actual_pinned_finite_minimum
end KiwiLean.R007.BlockFourier.MacroBridge
