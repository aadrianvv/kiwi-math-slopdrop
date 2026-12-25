import KiwiLean.R007.ExactUniformShiftPrice
import KiwiLean.R007.ExactLatePinnedSupport
/-! Compute the scalar used for every observed cut from the same
four-wing isonormal family. The strip estimate and favorable-tail
price hold at every finite mesh, with the same constants. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω E I:Type} [MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    [NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I][Nonempty I]
def unitFree (u:E):E:=‖u‖⁻¹ • u
theorem norm_unitFree {u:E}(hu:u≠0):‖unitFree u‖=1:=by
  simp only [unitFree,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
theorem unitFree_response (f u:E)(hu:u≠0):
    Macro.coefficient f (unitFree u)=‖u‖*Macro.coefficient f u:=by
  unfold Macro.coefficient
  rw [norm_unitFree hu,one_pow,div_one,unitFree,real_inner_smul_right]
  field_simp[norm_ne_zero_iff.mpr hu]

def projectedBase (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(f:I→E)(b:I→ℝ)(e:E)(w:Ω)(i:I):ℝ:=
  J (Macro.residual (f i) e) w+b i

theorem actual_scalar_wall (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (f:I→E)(b:I→ℝ)(e:E)(en:‖e‖=1){κ:ℝ}(kp:0<κ)(ak:∀i,κ≤Macro.coefficient (f i) e)
    (c:ℝ){ε:ℝ}(ep:0≤ε)(R:ℝ):
    let minval:=fun w=>⨅i,J (f i) w+b i
    P.real {w|abs (minval w-c)≤ε}≤2*ε/κ ∧
    P {w|∀i,-R≤projectedBase J f b e w i}*(gaussianReal 0 1) (Ici (max 0 ((c+R)/κ))) ≤
       P {w|c≤minval w}:=by
  intro minval
  let G:=fun _:Unit=>(0:E)
  let Z:=Macro.observed J f G e
  have em:Measurable ⇑(J e):=(Lp.stronglyMeasurable (J e)).measurable
  have hn:e≠0:=fun z=>by rw[z,norm_zero] at en;exact zero_ne_one en
  have eh:‖e‖₊=1:=by apply NNReal.eq;exact en
  have law':HasLaw ⇑(J e) (gaussianReal 0 1) P:=by simpa only[eh,one_pow] using law e
  let get:((I⊕Unit)→ℝ)→(I→ℝ):=fun z i=>z (Sum.inl i)+b i
  have gm:Measurable get:=Measurable.of_eval (fun i=>(measurable_pi_apply (Sum.inl i)).add_const _)
  have ind:IndepFun (projectedBase J f b e) ⇑(J e) P:=
    (Macro.free_coordinate law f G e hn (fun i=>by simp [G])).comp gm measurable_id
  have bm:Measurable (projectedBase J f b e):=gm.comp (Macro.observed_measurable J f G e)
  let a:=fun i=>Macro.coefficient (f i) e
  have S:=finite_shift_price (projectedBase J f b e) bm _ em ind law' a kp ak c ep R
  let out:=fun w=>shiftedMin a (projectedBase J f b e w,J e w)
  have E:∀ᵐ w ∂P,minval w=out w:=by
    filter_upwards [Macro.shared_coordinate (J:=J) f G e] with w H
    apply iInf_congr;intro i
    change J (f i) w+b i=(Z w (Sum.inl i)+b i)+J e w*a i
    rw [H i];change (Z w (Sum.inl i)+J e w*a i)+b i=(Z w (Sum.inl i)+b i)+J e w*a i
    ring
  have p : {w | abs (minval w-c)≤ε}=ᵐ[P]{w | abs (out w-c)≤ε}:=by
    filter_upwards [E] with w hw;rw[hw]
  have q : {w | c≤minval w}=ᵐ[P]{w | c≤out w}:=by
    filter_upwards [E] with w hw;rw[hw]
  change P.real _≤_ ∧ _≤P _
  rw [Measure.real,measure_congr p,measure_congr q]
  exact S
#print axioms actual_scalar_wall
end KiwiLean.R007.BlockFourier.MacroBridge
