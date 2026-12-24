import KiwiLean.R007.LocalPacketCut
import KiwiLean.R007.WhiteSheetProduct
/-! Product law of ALL arbitrary local sheet marks, every local position
integral, and the exterior contribution to every observation. Raw marks
may have any index type; only the barrier test index used downstream is
countable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
def packetArgs {ι κ:Type} (t:ι→ℝ) (u:κ→Driving) (a b:ℝ) : κ⊕(ι⊕Bool)→Driving :=
  Sum.elim u (Sum.elim (fun i=>packetLoad a b (t i)) (fun e=>if e then packetLoad a b b else packetLoad a b a))

theorem packet_joint_law {Ω ι κ:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T a b:ℝ) (t:ι→ℝ) (u:κ→Driving) (hu:∀i,sheetSupported (Ioc a b) (u i)):
    let L:=sheetRead J (packetArgs t u a b)
    let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
    P.map (fun w=>(L w,R w))=(P.map L).prod (P.map R) := by
  intro L R
  have sup (i:κ⊕(ι⊕Bool)) : sheetSupported (Ioc a b) (packetArgs t u a b i) := by
    rcases i with i|i
    · exact hu i
    · rcases i with i|i
      · exact restricted_support _ measurableSet_Ioc _
      · cases i <;> exact restricted_support _ measurableSet_Ioc _
  have K : IndepFun L R P := eval_indep law (packetArgs t u a b) (fun i=>outsidePacket T a b (t i))
    (fun i j=>packet_outside_orthogonal sup T i (t j))
  exact K.map_prod_eq_prod_map_map (Measurable.of_eval (fun _=>eval_meas J _)).aemeasurable
    (Measurable.of_eval (fun _=>eval_meas J _)).aemeasurable

def packetPredict {ι κ:Type} (t:ι→ℝ) (a b:ℝ) (i:ι) (x:(κ⊕(ι⊕Bool))→ℝ):ℝ :=
  if t i≤a then exp (-(a-t i)/2)*x (.inr (.inr false)) else
  if b≤t i then exp (-(t i-b)/2)*x (.inr (.inr true)) else x (.inr (.inl i))
theorem packetPredict_meas {ι κ:Type} (t:ι→ℝ) (a b:ℝ) (i:ι) : Measurable (@packetPredict ι κ t a b i) := by
  unfold packetPredict;split_ifs <;> fun_prop

theorem packet_predict_ae {Ω ι κ:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t:ι→ℝ) (u:κ→Driving) (a b:ℝ) (i:ι):
    (fun w=>packetPredict t a b i (sheetRead J (packetArgs t u a b) w))=ᵐ[P] ⇑(J (packetLoad a b (t i))) := by
  by_cases h:t i≤a
  · rw [packet_to_left h,map_smul]
    filter_upwards [Lp.coeFn_smul (exp (-(a-t i)/2)) (J (packetLoad a b a))] with w eq
    simpa only [packetPredict,ite_eq_left h,sheetRead,packetArgs,Sum.elim_inr,ite_eq_right (by decide : ¬ false=true),Pi.smul_apply,smul_eq_mul] using eq.symm
  · by_cases k:b≤t i
    · rw [packet_to_right k,map_smul]
      filter_upwards [Lp.coeFn_smul (exp (-(t i-b)/2)) (J (packetLoad a b b))] with w eq
      simpa only [packetPredict,ite_eq_right h,ite_eq_left k,sheetRead,packetArgs,Sum.elim_inr,ite_true,Pi.smul_apply,smul_eq_mul] using eq.symm
    · exact Eventually.of_forall fun _=>by simp [packetPredict,h,k,sheetRead,packetArgs]
#print axioms packet_joint_law
#print axioms packet_predict_ae
end KiwiLean.R007.Gaussian
