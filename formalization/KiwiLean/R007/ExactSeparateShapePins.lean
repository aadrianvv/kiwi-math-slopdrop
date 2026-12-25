import KiwiLean.R007.ExactFourWingRegression
/-! An actual pair of terminal area observations removes only one
direction in each shape. The two residual families on a single
four-wing isonormal process are still independent; no such assertion
is made for the row and column criteria, which mix both shapes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal RealInnerProductSpace
variable {a b:ℝ}

theorem distinct_shape_perp (f g h j:Wing a b):
    ⟪pairLoad false f g,pairLoad true h j⟫=0:=by
  rw [PiLp.inner_apply];simp [pairLoad,Fin.sum_univ_succ]

theorem single_residue (u f g:Wing a b)(s:Bool):
    removeCharges (wingPin u) (pairLoad s f g)=Macro.residual (pairLoad s f g) (wingPin u s):=by
  have E(s:Bool):wingPin u s=pairLoad s u u:=by cases s <;>rfl
  cases s
  · apply residual_zero_response
    rw [Macro.residual,inner_sub_left,real_inner_smul_left,E false,E true,
      distinct_shape_perp,distinct_shape_perp,mul_zero,sub_zero]
  · have S:⟪pairLoad true f g,wingPin u false⟫=0:=by
      rw [real_inner_comm,E,distinct_shape_perp]
    unfold removeCharges;rw [residual_zero_response S]

theorem distinct_shape_residual_perp (u f g h j:Wing a b):
    ⟪removeCharges (wingPin u) (pairLoad false f g),removeCharges (wingPin u) (pairLoad true h j)⟫=0:=by
  rw [single_residue,single_residue]
  have F:wingPin u false=pairLoad false u u:=rfl
  have T:wingPin u true=pairLoad true u u:=rfl
  simp only [Macro.residual,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    F,T,distinct_shape_perp,mul_zero,sub_zero]

theorem distinct_shape_record_indep {Ω I K:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (u:Wing a b)(f g:I→Wing a b)(h j:K→Wing a b)(d:I→ℝ)(e:K→ℝ):
    IndepFun (fun w i=>J (removeCharges (wingPin u) (pairLoad false (f i) (g i))) w+d i)
      (fun w k=>J (removeCharges (wingPin u) (pairLoad true (h k) (j k))) w+e k) P:=by
  have V:=KiwiLean.P4a.Isonormal.eval_indep law (fun i=>removeCharges (wingPin u) (pairLoad false (f i) (g i)))
    (fun k=>removeCharges (wingPin u) (pairLoad true (h k) (j k))) (fun i k=>distinct_shape_residual_perp u _ _ _ _)
  exact V.comp (Measurable.of_eval (fun i=>(measurable_pi_apply i).add_const (d i)))
    (Measurable.of_eval (fun k=>(measurable_pi_apply k).add_const (e k)))

#print axioms distinct_shape_record_indep
end KiwiLean.R007.BlockFourier.MacroBridge

