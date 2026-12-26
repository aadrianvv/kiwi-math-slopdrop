import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
/-! Genuine L² norm of the physical constant one. -/
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
theorem mass_of_one {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν] :
    ‖Lp.const 2 ν (1:ℝ)‖^2=ν.real univ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ = ∫_:X,(1:ℝ) ∂ν:=integral_congr_ae ((Lp.coeFn_const (μ:=ν) (p:=2) (c:=(1:ℝ))).mono
      (fun x hx=>by simp only [hx,Function.const_apply,Real.inner_apply,mul_one]))
    _ = _:=by simp

#print axioms mass_of_one
end KiwiLean.S0003
