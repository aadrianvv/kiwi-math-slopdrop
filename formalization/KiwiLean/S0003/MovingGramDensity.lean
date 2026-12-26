import KiwiLean.S0003.MetricChartJacobian
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! Genuine Gram-distortion and continuity for a family of moving
finite-dimensional Hilbert fibers. Operators never compare vectors in
different fibers without explicit base-change maps. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem real_jacobian_le_opnorm {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T:E≃L[ℝ]V):
    T.toLinearMap.normDet≤‖(T:E→L[ℝ]V)‖^Module.finrank ℝ E:=by
  have B:Function.LeftInverse (T.symm:V→L[ℝ]E) (T:E→L[ℝ]V):=T.left_inv
  have v:ENNReal.ofReal T.toLinearMap.normDet≤(↑‖(T:E→L[ℝ]V)‖₊:ℝ≥0∞)^Module.finrank ℝ E:=
    (differential_jacobian_bounds (T:E→L[ℝ]V) (T.symm:V→L[ℝ]E) B le_rfl le_rfl).1
  have h:=ENNReal.toReal_mono (by finiteness) v
  simpa only [ENNReal.toReal_ofReal T.toLinearMap.normDet_nonneg,ENNReal.toReal_pow,ENNReal.coe_toReal,coe_nnnorm] using h

theorem real_jacobian_comparison {Y Z:Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (A:E≃L[ℝ]Y) (B:E≃L[ℝ]Z) :
    B.toLinearMap.normDet≤‖(B:E→L[ℝ]Z) ∘L (A.symm:Y→L[ℝ]E)‖^Module.finrank ℝ E*A.toLinearMap.normDet:=by
  let :FiniteDimensional ℝ Y:=LinearEquiv.finiteDimensional A.toLinearEquiv
  let T:=A.symm.trans B
  have ds:Module.finrank ℝ E=Module.finrank ℝ Y:=LinearEquiv.finrank_eq A.toLinearEquiv
  have id:T.toLinearMap ∘ₗ A.toLinearMap=B.toLinearMap:=by ext v;simp [T]
  have det:=LinearMap.normDet_comp_of_finrank_eq A.toLinearMap T.toLinearMap ds
  rw [id] at det
  rw [det]
  have high:=real_jacobian_le_opnorm T
  rw [←ds] at high
  exact mul_le_mul_of_nonneg_right high A.toLinearMap.normDet_nonneg

theorem compared_density_continuous {X:Type*} [PseudoMetricSpace X] {U:Set X}
    (J:X→ℝ) (d:ℕ) {C:ℝ} (cn:0≤C)
    (dom:∀x∈U,∀y∈U,J x≤(1+C*dist x y)^d*J y) :
    ContinuousOn J U:=by
  intro a ha
  have l:ContinuousAt (fun x:X=>J a/(1+C*dist x a)^d) a:=by
    fun_prop (disch:=simp)
  have h:ContinuousAt (fun x:X=>(1+C*dist x a)^d*J a) a:=by fun_prop
  have ll:Tendsto (fun x:X=>J a/(1+C*dist x a)^d) (𝓝[U] a) (𝓝 (J a)):=by
    simpa using l.continuousWithinAt.tendsto
  have hh:Tendsto (fun x:X=>(1+C*dist x a)^d*J a) (𝓝[U] a) (𝓝 (J a)):=by
    simpa using h.continuousWithinAt.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ll hh
  · filter_upwards [self_mem_nhdsWithin] with x hx
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [dist_comm a x,mul_comm (J x)] using dom a ha x hx
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact dom x hx a ha

#print axioms real_jacobian_comparison
#print axioms compared_density_continuous
end KiwiLean.S0003
