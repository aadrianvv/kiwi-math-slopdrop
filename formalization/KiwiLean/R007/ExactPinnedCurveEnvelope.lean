import KiwiLean.R007.GaussianCurveVariation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
/-! BV in expectation over ANY finite sorted cut grid, uniformly in
its cardinality. The Gaussian field need not have independent time
increments. The deterministic min kernel is Lipschitz as a Hilbert
load, and taking out the two area directions only decreases its norm. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
theorem actual_gaussian_abs_increment {E Ω:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    [MeasurableSpace Ω]{μ:Measure Ω}[IsProbabilityMeasure μ](J:E→ₗᵢ[ℝ]Lp ℝ 2 μ)(u v:E):
    (∫w,|J u w-J v w| ∂μ)≤‖u-v‖:=by
  let F:=J (u-v)
  have A:⇑F=ᵐ[μ](fun w=>J u w-J v w):=by dsimp only[F];rw [map_sub];exact Lp.coeFn_sub ..
  calc _ = ∫w,‖F w‖ ∂μ:=by
              apply integral_congr_ae;filter_upwards [A] with w h;rw[h,Real.norm_eq_abs]
       _ = (eLpNorm F 1 μ).toReal :=by rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable F),integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable F)]
       _ ≤ (eLpNorm F 2 μ).toReal :=ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
       _ = ‖u-v‖:=by rw [←Lp.norm_def];exact J.norm_map _

/-- Monotonicity of the mesh, not a bound on the number of grid points,
controls the total expected variation. This applies to any pinned
curves after their common scalar has been removed as well. -/
theorem finite_grid_variation {Ω:Type}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:ℕ→Ω→ℝ)(I:∀i,Integrable (X i) μ)(N:ℕ)(mesh:ℕ→ℝ)(A B:ℝ)
    (start:(∫w,|X 0 w| ∂μ)≤A)
    (inc:∀i<N,(∫w,|X (i+1) w-X i w| ∂μ)≤B*(mesh (i+1)-mesh i)):
    ∃V:Ω→ℝ,Integrable V μ ∧ (∀w i,i≤N→|X i w|≤V w) ∧ (∫w,V w ∂μ)≤A+B*(mesh N-mesh 0):=by
  let V:=fun w=>|X 0 w|+∑i∈range N,|X (i+1) w-X i w|
  have II(i):Integrable (fun w=>|X (i+1) w-X i w|) μ:= ((I _).sub (I _)).abs
  have IS:=integrable_finsetSum (range N) fun i _=>II i
  refine ⟨V,(I 0).abs.add IS,?_,?_⟩
  · intro w i hi;simpa only [V,zero_add] using maximal_finite_increment (fun i=>X i w) 0 i N hi
  · dsimp only[V];rw[integral_add (I 0).abs IS,integral_finsetSum _ (fun i _=>II i)]
    apply add_le_add start
    calc _≤ ∑i∈range N,B*(mesh (i+1)-mesh i):=sum_le_sum (fun i hi=>inc i (mem_range.mp hi))
         _=B*(mesh N-mesh 0):=by rw [←mul_sum,sum_range_sub]

#print axioms actual_gaussian_abs_increment
#print axioms finite_grid_variation
end KiwiLean.R007.BlockFourier.MacroBridge
