import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Complex.Basic

/-! The trace of an actual linear operator on a finite sum of equal spaces is
the sum of the traces of its diagonal blocks. This elementary version avoids
choosing bases in the skew Specht summands. -/
namespace KiwiLean.S0047.CriticalHook
noncomputable section
open scoped Classical
variable {ι W:Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

theorem trace_pi_blocks (F:(ι→W)→ₗ[ℂ](ι→W)) :
    LinearMap.trace ℂ (ι→W) F =
      ∑j:ι,LinearMap.trace ℂ W ((LinearMap.proj j).comp (F.comp (LinearMap.single ℂ (fun _:ι=>W) j))) := by
  let I (j:ι):W→ₗ[ℂ](ι→W):=LinearMap.single ℂ (fun _:ι=>W) j
  let P (j:ι):(ι→W)→ₗ[ℂ]W:=LinearMap.proj j
  have E : F=∑j:ι,(F.comp (I j)).comp (P j) := by
    apply LinearMap.ext;intro v
    change F v=_
    simp only [LinearMap.sum_apply,LinearMap.comp_apply,I,P,LinearMap.proj_apply,LinearMap.single_apply]
    rw [←map_sum]
    exact congrArg F (LinearMap.sum_single_apply (fun _:ι=>W) v).symm
  calc
    _ = _ := congrArg (LinearMap.trace ℂ (ι→W)) E
    _ = _ := by
      rw [map_sum];apply Finset.sum_congr rfl;intro j _
      exact LinearMap.trace_comp_comm' (P j) (F.comp (I j))

#print axioms trace_pi_blocks
end
end KiwiLean.S0047.CriticalHook
