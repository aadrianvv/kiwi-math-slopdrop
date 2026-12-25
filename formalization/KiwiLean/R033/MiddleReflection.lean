import KiwiLean.R033.MiddleBlock
/-! The 1-or-3 middle-coefficient error is the same random variable
in both reciprocal polynomial readings, not an independent extra mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem middleMark_reflection (n:ℕ)(R:ℝ)(M:ℕ→ℝ):
    middleMark n R (fun j=>M (n-j))=middleMark n R M:=by
  unfold middleMark
  congr 1
  apply Finset.sum_bij (fun j _=>n-j)
  · intro j hj
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hj
    apply Finset.mem_Icc.mpr
    omega
  · intro i hi j hj eq
    obtain ⟨_,i2⟩:=Finset.mem_Icc.mp hi
    obtain ⟨_,j2⟩:=Finset.mem_Icc.mp hj
    omega
  · intro j hj
    obtain ⟨jl,ju⟩:=Finset.mem_Icc.mp hj
    refine ⟨n-j,Finset.mem_Icc.mpr ?_,?_⟩ <;>omega
  · intro j hj;rfl
#print axioms middleMark_reflection
end KiwiLean.R033
