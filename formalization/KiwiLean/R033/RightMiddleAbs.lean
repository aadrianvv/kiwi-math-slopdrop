import KiwiLean.R033.RightExactPolynomial
import KiwiLean.R033.MiddleBlock
/-! The one or three unpaired middle sites have their physical moment charged
only once to each true right-end read, uniformly including zero frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem right_middle_abs (n:ℕ)(v:ℕ→ℝ)(sg rev:Bool){w R:ℝ}(w0:0≤w)(r0:0<R):
    let s:ℝ:=if sg then -1 else 1
    |∑j∈middleSlots n,rightWeight rev w R ((n:ℝ)+4) ((j:ℝ)+2)*(s^j*v j)|≤
      ∑j∈middleSlots n,|v j|:=by
  let s:ℝ:=if sg then -1 else 1
  have as':|s|=1:=by cases sg <;>norm_num [s]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have jn:j≤n:= (mem_Icc.mp hj).2.trans (Nat.sub_le ..)
  have yJ:(j:ℝ)+2≤(n:ℝ)+4:=by
    have J:(j:ℝ)≤n:=by exact_mod_cast jn
    linarith only [J]
  have V:=rightWeight_le_one (a:=0) (b:=(n:ℝ)+4) le_rfl le_rfl w0 r0 rev
    (hy:=show (j:ℝ)+2∈Set.Icc 0 ((n:ℝ)+4) from ⟨by positivity,yJ⟩)
  change |rightWeight rev w R ((n:ℝ)+4) ((j:ℝ)+2)*(s^j*v j)|≤_
  simp only [abs_mul,abs_pow,as',one_pow,one_mul,abs_of_pos (show 0<rightWeight rev w R ((n:ℝ)+4) ((j:ℝ)+2) from exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) V
#print axioms right_middle_abs
end KiwiLean.R033
