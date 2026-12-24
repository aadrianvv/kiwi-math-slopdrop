import KiwiLean.R033.WindowManyPrices
import KiwiLean.R033.DistanceShells
/-! Uniform true negative-unit mass on the two halves of one shell,
without any assertion that the left and right halves are independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
theorem window_shell_floor : ∃p:ℝ,0<p ∧ p≤1 ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    {ι:Type} [Countable ι] (t:ι→ℝ) (s:ℝ) (j:ℕ), (∀i,a≤exp (t i) ∧ exp (t i)≤b)→
    p≤Q.μ.real {w|∀i:{i // distanceZone (t i) s=j},Q.X (t i) w≤ -1}:=by
  obtain ⟨L⟩:=path_exists continuous_stationary_reference
  obtain ⟨p,hp,p1,W⟩:=bounded_negative_countable L
  have pm:p*p≤1:=by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr p1),p1]
  refine ⟨p*p,mul_pos hp hp,pm,?_⟩
  intro a b ha hab Q ι _ t s j band
  let J:={i // distanceZone (t i) s=j}
  let l:=fun (i:{z:J // t z.val≤s})=>t i.val.val
  let r:=fun (i:{z:J // ¬ t z.val≤s})=>t i.val.val
  have left:=W ha hab Q (s-j-1) l (fun i=>(zone_interval i.val.property).1 i.property) (fun i=>band i.val.val)
  have right:=W ha hab Q (s+j) r (fun i=>(zone_interval i.val.property).2 (le_of_not_ge i.property)) (fun i=>band i.val.val)
  have hpos:=window_cov_nonneg (show a<b by linarith only [ha,hab]) Q
  apply (mul_le_mul left right hp.le measureReal_nonneg).trans
  apply (KiwiLean.R007.Gaussian.countable_association Q.gaussian Q.meas Q.mean hpos l r (fun _=>-1) (fun _=>-1)).trans
  apply measureReal_mono ?_ (measure_ne_top _ _);intro w h i
  by_cases test:t i.val≤s
  · exact h.1 ⟨i,test⟩
  · exact h.2 ⟨i,test⟩
#print axioms window_shell_floor
end KiwiLean.R033
