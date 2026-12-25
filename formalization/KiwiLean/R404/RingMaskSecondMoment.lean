import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
/-! Unordered, dependent site masks: the true count squared integrates to
the sum of ordered joint inclusion probabilities, with diagonals included. -/
noncomputable section
namespace KiwiLean.R404.GPSBump
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
theorem finite_mask_square {I Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (W:Finset I) (A:I→Set Ω) (ma:∀i∈W,MeasurableSet (A i)):
    (∫w, (((W.filter (fun i=>w∈A i)).card:ℝ))^2 ∂μ)=
        ∑i∈W,∑j∈W,μ.real (A i∩A j) := by
   let f (i:I)(w:Ω):ℝ:=(A i).indicator (fun _=>1) w
   let F (i j:I)(w:Ω):ℝ:=(A i∩A j).indicator (fun _=>1) w
   have h (w:Ω):((W.filter (fun i=>w∈A i)).card:ℝ)=∑i∈W,f i w := by
     change _ = ∑i∈W,if w∈A i then (1:ℝ) else 0
     rw [Finset.sum_boole]
   have p (i j:I)(w:Ω): f i w*f j w = F i j w := by
     by_cases hi:w∈A i <;> by_cases hj:w∈A j <;> simp [f,F,hi,hj]
   have e (w:Ω):((W.filter (fun i=>w∈A i)).card:ℝ)^2=∑i∈W,∑j∈W,F i j w:=by
     rw [h,pow_two,Finset.sum_mul]
     simp only [Finset.mul_sum,p]
   have m (i:I)(hi:i∈W)(j:I)(hj:j∈W):Integrable (F i j) μ :=
     (integrable_const 1).indicator ((ma i hi).inter (ma j hj))
   simp_rw [e]
   rw [integral_finsetSum _ (fun i hi=>integrable_finsetSum _ (m i hi))]
   apply Finset.sum_congr rfl
   intro i hi
   rw [integral_finsetSum _ (m i hi)]
   apply Finset.sum_congr rfl
   intro j hj
   change (∫w,(A i∩A j).indicator (fun _ : Ω => (1:ℝ)) w ∂μ)=_
   rw [integral_indicator_const _ ((ma i hi).inter (ma j hj)),smul_eq_mul,mul_one]
#print axioms finite_mask_square
end KiwiLean.R404.GPSBump
