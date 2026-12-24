import KiwiLean.R007.GeometricArrays
import Mathlib.Probability.Moments.SubGaussian
/-! Concentration of the exact source and receiver occupation counts
used for the size-preserving switch.  The law here is a genuine
geometric wing at specified side; no independence after area or cut
conditioning is asserted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Set

def occupied : ℕ→ℝ := ({0}ᶜ:Set ℕ).indicator (fun _=>1)
theorem occupied_bounds (x:ℕ):occupied x∈Icc (0:ℝ) 1 := by
  by_cases h:x=0 <;> simp [occupied,h,Set.indicator]
theorem occupied_mean (q:Tilt) (i:ℕ):
    ∫x,occupied x ∂geometricMeasure (geomSuccess q i)=(q:ℝ)^(i+1) := by
  rw [occupied,integral_indicator_const (1:ℝ) (measurableSet_singleton (0:ℕ)).compl,smul_eq_mul,mul_one,
    measureReal_compl (measurableSet_singleton 0),scalarAtom]
  simp [measureReal_def]

def count {d:ℕ} (J:Finset (Fin d)) (x:Fin d→ℕ):ℝ:=∑i∈J,occupied (x i)
def center {d:ℕ} (q:Tilt) (J:Finset (Fin d)):ℝ:=∑i∈J,(q:ℝ)^(i.val+1)

theorem wing_count_mgf {d:ℕ} (q:Tilt) (J:Finset (Fin d)):
    HasSubgaussianMGF (fun x=>count J x-center q J)
      (∑_i∈J,(‖(1:ℝ)-(0:ℝ)‖₊/2)^2) (wingLaw q d) := by
  let G (i:Fin d):Measure ℕ:=geometricMeasure (geomSuccess q i.val)
  let f (i:Fin d) (x:ℕ):ℝ:=occupied x-(q:ℝ)^(i.val+1)
  have I : iIndepFun (fun (i:Fin d) (x:Fin d→ℕ)=>f i (x i)) (wingLaw q d) :=
    iIndepFun_pi (X:=f) (fun _=>(measurable_of_countable _).aemeasurable)
  have E (i:Fin d):HasSubgaussianMGF (fun x:Fin d→ℕ=>f i (x i))
      ((‖(1:ℝ)-0‖₊/2)^2) (wingLaw q d) := by
    have H:=hasSubgaussianMGF_of_mem_Icc (μ:=G i) (X:=occupied)
      (measurable_of_countable _).aemeasurable (ae_of_all _ occupied_bounds)
    rw [show ∫x,occupied x ∂G i=(q:ℝ)^(i.val+1) from occupied_mean q _] at H
    have P:MeasurePreserving (Function.eval i) (wingLaw q d) (G i):=measurePreserving_eval G i
    rw [←P.map_eq] at H
    exact HasSubgaussianMGF.of_map P.measurable.aemeasurable H
  have H:=HasSubgaussianMGF.sum_of_iIndepFun I (s:=J) (fun i _=>E i)
  apply H.congr
  exact ae_of_all _ fun _=>by simp [f,count,center,sum_sub_distrib]

/-- Sharp Hoeffding exponent for the actual two-sided occupancy tail.
It may subsequently be bounded before conditioning on an arbitrary
rare event. -/
theorem wing_count_tail {d:ℕ} (q:Tilt) (J:Finset (Fin d)) (u:ℝ) (hu:0≤u):
    (wingLaw q d).real {x|u≤|count J x-center q J|}≤
       2*Real.exp (-(u^2)/(2*(J.card:ℝ)/4)) := by
  let f(x:Fin d→ℕ):ℝ:=count J x-center q J
  have H:=wing_count_mgf q J
  have A:=H.measure_ge_le hu
  have B:=H.neg.measure_ge_le hu
  have C:((∑i∈J,(‖(1:ℝ)-(0:ℝ)‖₊/2)^2 : NNReal):ℝ)=(J.card:ℝ)/4 := by
    push_cast
    simp
    ring
  rw [C] at A B
  have U : {x|u≤|f x|}= {x|u≤f x}∪{x|u≤-f x} := by
    ext x;change u≤|f x|↔u≤f x∨u≤-f x;rw [le_abs]
  change (wingLaw q d).real {x | u≤|f x|} ≤ _
  rw [U]
  change (wingLaw q d).real {x|u≤f x}≤_ at A
  change (wingLaw q d).real {x|u≤-f x}≤_ at B
  refine (measureReal_union_le _ _).trans ((add_le_add A B).trans_eq ?_)
  rw [show (2:ℝ)*(J.card/4)=2*J.card/4 by ring]
  ring

#print axioms occupied_mean
#print axioms wing_count_tail
end KiwiLean.R007.Switch

