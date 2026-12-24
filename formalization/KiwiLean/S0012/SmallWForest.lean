import KiwiLean.S0012.GaltonWatson
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Small total offspring weight entails small weights in two independent
child subtrees whenever at least two children are present. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]

def childSumEvent (W : X→ℝ) (k : ℕ) (x : ℝ) : Set (ℕ→X) :=
  {F | ∑ i∈Finset.range k,W (F i)≤x}

theorem measurable_childSumEvent (W : X→ℝ) (hW : Measurable W) (k : ℕ) (x : ℝ) :
    MeasurableSet (childSumEvent W k x) := by
  unfold childSumEvent
  exact measurableSet_le (Finset.measurable_sum _ fun i _=>hW.comp (measurable_pi_apply i)) measurable_const

theorem childSumEvent_one (W : X→ℝ) (hW : Measurable W) (x : ℝ) :
    Measure.infinitePi (fun _ : ℕ=>P) (childSumEvent W 1 x)=P {w|W w≤x} := by
  have he : childSumEvent W 1 x = (fun F : ℕ→X=>F 0) ⁻¹' {w|W w≤x} := by ext F; simp [childSumEvent]
  rw [he]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ=>P) 0).measure_preimage (measurableSet_le hW measurable_const).nullMeasurableSet

theorem childSumEvent_ge_two (W : X→ℝ) (hW : Measurable W) (hWp : ∀ w,0≤W w)
    (k : ℕ) (hk : 2≤k) (x : ℝ) :
    Measure.infinitePi (fun _ : ℕ=>P) (childSumEvent W k x)≤(P {w|W w≤x})^2 := by
  let ν := Measure.infinitePi (fun _ : ℕ=>P)
  let A := {w:X|W w≤x}
  have mA : MeasurableSet A := measurableSet_le hW measurable_const
  have sub : childSumEvent W k x ⊆ ((fun F:ℕ→X=>F 0) ⁻¹' A) ∩ ((fun F:ℕ→X=>F 1) ⁻¹' A) := by
    intro F hF
    have H (i : ℕ) (hi : i<k) : W (F i)≤∑ j∈Finset.range k,W (F j) :=
      Finset.single_le_sum (fun j _=>hWp (F j)) (Finset.mem_range.mpr hi)
    exact ⟨(H 0 (by omega)).trans hF,(H 1 (by omega)).trans hF⟩
  have hI : iIndepFun (fun i (F : ℕ→X)=>F i) ν := iIndepFun_infinitePi (P:=fun _ : ℕ=>P) (X:=fun _ x=>x) (by fun_prop)
  have hI' := hI.indepFun (i:=0) (j:=1) (by decide)
  have H := hI'.measure_inter_preimage_eq_mul A A mA mA
  have e (i : ℕ) : ν ((fun F : ℕ→X=>F i) ⁻¹' A)=P A :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ=>P) i).measure_preimage mA.nullMeasurableSet
  change ν (childSumEvent W k x)≤(P A)^2
  exact (measure_mono sub).trans_eq (by rw [H,e 0,e 1,pow_two])

#print axioms childSumEvent_one
#print axioms childSumEvent_ge_two
end
end KiwiLean.S0012
