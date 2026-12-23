import KiwiLean.S0012.GenerationMean
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! True first-moment branching for arbitrary nonnegative measurable tests
of each descendant tree, including tiny martingale-weight events. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def generationTest (T : Tree) (n : ℕ) (f : Tree→ℝ≥0∞) : ℝ≥0∞ :=
  ∑ v∈level T n, f (below T v)

@[simp] theorem generationTest_zero (T : Tree) (f : Tree→ℝ≥0∞) : generationTest T 0 f=f T := by simp [generationTest,level]

theorem generationTest_succ (T : Tree) (n : ℕ) (f : Tree→ℝ≥0∞) : generationTest T (n+1) f=
    ∑ i∈Finset.range (T []), generationTest (below T [i]) n f := by
  unfold generationTest
  rw [level_succ_root,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2)]
    apply Finset.sum_congr rfl
    intro v _
    rw [below_below]; rfl
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
    exact hne (List.cons.inj (ha.trans hb.symm)).1

theorem measurable_generationTest (n : ℕ) {f : Tree→ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun T => generationTest T n f) := by
  have e (T : Tree) : generationTest T n f = ∑' v : Address, if v∈level T n then f (below T v) else 0 := by
    rw [tsum_eq_sum (s:=level T n)]
    · unfold generationTest; exact Finset.sum_congr rfl fun v hv => by simp [hv]
    · intro v hv; simp [hv]
  simp_rw [e]
  apply Measurable.tsum
  intro v
  exact ((hf.comp (measurable_below v))).ite (measurableSet_level_mem n v) measurable_const

theorem generationTest_expected (n : ℕ) {f : Tree→ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ T, generationTest T n f ∂gw ν = (offspringMean ν)^n * ∫⁻ T, f T ∂gw ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F (k : ℕ) (X : ℕ→Tree) : ℝ≥0∞ := ∑ i∈Finset.range k,generationTest (X i) n f
    have hm (k : ℕ) : Measurable (F k) := Finset.measurable_sum _ fun i _ => (measurable_generationTest n hf).comp (measurable_pi_apply i)
    have e (T : Tree) : generationTest T (n+1) f=F (T []) (forest [] T) := by
      rw [generationTest_succ]
      simp [F,forest]
    simp_rw [e,offspring_and_forest ν F hm]
    let G := ∫⁻ T,generationTest T n f ∂gw ν
    have forestInt (k : ℕ) : ∫⁻ X,F k X ∂Measure.infinitePi (fun _ : ℕ => gw ν)= (k:ℝ≥0∞)*G := by
      unfold F
      rw [lintegral_finsetSum (f:=fun i (X : ℕ→Tree) => generationTest (X i) n f) _ (fun i _ => (measurable_generationTest n hf).comp (measurable_pi_apply i))]
      have he (i : ℕ) : ∫⁻ X : ℕ→Tree,generationTest (X i) n f ∂Measure.infinitePi (fun _ : ℕ => gw ν)=G :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ => gw ν) i).lintegral_comp (measurable_generationTest n hf)
      simp [he]
    simp_rw [forestInt,← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    have E : ∑' k : ℕ,ν {k}*(k:ℝ≥0∞)=offspringMean ν := by
      rw [offspringMean,lintegral_countable']; congr 1; funext k; rw [mul_comm]
    rw [E,show G=(offspringMean ν)^n*∫⁻ T,f T ∂gw ν from ih,pow_succ',mul_assoc]

#print axioms generationTest_succ
#print axioms generationTest_expected
end
end KiwiLean.S0012
