import KiwiLean.S0009.Simple
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-! The canonical simple symmetric walk on the product of its increment spaces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open MeasureTheory ProbabilityTheory

theorem simple_exists : ∃ μ : Measure Path, IsProbabilityMeasure μ ∧ Simple μ := by
  let p : Set.Icc (0:ℝ) 1 := ⟨1/2, by norm_num⟩
  let ν (_ : ℕ) := bernoulliMeasure (1:ℤ) (-1) p
  let μ : Measure Path := Measure.infinitePi ν
  have E (i : ℕ) (s : Set ℤ) (hs : MeasurableSet s) :
      μ {w | w i ∈ s} = ν i s := by
    change μ ((fun w : Path => w i) ⁻¹' s) = _
    rw [← Measure.map_apply (measurable_pi_apply i) hs, Measure.infinitePi_map_eval ν]
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := ν) (X := fun _ => id) (fun _ => measurable_id)
  · intro i
    rw [ae_iff]
    let s := {z : ℤ | ¬ (z = 1 ∨ z = -1)}
    have hs : MeasurableSet s := Set.to_countable s |>.measurableSet
    exact (E i s hs).trans
      (bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp [s]) (by simp [s]))
  · intro i
    have e : μ {w | w i = 1} = ν i {1} := E i {1} (measurableSet_singleton _)
    unfold Measure.real
    rw [e]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _)
      (by simp) (by norm_num)

#print axioms simple_exists

end KiwiLean.S0009
