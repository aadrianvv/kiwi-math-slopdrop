import KiwiLean.S0003.Hyperplanes
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Measurability of sign-pattern events follows from strict
inequalities. The test set need not be countable or measurable. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {α V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma as_indicator (A : Set Y) :
    (fun y => flag (y ∈ A)) = A.indicator (fun _ => (1:ℝ)) := by
  ext y
  by_cases e : y ∈ A
  · rw [flag_true e,indicator_of_mem e]
  rw [flag_false e,indicator_of_notMem e]

lemma integral_flag [MeasurableSpace Y] {A : Set Y} (h : MeasurableSet A) (μ : Measure Y) :
    (∫ y, flag (y ∈ A) ∂μ) = μ.real A := by
  rw [as_indicator,integral_indicator_const _ h,smul_eq_mul,mul_one]

lemma integrable_flag [MeasurableSpace Y] {A : Set Y} (h : MeasurableSet A)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (fun y => flag (y ∈ A)) μ := by
  rw [as_indicator]
  exact (integrable_const _).indicator h

variable [DecidableEq α]

def realized (Q : Set V) (s t : Finset α)
    (F : Y → α → V →L[ℝ] ℝ) (a : Y → α → ℝ) :=
  {y | (Q ∩ chamber (F y) (a y) s t).Nonempty}

lemma realized_open [TopologicalSpace Y] (Q : Set V) (s t : Finset α)
    {F : Y → α → V →L[ℝ] ℝ} {a : Y → α → ℝ}
    (c : ∀ i x, Continuous (fun y => F y i x)) (h : ∀ i, Continuous (fun y => a y i)) :
    IsOpen (realized Q s t F a) := by
  have E : realized Q s t F a = ⋃ x ∈ Q, ⋂ i ∈ s, {y | x ∈ side (F y) (a y) i t} := by
    ext y
    simp only [realized,mem_ofPred_eq,Set.Nonempty,mem_inter_iff,chamber,mem_iUnion,
      mem_iInter,exists_prop]
  rw [E]
  apply isOpen_iUnion
  intro x
  apply isOpen_iUnion
  intro _
  apply isOpen_biInter_finset
  intro i _
  by_cases e : i ∈ t
  · simp only [side,ite_eq_left e,mem_ofPred_eq]
    exact isOpen_lt (h i) (c i x)
  simp only [side,ite_eq_right e,mem_ofPred_eq]
  exact isOpen_lt (c i x) (h i)

end Arrangement
end KiwiLean.S0003
