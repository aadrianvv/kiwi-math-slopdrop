import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! Freezing the other coordinates in one hybrid replacement. -/
namespace KiwiLean.P5d
open MeasureTheory Set
noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace E]
  (μ : I → ProbabilityMeasure E) (i : I) (ν : ProbabilityMeasure E)

def replaceCoord (p : (I → E) × E) : I → E :=
  Function.update p.1 i p.2

theorem measurePreserving_replaceCoord :
    MeasurePreserving (replaceCoord i)
      ((Measure.pi fun j ↦ (μ j : Measure E)).prod (ν : Measure E))
      (Measure.pi fun j ↦ (Function.update μ i ν j : Measure E)) := by
  let ξ (j : I) : Measure E := Function.update μ i ν j
  let _ (j : I) : IsProbabilityMeasure (ξ j) := (Function.update μ i ν j).prop
  have hm : Measurable (replaceCoord (E := E) i) := measurable_update'
  refine ⟨hm, Eq.symm (Measure.pi_eq (μ := ξ) ?_)⟩
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : replaceCoord (E := E) i ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext p
    change (∀ j ∈ (univ : Set I), Function.update p.1 i p.2 j ∈ s j) ↔
      (∀ j ∈ (univ : Set I), p.1 j ∈ Function.update s i univ j) ∧ p.2 ∈ s i
    simp only [mem_univ, forall_const]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hj : j = i
        · subst j
          simp
        · simpa [Function.update_of_ne hj] using h j
      · simpa using h i
    · intro ⟨h,h'⟩ j
      by_cases hj : j = i
      · subst j
        simpa using h'
      · simpa [Function.update_of_ne hj] using h j
  rw [he, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j ↦ (μ j : Measure E) (Function.update s i univ j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ ξ j (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul, ξ]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem integral_replaceCoord (f : (I → E) → ℝ)
    (hf : Integrable f (Measure.pi fun j ↦ (Function.update μ i ν j : Measure E))) :
    (∫ x, f x ∂(Measure.pi fun j ↦ (Function.update μ i ν j : Measure E))) =
      ∫ x, ∫ y, f (Function.update x i y) ∂(ν : Measure E)
        ∂(Measure.pi fun j ↦ (μ j : Measure E)) := by
  let h := measurePreserving_replaceCoord μ i ν
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (f ∘ replaceCoord i)
    ((integrable_map_measure hf.aestronglyMeasurable h.measurable.aemeasurable).mp hf)

/-- An affine one-coordinate comparison lifts to the entire hybrid law. -/
theorem integral_replaceCoord_le (f : (I → E) → ℝ)
    (hf : Integrable f (Measure.pi fun j ↦ (Function.update μ i ν j : Measure E)))
    (hg : Integrable f (Measure.pi fun j ↦ (μ j : Measure E))) (C D : ℝ)
    (h : ∀ᵐ x ∂(Measure.pi fun j ↦ (μ j : Measure E)),
      (∫ y, f (Function.update x i y) ∂(ν : Measure E)) ≤
        C * (∫ y, f (Function.update x i y) ∂(μ i : Measure E)) + D) :
    (∫ x, f x ∂(Measure.pi fun j ↦ (Function.update μ i ν j : Measure E))) ≤
      C * (∫ x, f x ∂(Measure.pi fun j ↦ (μ j : Measure E))) + D := by
  let ρ := Measure.pi fun j ↦ (μ j : Measure E)
  have he : Function.update μ i (μ i) = μ := Function.update_eq_self _ _
  have hg' : Integrable f (Measure.pi fun j ↦ (Function.update μ i (μ i) j : Measure E)) := by
    rwa [he]
  have hi (τ : ProbabilityMeasure E)
      (hτ : Integrable f (Measure.pi fun j ↦ (Function.update μ i τ j : Measure E))) :
      Integrable (fun x ↦ ∫ y, f (Function.update x i y) ∂(τ : Measure E)) ρ := by
    let m := measurePreserving_replaceCoord μ i τ
    have hm := (m.integrable_comp hτ.aestronglyMeasurable).mpr hτ
    exact hm.integral_prod_left
  have hn := hi ν hf
  have ho := hi (μ i) hg'
  rw [integral_replaceCoord μ i ν f hf,
    ← show (∫ x, f x ∂(Measure.pi fun j ↦ (Function.update μ i (μ i) j : Measure E))) =
      ∫ x, f x ∂ρ by rw [he], integral_replaceCoord μ i (μ i) f hg']
  have hb : (∫ x, C * (∫ y, f (Function.update x i y) ∂(μ i : Measure E)) + D ∂ρ) =
      C * (∫ x, ∫ y, f (Function.update x i y) ∂(μ i : Measure E) ∂ρ) + D := by
    rw [integral_add (ho.const_mul C) (integrable_const D), integral_const_mul, integral_const]
    simp [ρ]
  rw [← hb]
  exact integral_mono_ae hn ((ho.const_mul C).add (integrable_const D)) h

#print axioms measurePreserving_replaceCoord
#print axioms integral_replaceCoord
#print axioms integral_replaceCoord_le
end
end KiwiLean.P5d
