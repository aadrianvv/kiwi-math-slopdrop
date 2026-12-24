import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! K1613, §3: on a compact probability space, equality of all finite
products of continuous separating evaluations determines all continuous
expectations, including nonlinear clipped cylinder tests. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem continuousMap_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X,ℝ)) : Integrable f μ :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)

private theorem continuousMap_integral_continuous (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(X,ℝ) => ∫ x, f x ∂μ) := by
  apply (show LipschitzWith 1 (fun f : C(X,ℝ) => ∫ x, f x ∂μ) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,
    ←integral_sub (continuousMap_integrable μ f) (continuousMap_integrable μ g)]
  have H := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x-g x) (C := ‖f-g‖)
    (Eventually.of_forall (fun x => ContinuousMap.norm_coe_le_norm (f-g) x))
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using H

theorem compact_moments_determine_expectations (e : I→C(X,ℝ))
    (sep : ∀ x y : X, x≠y → ∃ i, e i x≠e i y)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (mom : ∀ (n : ℕ) (a : Fin n→I),
      (∫ x, ∏ i, e (a i) x ∂μ)=(∫ x, ∏ i, e (a i) x ∂ν)) :
    ∀ f : C(X,ℝ), (∫ x, f x ∂μ)=(∫ x, f x ∂ν) := by
  let S := Set.range e
  let A := Algebra.adjoin ℝ S
  have ase : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := sep x y hxy
    exact ⟨(e i : X→ℝ),⟨e i,Algebra.subset_adjoin (mem_range_self i),rfl⟩,hi⟩
  have mono {f : C(X,ℝ)} (hf : f∈Submonoid.closure S) :
      ∃ (n : ℕ) (a : Fin n→I), ∀ x, f x=∏ i, e (a i) x := by
    induction hf using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨i,rfl⟩ := hg
      exact ⟨1,fun _ => i,fun x => by simp⟩
    | one => exact ⟨0,Fin.elim0,fun _ => by simp⟩
    | mul f g hf hg ihf ihg =>
      obtain ⟨n,a,ha⟩ := ihf
      obtain ⟨m,b,hb⟩ := ihg
      refine ⟨n+m,Fin.append a b,?_⟩
      intro x
      rw [ContinuousMap.mul_apply,ha,hb,Fin.prod_univ_add]
      simp only [Fin.append_left,Fin.append_right]
  have lin {f : C(X,ℝ)} (hf : f∈A) : (∫ x, f x ∂μ)=(∫ x, f x ∂ν) := by
    have H : f∈Submodule.span ℝ (Submonoid.closure S : Set C(X,ℝ)) := by
      rw [←Algebra.adjoin_eq_span]
      exact hf
    clear hf
    induction H using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n,a,hg'⟩ := mono hg
      simp_rw [hg']
      exact mom n a
    | zero => simp
    | add f g hf hg ihf ihg =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (continuousMap_integrable μ f) (continuousMap_integrable μ g),
        integral_add (continuousMap_integrable ν f) (continuousMap_integrable ν g),ihf,ihg]
    | smul c f hf ih =>
      simp only [ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul,ih]
  have closed : IsClosed {f : C(X,ℝ) | (∫ x, f x ∂μ)=(∫ x, f x ∂ν)} :=
    isClosed_eq (continuousMap_integral_continuous μ) (continuousMap_integral_continuous ν)
  have all := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A ase
  intro f
  have H : f∈A.topologicalClosure := by rw [all]; trivial
  have sub : closure (A:Set C(X,ℝ)) ⊆ {f : C(X,ℝ) | (∫ x, f x ∂μ)=(∫ x, f x ∂ν)} :=
    closure_minimal (fun _ hf => lin hf) closed
  exact sub H

#print axioms compact_moments_determine_expectations
end KiwiLean.R404.Shape
end
