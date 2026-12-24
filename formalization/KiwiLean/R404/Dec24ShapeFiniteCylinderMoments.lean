import KiwiLean.R404.Dec24ShapeCompactMomentDetermination
import KiwiLean.R404.Dec24ShapeCylinderAlgebra

/-! K1613, §3: for a finite set of bounded-almost-surely evaluations,
all product expectations determine their finite joint law. A product
of compact intervals and clipping provide a genuine globally measurable
map into the compact box, rather than a conditional joint-law premise. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

def boxClip (M : ℝ) (hM : 0≤M) (x : ℝ) : Set.Icc (-M) M :=
  ⟨max (-M) (min x M),le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem measurable_boxClip (M : ℝ) (hM : 0≤M) : Measurable (boxClip M hM) := by
  have h : Measurable (fun x : ℝ => max (-M) (min x M)) := by fun_prop
  exact h.subtype_mk

theorem boxClip_eq_of_bound {M : ℝ} (hM : 0≤M) {x : ℝ} (h : |x|≤M) :
    (boxClip M hM x:ℝ)=x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  change max (-M) (min x M)=x
  rw [min_eq_left h₂,max_eq_right h₁]

theorem finite_cylinder_expectations_of_products {X I : Type*} [MeasurableSpace X]
    (e : I→X→ℝ) (me : ∀ i, Measurable (e i))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bounded : ∀ i, ∃ M≥0, (∀ᵐ x ∂μ, |e i x|≤M) ∧ (∀ᵐ x ∂ν, |e i x|≤M))
    (mom : ∀ (n : ℕ) (a : Fin n→I), (∫ x, ∏ i, e (a i) x ∂μ)=(∫ x, ∏ i, e (a i) x ∂ν))
    (n : ℕ) (a : Fin n→I) (ψ : BoundedContinuousFunction (Fin n→ℝ) ℝ) :
    (∫ x, ψ (fun i => e (a i) x) ∂μ)=(∫ x, ψ (fun i => e (a i) x) ∂ν) := by
  choose M hM bμ bν using fun i : Fin n => bounded (a i)
  let Box := ∀ i : Fin n, Set.Icc (-M i) (M i)
  let : ∀ i : Fin n, CompactSpace (Set.Icc (-M i) (M i)) := fun i => isCompact_iff_compactSpace.mp isCompact_Icc
  let read (x : X) : Box := fun i => boxClip (M i) (hM i) (e (a i) x)
  have mr : Measurable read := Measurable.of_eval (fun i => (measurable_boxClip (M i) (hM i)).comp (me (a i)))
  let μ' := Measure.map read μ
  let ν' := Measure.map read ν
  let : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν' := (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).mpr inferInstance
  let coord (i : Fin n) : C(Box,ℝ) := ⟨fun z => z i,continuous_subtype_val.comp (continuous_apply i)⟩
  have sep (x y : Box) (hxy : x≠y) : ∃ i, coord i x≠coord i y := by
    by_contra hn
    push Not at hn
    exact hxy (funext fun i => Subtype.ext (hn i))
  have Eqμ : ∀ᵐ x ∂μ, ∀ i, coord i (read x)=e (a i) x := by
    apply ae_all_iff.mpr
    intro i
    exact (bμ i).mono fun x hx => boxClip_eq_of_bound (hM i) hx
  have Eqν : ∀ᵐ x ∂ν, ∀ i, coord i (read x)=e (a i) x := by
    apply ae_all_iff.mpr
    intro i
    exact (bν i).mono fun x hx => boxClip_eq_of_bound (hM i) hx
  have cm (m : ℕ) (b : Fin m→Fin n) :
      (∫ z, ∏ j, coord (b j) z ∂μ')=(∫ z, ∏ j, coord (b j) z ∂ν') := by
    have mc : Measurable (fun z : Box => ∏ j, coord (b j) z) := by fun_prop
    change (∫ z, ∏ j, coord (b j) z ∂Measure.map read μ)=(∫ z, ∏ j, coord (b j) z ∂Measure.map read ν)
    rw [integral_map mr.aemeasurable mc.aestronglyMeasurable,integral_map mr.aemeasurable mc.aestronglyMeasurable]
    have eμ : (∫ x, ∏ j, coord (b j) (read x) ∂μ)=(∫ x, ∏ j, e (a (b j)) x ∂μ) :=
      integral_congr_ae (Eqμ.mono fun x hx => Finset.prod_congr rfl fun j _ => hx (b j))
    have eν : (∫ x, ∏ j, coord (b j) (read x) ∂ν)=(∫ x, ∏ j, e (a (b j)) x ∂ν) :=
      integral_congr_ae (Eqν.mono fun x hx => Finset.prod_congr rfl fun j _ => hx (b j))
    exact eμ.trans ((mom m (a ∘ b)).trans eν.symm)
  let test : C(Box,ℝ) := ⟨fun z => ψ (fun i => coord i z),ψ.continuous.comp (continuous_pi fun i => (coord i).continuous)⟩
  have H := compact_moments_determine_expectations coord sep μ' ν' cm test
  change (∫ z, test z ∂Measure.map read μ)=(∫ z, test z ∂Measure.map read ν) at H
  rw [integral_map mr.aemeasurable test.continuous.measurable.aestronglyMeasurable,
    integral_map mr.aemeasurable test.continuous.measurable.aestronglyMeasurable] at H
  have ieμ : (∫ x, test (read x) ∂μ)=(∫ x, ψ (fun i => e (a i) x) ∂μ) :=
    integral_congr_ae (Eqμ.mono fun x hx => congrArg ψ (funext hx))
  have ieν : (∫ x, test (read x) ∂ν)=(∫ x, ψ (fun i => e (a i) x) ∂ν) :=
    integral_congr_ae (Eqν.mono fun x hx => congrArg ψ (funext hx))
  exact ieμ.symm.trans (H.trans ieν)

#print axioms finite_cylinder_expectations_of_products
end KiwiLean.R404.Shape
end
