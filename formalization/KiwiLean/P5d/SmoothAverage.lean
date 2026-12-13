import KiwiLean.P5d.PacketPair
import KiwiLean.P5d.SmoothCharge

/-! Conditional expectations in the finite Haar comparison. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory KiwiLean.P5d.Haar
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : X → ℝ} {M c e : ℝ} {m d : ℕ}

theorem Test.tensor_eq {H : X × Y → ℝ} (h : Test M H)
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) :
    avg (tensor P Q) H = avg P (fun x ↦ avg Q (fun y ↦ H (x,y))) :=
  integral_prod _ (h.int _)

theorem Test.tensor_symm {H : X × Y → ℝ} (h : Test M H)
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) :
    avg (tensor P Q) H = avg Q (fun y ↦ avg P (fun x ↦ H (x,y))) :=
  integral_prod_symm _ (h.int _)

theorem Test.right {H : X × Y → ℝ} (h : Test M H) (Q : ProbabilityMeasure Y) :
    Test M (fun x ↦ avg Q (fun y ↦ H (x,y))) :=
  h.mean (μ := (Q : Measure Y))

theorem Test.left {H : X × Y → ℝ} (h : Test M H) (P : ProbabilityMeasure X) :
    Test M (fun y ↦ avg P (fun x ↦ H (x,y))) :=
  (h.comp measurable_swap).right P

theorem Test.avg_map {P : ProbabilityMeasure Y} {Q : ProbabilityMeasure X}
    {g : Y → X} (h : Test M F) (hp : MeasurePreserving g (P : Measure Y) (Q : Measure X)) :
    avg Q F = avg P (F ∘ g) := by
  unfold avg
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable h.meas.aestronglyMeasurable

theorem avg_near {G : X → ℝ} (P : ProbabilityMeasure X)
    (hf : Test M F) (hg : Test M G) (h : ∀ x, Near c e (F x) (G x)) :
    Near c e (avg P F) (avg P G) := by
  let μ := (P : Measure X)
  have aux (f g : X → ℝ) (hu : Test M f) (hv : Test M g)
      (hh : ∀ x, f x ≤ c * (g x + e)) : avg P f ≤ c * (avg P g + e) := by
    have hi := integral_mono (hu.int μ) (((hv.int μ).add (integrable_const e)).const_mul c) hh
    change (∫ x, f x ∂μ) ≤ ∫ x, c * (g x + e) ∂μ at hi
    rw [integral_const_mul,integral_add (hv.int μ) (integrable_const e),integral_const,
      probReal_univ,one_smul] at hi
    exact hi
  exact ⟨aux _ _ hf hg (fun x ↦ (h x).1),aux _ _ hg hf (fun x ↦ (h x).2)⟩

theorem avg_first (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y)
    {H : X × Y → ℝ} (h : Test M H) (g : X → ℝ) (he : ∀ x y, H (x,y) = g x) :
    avg (tensor P Q) H = avg P g := by
  rw [h.tensor_eq]
  apply congrArg (avg P)
  funext x
  unfold avg
  simp only [he,integral_const,probReal_univ,one_smul]

def blur (G : ProbabilityMeasure (VectorD d)) (k : ℕ) (H : Coeff m d → ℝ)
    (x : Coeff m d) :=
  avg (rowLaw G m) (fun z ↦ H (x + (k:ℝ)^20 • z))

theorem Test.blur {H : Coeff m d → ℝ} (h : Test M H)
    (G : ProbabilityMeasure (VectorD d)) (k : ℕ) :
    Test M (Hybrid.blur G k H) := by
  have hh : Test M (fun p : Coeff m d × Coeff m d ↦ H (p.1 + (k:ℝ)^20 • p.2)) :=
    h.comp (measurable_fst.add (measurable_snd.const_smul ((k:ℝ)^20)))
  exact hh.right (rowLaw G m)

theorem blur_irrelevant {H : Coeff m d → ℝ} {i : Idx m}
    (h : ∀ x y, Avoid i x y → H x = H y) (G : ProbabilityMeasure (VectorD d))
    (k : ℕ) (x y : Coeff m d) (he : Avoid i x y) :
    blur G k H x = blur G k H y := by
  unfold blur
  apply congrArg (avg (rowLaw G m))
  funext z
  exact h _ _ (fun j hj ↦ congrArg (· + ((k:ℝ)^20 • z) j) (he j hj))

#print axioms avg_near
#print axioms Test.blur
end
end KiwiLean.P5d.Hybrid
