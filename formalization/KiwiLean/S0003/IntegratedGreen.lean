import KiwiLean.S0003.GreenMixture
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrated Green comparison. The hypotheses on the two kernels
hold almost everywhere for each test law. In particular no value on
the singular diagonal is prescribed when the laws are diffuse. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open MeasureTheory Set Filter Real

variable {ι X : Type*} [MeasurableSpace X] {Ω : ι → Type*}
    (law : ∀ i, Ω i → Measure X)
    (G : ι → ι → X × X → ℝ) (N : ι → X × X → ℝ)

def matrix (w : ∀ i, Ω i) (i j : ι) :=
  ∫ z, G i j z ∂(law i (w i)).prod (law j (w j))

def energy (i : ι) (w : Ω i) := ∫ z, N i z ∂(law i w).prod (law i w)

variable {law G N} {η B : ℝ} {C : ι → ℝ}

lemma local_integral {μ : Measure (X × X)} {f h : X × X → ℝ}
    (I : Integrable h μ) (M : AEStronglyMeasurable f μ)
    (bound : ∀ᵐ z ∂μ, |f z - h z| ≤ η * h z) :
    |(∫ z, f z ∂μ) - ∫ z, h z ∂μ| ≤ η * ∫ z, h z ∂μ := by
  have E : Integrable (fun z => f z - h z) μ := by
    refine (I.const_mul η).mono' (M.sub I.aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using bound
  have F : Integrable f μ := (E.add I).congr
    (Eventually.of_forall fun z => sub_add_cancel (f z) (h z))
  rw [← integral_sub F I,← Real.norm_eq_abs,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae E.norm (I.const_mul η)
  filter_upwards [bound] with z hz
  simpa only [Real.norm_eq_abs] using hz

def integrated [∀ i w, IsProbabilityMeasure (law i w)]
    (positive : ∀ i, 0 < C i)
    (minimize : ∀ i, IsGLB (range (energy law N i)) (1/C i))
    (I : ∀ i w, Integrable (N i) ((law i w).prod (law i w)))
    (M : ∀ i w, AEStronglyMeasurable (G i i) ((law i w).prod (law i w)))
    (diag : ∀ i w, ∀ᵐ z ∂(law i w).prod (law i w), |G i i z - N i z| ≤ η * N i z)
    (cross : ∀ i j, i ≠ j → ∀ v w, ∀ᵐ z ∂(law i v).prod (law j w), |G i j z| ≤ B) :
    Comparison Ω C (matrix law G) η B where
  positive := positive
  energy := energy law N
  minimize := minimize
  local_error w i := local_integral (I i (w i)) (M i (w i)) (diag i (w i))
  cross w i j h := by
    unfold matrix
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C := B) (by
      simpa only [Real.norm_eq_abs] using cross i j h (w i) (w j))).trans
    rw [probReal_univ,mul_one]

#print axioms integrated
end KiwiLean.S0003.Green
