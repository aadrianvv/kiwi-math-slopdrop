module

public import KiwiLean.R192.AtomicDeterminant
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! # Integrate the actual atomic determinant against independent tilted laws -/

namespace KiwiLean.R192.AtomicDeterminantIntegration

open Matrix MvPolynomial MeasureTheory AtomicDeterminant
open scoped BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def weightedAtoms (V : Matrix (Fin n) ι ℝ) (z : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k, z k * (V i k * V j k)

def detCoeff (V : Matrix (Fin n) ι ℝ) (g : Fin n → ι) : ℝ :=
  (∏ i, V i (g i)) * (chosen V g).det

def distinctSelections : Finset (Fin n → ι) := Finset.univ.filter Function.Injective

theorem weightedAtoms_det (V : Matrix (Fin n) ι ℝ) (z : ι → ℝ) :
    (weightedAtoms V z).det =
      ∑ g ∈ distinctSelections, (∏ i, z (g i)) * detCoeff V g := by
  have hA : (MvPolynomial.eval z).mapMatrix (atoms V) = weightedAtoms V z := by
    apply Matrix.ext
    intro j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, atoms, weightedAtoms,
      map_sum, map_mul, eval_X, eval_C]
  rw [← hA, ← (MvPolynomial.eval z).map_det, atomic_det_expansion]
  simp only [distinctSelections, detCoeff, map_sum, map_mul, map_prod, eval_X, eval_C]

omit [Fintype ι] in
private theorem product_selected {g : Fin n → ι} (hg : Function.Injective g) (z : ι → ℝ) :
    (∏ i ∈ Finset.univ.image g, z i) = ∏ i, z (g i) :=
  Finset.prod_image (fun _ _ _ _ h => hg h)

private theorem weighted_entry_product {g : Fin n → ι} (hg : Function.Injective g)
    (u z : ι → ℝ) :
    (∏ i, u i * (if i ∈ Finset.univ.image g then z i else 1)) =
      (∏ i, u i) * (∏ i, z (g i)) := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  have he : Finset.univ.filter (fun i => i ∈ Finset.univ.image g) = Finset.univ.image g := by
    ext i
    simp
  rw [he, product_selected hg]

set_option maxHeartbeats 500000 in
theorem integral_weightedAtoms_tilt {Ω : Type*} [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, SigmaFinite (μ i)]
    (V : Matrix (Fin n) ι ℝ) (z u : ι → Ω → ℝ)
    (hu : ∀ i, Integrable (u i) (μ i))
    (huz : ∀ i, Integrable (fun s => u i s * z i s) (μ i)) :
    (∫ s : ι → Ω, (∏ i, u i (s i)) * (weightedAtoms V (fun i => z i (s i))).det ∂Measure.pi μ) =
      ∑ g ∈ distinctSelections,
        (∏ i, if i ∈ Finset.univ.image g then ∫ s, u i s * z i s ∂μ i else ∫ s, u i s ∂μ i) *
          detCoeff V g := by
  classical
  let U (g : Fin n → ι) (i : ι) (s : Ω) :=
    u i s * (if i ∈ Finset.univ.image g then z i s else 1)
  have hInt (g : Fin n → ι) (i : ι) : Integrable (U g i) (μ i) := by
    by_cases h : i ∈ Finset.univ.image g
    · simpa only [U, ite_eq_left h] using huz i
    · simpa only [U, ite_eq_right h, mul_one] using hu i
  have heq (s : ι → Ω) :
      (∏ i, u i (s i)) * (weightedAtoms V (fun i => z i (s i))).det =
        ∑ g ∈ distinctSelections, (∏ i, U g i (s i)) * detCoeff V g := by
    rw [weightedAtoms_det, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    have inj : Function.Injective g := (Finset.mem_filter.mp hg).2
    rw [show (∏ i, U g i (s i)) =
      (∏ i, u i (s i)) * (∏ i, z (g i) (s (g i))) from weighted_entry_product inj _ _, mul_assoc]
  simp_rw [heq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro g _
    rw [integral_mul_const, integral_fintype_prod_eq_prod (U g)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ Finset.univ.image g
    · simp only [U, ite_eq_left h]
    · simp only [U, ite_eq_right h, mul_one]
  · intro g _
    exact (Integrable.fintype_prod_dep (hInt g)).mul_const (detCoeff V g)

end
end KiwiLean.R192.AtomicDeterminantIntegration
